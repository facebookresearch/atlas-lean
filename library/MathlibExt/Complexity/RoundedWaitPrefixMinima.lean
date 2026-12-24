/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private def fillPairs (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => c 0
  | i+1 => min (c (i+1)) (c i - fillPairs c i)

/-- **One decreasing timing law minimizes rounding loss at every reported cutoff.**
A nonnegative integer wait is reported in two-tick bins: times $2i$ and $2i+1$ are
both reported as $2i$. The unknown fine histogram is nonincreasing. The given bin
masses $b_i$ are nonnegative, nonincreasing, sum to one, and vanish from bin $n$
onward. Loss on a report below bin $k$ means the unconditional chance of losing a
tick on those reports. One fine histogram minimizes this loss simultaneously for every
$k$. Its first-bin imbalance is $c_0$, where $c_i=b_i-b_{i+1}$; subsequent imbalances
are the smaller of $c_{i+1}$ and the unused part of $c_i$. This differs from minimizing
the loss in every bin separately. Define $u_0=c_0$ and $u_{i+1}=\min(c_i,c_{i+1})$.
A single histogram minimizes the individual losses in every bin exactly when
$u_i+u_{i+1}\le c_i$ at every boundary.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the finite sampling law. The
simultaneous prefix optimum and the compatibility criterion are proved here. -/
theorem rounded_wait_prefix_minima (n : ℕ) (b : ℕ → ℝ) (nn : ∀ i, 0 ≤ b i)
    (down : Antitone b) (ends : ∀ i, n ≤ i → b i = 0) (mass : ∑ i ∈ range n, b i = 1) :
    let c := fun i => b i-b (i+1)
    let u := fun i => match i with | 0 => c 0 | j+1 => min (c j) (c (j+1))
    let fits := fun (e o : ℕ → ℝ) => ∀ i,0≤o i ∧ o i≤e i ∧ e (i+1)≤o i ∧ e i+o i=b i
    (∃ e o : ℕ → ℝ,fits e o ∧ (∑ i∈range n,(e i+o i))=1 ∧
      (∀ i,n ≤ i → e i=0 ∧ o i=0) ∧ e 0-o 0=c 0 ∧
      (∀ i,e (i+1)-o (i+1)=min (c (i+1)) (c i-(e i-o i))) ∧
      ∀ E O : ℕ → ℝ,fits E O → ∀ k,(∑ i∈range k,o i)≤∑ i∈range k,O i) ∧
    ((∃ e o : ℕ → ℝ,fits e o ∧ ∀ E O : ℕ → ℝ,fits E O → ∀ i,o i≤O i) ↔
      ∀ i,u i+u (i+1)≤c i) := by
  intro c u fits
  have cp i : 0≤c i := sub_nonneg.mpr (down (by omega))
  have cb i : c i≤b i := sub_le_self _ (nn (i+1))
  let g := fillPairs c
  have box i : 0≤g i ∧ g i≤c i := by
    induction i with
    | zero => exact ⟨cp 0,le_rfl⟩
    | succ i ih => exact ⟨le_min (cp _) (sub_nonneg.mpr ih.2),min_le_left _ _⟩
  have adj i : g i+g (i+1)≤c i := by
    have h : g (i+1)≤c i-g i := min_le_right _ _; linarith
  let even := fun (z : ℕ → ℝ) (i : ℕ) => (b i+z i)/2
  let odd := fun (z : ℕ → ℝ) (i : ℕ) => (b i-z i)/2
  have make (z : ℕ → ℝ) (pz : ∀ i,0≤z i) (edge : ∀ i,z i+z (i+1)≤c i) :
      fits (even z) (odd z) := by
    intro i; have bd := cb i; have h := edge i; have a := pz i; have d := pz (i+1)
    change z i+z (i+1)≤b i-b (i+1) at h; dsimp only [even,odd]; exact ⟨by linarith,
      by linarith,by linarith,by ring⟩
  have deb (E O : ℕ → ℝ) (fit : fits E O) i :
      0≤E i-O i ∧ (E i-O i)+(E (i+1)-O (i+1))≤c i := by
    obtain ⟨_,le,cross,h⟩ := fit i; obtain ⟨_,_,_,h'⟩ := fit (i+1)
    exact ⟨sub_nonneg.mpr le,by dsimp only [c]; linarith⟩
  have gfit := make g (fun i => (box i).1) adj
  have ubox i : 0≤u i ∧ u i≤c i ∧ u (i+1)≤c i := by
    cases i with
    | zero => exact ⟨cp _,le_rfl,min_le_left _ _⟩
    | succ i => exact ⟨le_min (cp _) (cp _),min_le_right _ _,min_le_left _ _⟩
  have best (E O : ℕ → ℝ) (fit : fits E O) i : E i-O i≤u i := by
    have atone j : E j-O j≤c j := by linarith only [(deb E O fit j).2,(deb E O fit (j+1)).1]
    cases i with
    | zero => exact atone 0
    | succ i => exact le_min (by linarith only [(deb E O fit i).1,(deb E O fit i).2]) (atone _)
  constructor
  · refine ⟨even g,odd g,gfit,?_,?_,?_,?_,?_⟩
    · simpa only [(gfit _).2.2.2] using mass
    · intro i hi; have h := ends i hi; have z := (box i).2.trans (cb i)
      have e : g i=0 := by linarith only [h,z,(box i).1]
      simp [even,odd,h,e]
    · dsimp [even,odd,g,fillPairs]; ring
    · intro i; change (b (i+1)+g (i+1))/2-(b (i+1)-g (i+1))/2=_
      have a : even g i-odd g i=g i := by dsimp [even,odd]; ring
      rw [a]; calc
        _ = g (i+1) := by ring
        _ = _ := by simp only [g,fillPairs]
    · intro E O fit k; let z := fun i => E i-O i
      have dom j : (∑ i∈range j,z i)≤∑ i∈range j,g i := by
        induction j using Nat.twoStepInduction with
        | zero => simp
        | one => simpa only [sum_range_one,z,g,fillPairs,u] using best E O fit 0
        | more j lo hi =>
          rw [sum_range_succ,sum_range_succ (fun i => g i)]; change _≤_+min _ _
          rw [add_min]; apply le_min
          · have zz := (deb E O fit (j+1)).2; have pos := (deb E O fit (j+2)).1
            dsimp only [z] at hi ⊢; linarith only [hi,zz,pos]
          · rw [sum_range_succ,sum_range_succ (fun i => g i)]
            have zz := (deb E O fit j).2; dsimp only [z] at lo ⊢; linarith only [lo,zz]
      have t i : b i= z i+2*O i := by dsimp only [z]; linarith only [(fit i).2.2.2]
      have s : (∑ i∈range k,odd g i)=((∑ i∈range k,b i)-(∑ i∈range k,g i))/2 := by
        dsimp only [odd]; rw [←sum_div,sum_sub_distrib]
      rw [s]; simp_rw [t]; rw [sum_add_distrib,←mul_sum]; linarith only [dom k]
  · constructor
    · rintro ⟨E,O,fit,opt⟩
      have eq j : E j-O j=u j := by
        let z := fun i : ℕ => if i=j then u j else 0
        have pz i : 0≤z i := by dsimp only [z]; split <;> simp_all only [le_refl,(ubox j).1]
        have edge i : z i+z (i+1)≤c i := by
          by_cases a : i=j
          · subst j; simpa [z] using (ubox i).2.1
          · by_cases h : i+1=j
            · subst j; simpa [z,a] using (ubox i).2.2
            · simpa [z,a,h] using cp i
        have o := opt _ _ (make z pz edge) j
        simp only [odd,z,ite_true] at o
        exact le_antisymm (best E O fit j) (by linarith only [o,(fit j).2.2.2])
      intro i; rw [←eq i,←eq (i+1)]; exact (deb E O fit i).2
    · intro edge; refine ⟨even u,odd u,make u (fun i => (ubox i).1) edge,?_⟩
      intro E O fit i; have h := best E O fit i; dsimp only [odd]; linarith only [h,(fit i).2.2.2]

end MathlibExt.Probability
