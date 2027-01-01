/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset Set
open scoped BigOperators

/-- **Folded masses and centered-window variances determine a path of sign choices.**
The window contains only the shells $±(j+1)$ for $0≤j≤N$, with no mass at zero or
between shells. Shell $j$ has known total mass $p_j>0$. The window through radius
$j+1$ has reported conditional variance $V_j$. Suppose every inferred absolute
first-moment prefix $t_j$ is nonzero.
Feasibility requires only the first bound and successive difference bounds
below. Every fit is obtained by assigning signs to the prefixes and differencing. A
change of sign between consecutive prefixes costs their sum, not their difference.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for variance identities for sign
observations. The reconstruction of signed shell laws from nested interval variances is proved
here. -/
theorem folded_variance_phase_path (N : ℕ) (p V : ℕ → ℝ) (pos : ∀ j ≤ N, 0 < p j) :
    let W := fun i => ∑ j∈range (i+1),p j
    let B := fun i => ∑ j∈range (i+1),((j:ℝ)+1)^2*p j
    let M := fun (u : ℕ → ℝ) i => ∑ j∈range (i+1),((j:ℝ)+1)*(2*u j-p j)
    let rad := fun i => W i*(B i-V i*W i); let t := fun i => sqrt (rad i)
    let fit := fun u => ∀ i ≤ N,u i∈Icc (0:ℝ) (p i) ∧ B i/W i-(M u i/W i)^2=V i
    let signedM := fun (s : ℕ → Bool) j => if s j then t j else -t j
    let cap := fun i : ℕ => ((i:ℝ)+1)*p i
    let good := fun s : ℕ → Bool => t 0≤cap 0 ∧ ∀ i < N,
      (if s (i+1)=s i then |t (i+1)-t i| else t (i+1)+t i)≤cap (i+1)
    let inc := fun s i => signedM s i-(if i=0 then 0 else signedM s (i-1))
    let splitMass := fun s (i : ℕ) => (p i+inc s i/((i:ℝ)+1))/2
    (∀ i ≤ N,0<rad i) →
      ((∃ u,fit u) ↔ t 0≤cap 0 ∧ ∀ i < N,|t (i+1)-t i|≤cap (i+1)) ∧
      ∀ u,fit u ↔ ∃ s,good s ∧ ∀ i ≤ N,u i=splitMass s i := by
  intro W B M rad t fit signedM cap good inc splitMass live
  have wt i (hi : i≤N) : 0<W i := by
    apply sum_pos'; exacts [fun j hj => (pos _ (by have := mem_range.mp hj; omega)).le,
      ⟨0,by simp,pos 0 (by omega)⟩]
  have tr i : 0≤t i := sqrt_nonneg _
  have absInc s i : |inc s i|=(if i=0 then t i else if s i=s (i-1) then |t i-t (i-1)|
      else t i+t (i-1)) := by
    by_cases z : i=0
    · subst i; cases u : s 0 <;> simp [inc,signedM,u,abs_of_nonneg (tr 0)]
    · cases a : s i <;> cases b : s (i-1) <;> simp only [inc,signedM,z,a,b,ite_false,
        Bool.false_eq_true,ite_true,reduceCtorEq,sub_neg_eq_add]
      · rw [show -t i+t (i-1)= -(t i-t (i-1)) by ring,abs_neg]
      · rw [show -t i-t (i-1)= -(t i+t (i-1)) by ring,abs_neg,
            abs_of_nonneg (add_nonneg (tr _) (tr _))]
      · rw [abs_of_nonneg (add_nonneg (tr _) (tr _))]
  have budget s : good s ↔ ∀ i ≤ N,|inc s i|≤cap i := by
    constructor
    · rintro ⟨first,next⟩ (_|i) hi
      · simpa [absInc] using first
      · simpa [absInc] using next i (by omega)
    · intro h; exact ⟨by simpa [absInc] using h 0 (by omega),fun i hi => by
        simpa [absInc] using h (i+1) (by omega)⟩
  have incr u i : M u (i+1)=M u i+((i+1:ℕ)+1:ℝ)*(2*u (i+1)-p (i+1)) := sum_range_succ _ _
  have eqV u i (hi : i≤N) : B i/W i-(M u i/W i)^2=V i ↔ (M u i)^2=rad i := by
    dsimp only [rad]; rw [div_pow]; field_simp [(wt i hi).ne']; constructor <;> intro e <;>
      linear_combination -e
  have scale s (i : ℕ) : ((i:ℝ)+1)*(2*splitMass s i-p i)=inc s i := by
    dsimp only [splitMass]; field_simp; ring
  have shape u : fit u ↔ ∃ s,good s ∧ ∀ i ≤ N,u i=splitMass s i := by
    constructor
    · intro h; let s := fun i => decide (0≤M u i)
      have pre i (hi : i≤N) : M u i=signedM s i := by
        have sq := (eqV u i hi).mp (h i hi).2
        have st : (t i)^2=rad i := sq_sqrt (live i hi).le
        dsimp only [signedM,s]; split <;> rename_i z <;> simp only [decide_eq_true_eq] at z <;>
          nlinarith only [z,sq,st,tr i,sq_nonneg (M u i+t i),sq_nonneg (M u i-t i)]
      have e i (hi : i≤N) : ((i:ℝ)+1)*(2*u i-p i)=inc s i := by
        cases i with
        | zero => simpa [M,inc] using pre 0 hi
        | succ i =>
          have a := incr u i; rw [pre _ hi,pre _ (by omega)] at a
          simp only [inc,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]; linarith only [a]
      refine ⟨s,(budget s).mpr (fun i hi => ?_),fun i hi => ?_⟩
      · rw [←e _ hi,abs_mul,abs_of_pos (by positivity : 0<(i:ℝ)+1)]
        apply mul_le_mul_of_nonneg_left _ (by positivity); rw [abs_le]
        exact ⟨by linarith only [(h i hi).1.1],by linarith only [(h i hi).1.2]⟩
      · have same := mul_left_cancel₀ (by positivity : (i:ℝ)+1≠0) ((e _ hi).trans (scale s i).symm)
        linarith only [same]
    · rintro ⟨s,g,eq⟩
      have pre i (hi : i≤N) : M u i=signedM s i := by
        induction i with
        | zero => have z := scale s 0; rw [←eq 0 hi] at z; simpa [M,inc] using z
        | succ i ih => rw [incr,ih (by omega),eq _ hi,scale]; simp [inc]
      intro i hi; have bd := (budget s).mp g i hi; rw [abs_le] at bd
      have e := scale s i; rw [←eq _ hi] at e
      have f : 0<(i:ℝ)+1 := by positivity
      refine ⟨⟨?_,?_⟩,(eqV u i hi).mpr ?_⟩
      · apply nonneg_of_mul_nonneg_right (a := (i:ℝ)+1) _ f; dsimp only [cap] at bd
        linarith only [bd.1,e]
      · apply (mul_le_mul_iff_right₀ f).mp; dsimp only [cap] at bd; linarith only [bd.2,e]
      · rw [pre _ hi]; dsimp only [signedM]
        split <;> simpa only [neg_sq] using sq_sqrt (live i hi).le
  refine ⟨⟨?_,?_⟩,shape⟩
  · rintro ⟨u,h⟩; obtain ⟨s,g,_⟩ := (shape u).mp h
    refine ⟨g.1,fun i hi => ?_⟩; have v := g.2 i hi; split at v
    · exact v
    · exact (abs_sub_le_iff.mpr ⟨by linarith only [tr i],by linarith only [tr (i+1)]⟩).trans v
  · rintro ⟨l,b⟩; let s := fun _ : ℕ => true
    exact ⟨splitMass s,(shape _).mpr ⟨s,⟨l,fun i hi => by simpa [s] using b i hi⟩,fun _ _ => rfl⟩⟩

end MathlibExt.Probability
