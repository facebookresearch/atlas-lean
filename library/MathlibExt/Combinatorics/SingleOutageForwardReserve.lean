/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Capacity reserve for consecutive bucket spills

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes a static address table. The divisible-load
forward-spill model, unknown outage and sharp reserve rule are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SingleOutageForwardReserve
open Finset

/-- **Forward spill with zero service at a failed bucket.** Fresh arrivals and any
spill from the previous slot are served up to baseline capacity plus a uniform
reserve. At the failed slot the entire amount passes on. The initial backlog is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes a static table of hashed addresses. This
consecutive-bucket flow under a complete one-slot outage is defined here. -/
def spill (a c : ℕ → ℝ) (r : ℝ) (f : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => max 0 (spill a c r f k+(a k-(if k=f then 0 else c k+r)))

/-- **Worst-interval prices give the least uniform reserve against any one outage.**
Take positive length, nonnegative arrivals, capacities and backlog cap $B$. Every
single arrival must fit the cap, even with unlimited reserve elsewhere. Subject to
that, consider every interval of length at least two and each possible failed slot
inside it. Its price is the baseline net arrival plus the lost capacity minus $B$,
divided by its number of surviving slots. The maximum price together with zero is
the exact least feasible reserve. Both the prefix and suffix of the table matter;
no fictitious drain after the final slot is counted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses static bucket hashing. The unknown-outage
reserve design and its attainable interval certificate are derived here. -/
theorem least (n : ℕ) (a c : ℕ → ℝ) (B : ℝ) (pb : 0 ≤ B) (pos : 0 < n)
    (nn : ∀ i < n, 0 ≤ c i) :
    let base := fun i j ↦ ∑ k∈Ico i j,(a k-c k)
    let P := fun i j f ↦ if i≤f ∧ f<j ∧ i+1<j then (base i j+c f-B)/((j:ℝ)-i-1) else 0
    let U := range (n+1); let H := fun (v : ℕ → ℝ) ↦ U.sup' (nonempty_range_iff.mpr (by omega)) v
    let best := max 0 (H fun i ↦ H fun j ↦ H fun f ↦ P i j f)
    let ok := fun r ↦ 0≤r ∧ ∀ f<n,∀ j≤n,spill a c r f j≤B
    (∀ r,ok r ↔ (∀ i<n,a i≤B) ∧ best≤r) ∧ ((∃ r,ok r) ↔ ∀ i<n,a i≤B) := by
  classical
  intro base P U H best ok
  have intervals f r : (∀ j≤n,spill a c r f j≤B) ↔ ∀ i j,i≤j → j≤n →
      (∑ k∈Ico i j,(a k-(if k=f then 0 else c k+r)))≤B := by
    let v := fun k ↦ a k-(if k=f then 0 else c k+r)
    have bound i j (h : i≤j) : (∑ k∈Ico i j,v k)≤spill a c r f j := by
      induction j with
      | zero =>
        have eq : i=0 := by omega
        subst i; simp [spill]
      | succ j ih =>
        by_cases l : i≤j
        · rw [sum_Ico_succ_top l,spill]
          exact (add_le_add_left (ih l) (v j)).trans (le_max_right ..)
        · have eq : i=j+1 := by omega
          subst i; simp [spill]
    have touch j : ∃ i≤j,spill a c r f j=∑ k∈Ico i j,v k := by
      induction j with
      | zero => exact ⟨0,le_rfl,by simp [spill]⟩
      | succ j ih =>
        obtain ⟨i,l,e⟩ := ih; by_cases z : spill a c r f j+v j≤0
        · exact ⟨j+1,le_rfl,by rw [spill,max_eq_left z]; simp⟩
        · exact ⟨i,by omega,by rw [spill,max_eq_right (le_of_not_ge z),sum_Ico_succ_top l,e]⟩
    constructor
    · exact fun h i j l k ↦ (bound i j l).trans (h j k)
    · intro h j k; obtain ⟨i,l,e⟩ := touch j; rw [e]; exact h i j l k
  have total i j f r (l : i≤j) : (∑ k∈Ico i j,(a k-(if k=f then 0 else c k+r)))=
      base i j-((j:ℝ)-i)*r+(if f∈Ico i j then c f+r else 0) := by
    have one k : a k-(if k=f then 0 else c k+r)=a k-c k-r+(if k=f then c f+r else 0) := by
      by_cases h : k=f <;> simp [h]; ring
    simp only [one,sum_add_distrib,sum_sub_distrib,sum_ite_eq',sum_const,
      Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub l]
    dsimp only [base]; rw [sum_sub_distrib]
  have price r : best≤r ↔ 0≤r ∧ ∀ i≤n,∀ j≤n,∀ f≤n,P i j f≤r := by
    simp only [best,H,max_le_iff,sup'_le_iff,U,mem_range,Nat.lt_succ_iff]
  have main r : ok r ↔ (∀ i<n,a i≤B) ∧ best≤r := by
    constructor
    · rintro ⟨rr,h⟩; have cut f (hf : f<n) := (intervals f r).mp (h f hf)
      constructor
      · intro i hi; simpa using cut i hi i (i+1) (by omega) (by omega)
      · apply (price r).mpr; refine ⟨rr,?_⟩; intro i _ j hj f _; dsimp only [P]; split
        · rename_i good; obtain ⟨l,u,g⟩ := good; have e := cut f (by omega) i j (by omega) hj
          rw [total _ _ _ _ (by omega),ite_eq_left (mem_Ico.mpr ⟨l,u⟩)] at e
          apply (div_le_iff₀ (by exact_mod_cast (show (0:ℤ)<(j:ℤ)-i-1 by omega))).mpr
          linarith only [e]
        · exact rr
    · rintro ⟨small,pr⟩; obtain ⟨rr,all⟩ := (price r).mp pr; refine ⟨rr,?_⟩; intro f hf
      apply (intervals f r).mpr; intro i j h hj; rcases lt_or_eq_of_le h with l|rfl
      · have worst (u : ℕ) (hu : u∈Ico i j) : base i j-((j:ℝ)-i)*r+(c u+r)≤B := by
          obtain ⟨ui,uj⟩ := mem_Ico.mp hu; by_cases sz : i+1<j
          · have z := all i (by omega) j hj u (by omega); dsimp only [P] at z
            rw [ite_eq_left ⟨ui,uj,sz⟩,
              div_le_iff₀ (by exact_mod_cast (show (0:ℤ)<(j:ℤ)-i-1 by omega))] at z
            linarith only [z]
          · have eq : j=i+1 := by omega
            have eqU : u=i := by omega
            subst j u
            simp [base]; linarith only [small i (by omega)]
        rw [total _ _ _ _ h]; split
        · exact worst _ (by assumption)
        · have z := worst i (mem_Ico.mpr ⟨le_rfl,l⟩); linarith only [z,nn i (by omega),rr]
      · simpa using pb
  refine ⟨main,?_⟩; constructor
  · rintro ⟨r,h⟩; exact ((main r).mp h).1
  · intro h; exact ⟨best,(main best).mpr ⟨h,le_rfl⟩⟩

end MathlibExt.Combinatorics.SingleOutageForwardReserve
