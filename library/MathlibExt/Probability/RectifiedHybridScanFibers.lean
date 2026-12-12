/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Coordinate ranges from opposing rectified scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, telescoping hybrids, p. 226. Vadhan uses signed differences along a hybrid chain. The
inverse from clipped directional scans is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.RectifiedHybridScanFibers
open Finset

/-- **Directional readouts of an increment with known incoming scan carries.** At a
site in the forward scan and the reverse scan take the positive part after adding its
signed increment. The old traces fix the two carries (including any discount).
Matching these pairs at every site preserves both recursions from their boundary values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, telescoping hybrids, p. 226. Vadhan studies adjacent hybrid differences. This pair of
rectified directional readouts is defined here. -/
def traces (a b x : ℝ) := (max 0 (a+x),max 0 (b+x))

/-- **All possible increments at one site of two rectified scans form an explicit interval.**
Assume a finite reference profile above its lower caps. Keep all named readouts and
the same aggregate drift. On a jointly silent site the local interval runs from its
lower cap to the smaller negated carry; otherwise it is the singleton original value.
The target must lie in its own local interval, and the remaining drift must lie between
the sums of the other local endpoints. These four inequalities suffice, even with just
one site or zero unused capacity. The carries may be arbitrary real numbers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, telescoping hybrids, p. 226. Vadhan telescopes signed hybrid differences. The local and
aggregate constraints for these clipped scans are proved here. -/
theorem range_iff {I : Type*} [Fintype I] [DecidableEq I] (a b x c : I → ℝ) (j : I)
    (cap : ∀ i, c i ≤ x i) (t : ℝ) :
    let quiet := fun i ↦ a i+x i≤0 ∧ b i+x i≤0
    let L := fun i ↦ if quiet i then c i else x i
    let H := fun i ↦ if quiet i then min (-a i) (-b i) else x i
    let O := (univ : Finset I).erase j; let T := ∑ i,x i
    (∃ y : I → ℝ,y j=t ∧ (∑ i,y i)=T ∧
      ∀ i,c i≤y i ∧ traces (a i) (b i) (x i)=traces (a i) (b i) (y i)) ↔
      L j≤t ∧ t≤H j ∧ (∑ i∈O,L i)≤T-t ∧ T-t≤∑ i∈O,H i := by
  classical
  intro quiet L H O T
  have localFit i z : c i≤z ∧ traces (a i) (b i) (x i)=traces (a i) (b i) z ↔ L i≤z ∧ z≤H i := by
    dsimp only [traces,L,H,quiet]; have h := cap i; simp only [Prod.mk.injEq]; split_ifs <;> grind
  have bounds i : L i≤H i := by have h := (localFit i (x i)).mp ⟨cap i,rfl⟩; exact h.1.trans h.2
  have total (f : I → ℝ) : (∑ i∈O,f i)+f j=∑ i,f i := sum_erase_add _ _ (mem_univ j)
  constructor
  · rintro ⟨y,v,s,ok⟩; have k := total y; rw [s,v] at k
    obtain ⟨l,r⟩ := (localFit j (y j)).mp (ok j); rw [v] at l r
    refine ⟨l,r,?_,?_⟩
    · have h := sum_le_sum (s := O) (fun i _ ↦ ((localFit i _).mp (ok i)).1); linarith only [h,k]
    · have h := sum_le_sum (s := O) (fun i _ ↦ ((localFit i _).mp (ok i)).2); linarith only [h,k]
  · rintro ⟨l,r,u,v⟩; let gap := (∑ i∈O,H i)-(∑ i∈O,L i); let rem := T-t-(∑ i∈O,L i)
    have rr : 0≤rem ∧ rem≤gap := by dsimp [gap,rem]; constructor <;> linarith only [u,v]
    let q := if gap=0 then (0:ℝ) else rem/gap
    have mix : 0≤q ∧ q≤1 ∧ q*gap=rem := by
      by_cases z : gap=0
      · have e : rem=0 := le_antisymm (rr.2.trans_eq z) rr.1
        simp [q,z,e]
      · have g : 0<gap := lt_of_le_of_ne (rr.1.trans rr.2) (Ne.symm z)
        rw [show q=rem/gap by simp [q,z]]
        exact ⟨div_nonneg rr.1 g.le,(div_le_one g).mpr rr.2,div_mul_cancel₀ _ z⟩
    let y := fun i ↦ if i=j then t else L i+q*(H i-L i)
    have rest : (∑ i∈O,y i)=(∑ i∈O,L i)+rem := by
      calc _ = ∑ i∈O,(L i+q*(H i-L i)) := sum_congr rfl (fun i hi ↦ by simp [y,(mem_erase.mp hi).1])
           _ = _ := by rw [sum_add_distrib,← mul_sum,sum_sub_distrib]; exact congrArg _ mix.2.2
    have atj : y j=t := by simp [y]
    refine ⟨y,atj,?_,fun i ↦ (localFit i _).mpr ?_⟩
    · have k := total y; rw [rest,atj] at k; dsimp only [rem] at k; linarith only [k]
    · by_cases h : i=j
      · subst i; rw [atj]; exact ⟨l,r⟩
      · simp only [y,h, ↓reduceIte]; have k := sub_nonneg.mpr (bounds i)
        exact ⟨by nlinarith only [mul_nonneg mix.1 k],
          by nlinarith only [mul_nonneg (sub_nonneg.mpr mix.2.1) k]⟩

end MathlibExt.Probability.RectifiedHybridScanFibers
