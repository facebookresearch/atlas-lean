/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Censored two-label supports of repeated draws

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan repeats independent tests. The unordered support of three categorical
draws and the positive endpoint-specific efficiencies are introduced here.
-/

@[expose] public section
namespace MathlibExt.Probability.CensoredDoubletonTripleHistogram
open Finset

/-- **Frequency of a named two-label support up to the common factor three.**
For three independent draws with masses $p_i$, the two possible multiplicity
patterns on different labels $i,j$ contribute a factor $p_i+p_j$ after one
factor of each mass is removed. Each effective gain $e_i$ includes that mass
and the corresponding label's positive response factor. Self-pairs are not
observations. No normalization by the retained fraction is performed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan repeats independent trials. Here each retained triple reports its
two-label support through two private response factors. -/
noncomputable def cell {I : Type*} (p e : I → ℝ) (i j : I) := e i * e j * (p i+p j)

private theorem det {I : Type*} (H : I → I → ℝ) (p e : I → ℝ) (h : H = cell p e) (i a b c d : I) :
    H i i*(H a c*H b d-H a d*H b c)=H i c*(H b d*H a i-H a d*H b i)+
      H i d*(H a c*H b i-H b c*H a i) := by subst H; dsimp [cell]; ring

/-- **Absolute two-label rates identify the normalized law up to a reciprocal fit.**
Both laws on the same finite nonempty label set are strictly positive and
normalized, and all effective gains are strictly positive. For each label
suppose two other rows and two other columns are available, disjoint across
the row and column sets and with a nonzero reference minor. Agreement at all
distinct pairs is equivalent to identical laws and gains, or one positive
constant $c$ with rival mass $c^2/p_i$ and rival gain $e_i p_i/c$ throughout.
The reciprocal choice is always realizable with a normalized law. No separate
upper bound on effective gains is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan discusses repeated independent decisions. This classification concerns
a censored support histogram rather than the error of a majority decision. -/
theorem classify {I : Type*} [Fintype I] (o : I) (p e P E : I → ℝ)
    (pos : ∀ i, 0 < p i ∧ 0 < e i ∧ 0 < P i ∧ 0 < E i)
    (norm : (∑ i, p i) = 1 ∧ (∑ i, P i) = 1)
    (separate : ∀ i, ∃ a b c d, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      cell p e a c * cell p e b d ≠ cell p e a d * cell p e b c) :
    ((∀ i j,i≠j → cell p e i j=cell P E i j) ↔
      (p=P ∧ e=E) ∨ ∃ c>0,∀ i,P i=c^2/p i ∧ E i=e i*p i/c) ∧
      ∃ c>0,(∑ i,c^2/p i)=1 ∧
        ∀ i j,cell p e i j=cell (fun i ↦ c^2/p i) (fun i ↦ e i*p i/c) i j := by
  classical
  have twin (c : ℝ) (pc : 0<c) i j :
      cell p e i j=cell (fun i ↦ c^2/p i) (fun i ↦ e i*p i/c) i j := by
    dsimp [cell]; field_simp [pc.ne',(pos i).1.ne',(pos j).1.ne']; ring
  constructor
  · constructor
    · intro off; have full i j : cell p e i j=cell P E i j := by
        by_cases eq : i=j
        · subst j; obtain ⟨a,b,c,d,ia,ib,ic,id,ac,ad,bc,bd,nz⟩ := separate i
          apply mul_right_cancel₀ (sub_ne_zero.mpr nz)
          have h := det _ p e rfl i a b c d; have k := det _ P E rfl i a b c d
          rw [←off a c ac,←off b d bd,←off a d ad,←off b c bc,←off i c ic,
            ←off a i ia.symm,←off b i ib.symm,←off i d id] at k
          exact h.trans k.symm
        · exact off i j eq
      let r := fun i ↦ E i/e i; have gain i : r i*e i=E i := div_mul_cancel₀ _ (pos i).2.1.ne'
      have rp i : 0<r i := div_pos (pos i).2.2.2 (pos i).2.1
      have sums i j : p i+p j=r i*r j*(P i+P j) := by
        have h := full i j; dsimp only [cell] at h; rw [←gain i,←gain j] at h
        apply mul_left_cancel₀ (mul_pos (pos i).2.1 (pos j).2.1).ne'; linear_combination h
      have diag i : p i=r i^2*P i := by linear_combination (sums i i)/2
      have split i j : r i=r j ∨ r i*P i=r j*P j := by
        have z : (r i-r j)*(r i*P i-r j*P j)=0 := by linear_combination sums i j-diag i-diag j
        exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
      by_cases flat : ∀ i,r i=r o
      · left; have z := sum_congr (s₁:=univ) rfl (fun i _ ↦ diag i)
        simp_rw [flat] at z; rw [←mul_sum,norm.1,norm.2,mul_one] at z
        have one : r o=1 := by nlinarith only [rp o,z]
        constructor <;> funext i
        · simpa only [flat i,one,one_pow,one_mul] using diag i
        · simpa only [flat i,one,one_mul] using gain i
      · push Not at flat; obtain ⟨a,ne⟩ := flat
        let c := r o*P o; have stable i : r i*P i=c := by
          rcases split i o with h|h
          · have z := (split i a).resolve_left (fun t ↦ ne (t.symm.trans h))
            exact z.trans ((split a o).resolve_left ne)
          · exact h
        have pc : 0<c := mul_pos (rp o) (pos o).2.2.1
        right; refine ⟨c,pc,fun i ↦ ⟨?_,?_⟩⟩
        · apply (eq_div_iff (pos i).1.ne').mpr; rw [diag,←stable i]; ring
        · apply (eq_div_iff pc.ne').mpr; rw [←gain i,diag,←stable i]; ring
    · rintro (⟨rfl,rfl⟩|⟨c,pc,h⟩) i j _
      · rfl
      · simpa only [(fun i ↦ (h i).1),(fun i ↦ (h i).2),cell] using twin c pc i j
  · let z := ∑ i,(1/p i)
    have pz : 0<z := sum_pos (fun i _ ↦ one_div_pos.mpr (pos i).1) ⟨o,mem_univ _⟩
    let c := Real.sqrt (1/z); have pc : 0<c := Real.sqrt_pos.mpr (one_div_pos.mpr pz)
    refine ⟨c,pc,?_,twin c pc⟩; have cc : c^2=1/z := Real.sq_sqrt (one_div_nonneg.mpr pz.le)
    simp_rw [div_eq_mul_one_div (c^2)]; rw [←mul_sum]; change c^2*z=1; rw [cc]; field_simp

end MathlibExt.Probability.CensoredDoubletonTripleHistogram
