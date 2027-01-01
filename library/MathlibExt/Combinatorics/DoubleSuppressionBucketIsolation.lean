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
# Single-key isolation with two suppression intensities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary collisions, pp. 66–67. Vadhan requires injective addresses for a perfect
dictionary. The independent activation and suppression experiment and reconstruction are proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DoubleSuppressionBucketIsolation
open Finset
variable {I B : Type*} [Fintype I] [DecidableEq I] [DecidableEq B]

/-- **Observed sole-active report mass for a named resident.** A key $i$ must be
active, detected by its own sensor, and alone among active keys with the same fixed bucket.
Activation events are independent; the efficiency multiplies the probability of isolation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary collisions, pp. 66–67. Vadhan uses collision-free addresses for
dictionary lookup. The independently activated directory report is defined here. -/
noncomputable def sole (h : I → B) (p e : I → ℝ) (i : I) :=
  e i*p i*∏ k ∈ (univ.erase i).filter (fun k ↦ h k=h i), (1-p k)

/-- **Two competitor-suppression intensities calibrate the isolation experiment.**
All activities are strictly interior, reporting efficiencies positive, and one suppression
attempt succeeds with strictly positive chance at most one. Test one competitor at a time.
Use two independent Bernoulli attempts with the same success probability, jointly independent
of all original activations. They leave other keys and conditional reporting efficiencies
unchanged and multiply the competitor’s original activity by the squared miss chance.
The positive-gain pairs identify bucket membership. For every resident with a partner, a
pair of relative gains gives its suppression chance and activity. Once a bucket's activities
are known the baseline reports give the efficiencies. For an isolated resident the two
strictly interior activity-efficiency factorizations in the example cannot be separated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary collisions, pp. 66–67. Vadhan studies key collisions. The
suppress-and-remeasure experiment and its detector calibration are proved here. -/
theorem calibrate (h : I → B) (p e s : I → ℝ) (inside : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (sensor : ∀ i, 0 < e i) (hit : ∀ i, s i ∈ Set.Ioc (0 : ℝ) 1) :
    let H := fun i ↦ (univ.erase i).filter (fun k ↦ h k=h i)
    let base := sole h p e
    let gain := fun i j (k : ℕ) ↦ sole h (Function.update p j (p j*(1-s j)^k)) e i/base i-1
    (∀ i j,i≠j → (0 < gain i j 1 ↔ h i=h j)) ∧
      (∀ i j,i≠j → h i=h j → let a := gain i j 1; let b := gain i j 2
        2-b/a=s j ∧ a/(a+(2-b/a))=p j) ∧
      (∀ i,base i/(p i*∏ k ∈ H i,(1-p k))=e i) ∧
      ((1/4:ℝ)*(1/2)=(1/2)*(1/4) ∧ (1/4:ℝ)≠1/2) := by
  classical
  intro H base gain
  have prodPos i : 0 < ∏ k ∈ H i,(1-p k) := prod_pos fun k _ ↦ sub_pos.mpr (inside k).2
  have raw i j (ij : i≠j) (u : ℝ) :
      sole h (Function.update p j (p j*(1-u))) e i/base i-1=
        if h i=h j then u*p j/(1-p j) else 0 := by
    change (e i*Function.update p j _ i*(∏ k ∈ H i,(1-Function.update p j _ k)))/
      (e i*p i*(∏ k ∈ H i,(1-p k)))-1=_
    rw [Function.update_of_ne ij]; by_cases eq : h i=h j
    · have mem : j∈H i := by simp [H,Ne.symm ij,eq]
      let Z := ∏ k ∈ (H i).erase j,(1-p k)
      have nz : 0 < Z := prod_pos fun k _ ↦ sub_pos.mpr (inside k).2
      have part := prod_erase_mul (H i) (fun k ↦ 1-p k) mem
      have alt := prod_erase_mul (H i) (fun k ↦ 1-Function.update p j (p j*(1-u)) k) mem
      have stable : (∏ k ∈ (H i).erase j,(1-Function.update p j (p j*(1-u)) k))=Z := by
        apply prod_congr rfl; intro k hk; rw [Function.update_of_ne (mem_erase.mp hk).1]
      rw [← alt,stable,Function.update_self,← part,ite_eq_left eq]
      change e i*p i*(Z*(1-p j*(1-u)))/(e i*p i*(Z*(1-p j)))-1=_
      field_simp [(sensor i).ne',(inside i).1.ne',nz.ne',(sub_pos.mpr (inside j).2).ne']; ring
    · have stable k (mem : k∈H i) : k≠j := by
        intro kj; subst k; exact eq (mem_filter.mp mem).2.symm
      rw [ite_eq_right eq,prod_congr rfl (fun k hk ↦ by rw [Function.update_of_ne (stable k hk)])]
      have pos := mul_pos (mul_pos (sensor i) (inside i).1) (prodPos i)
      rw [div_self pos.ne',sub_self]
  have first i j (ij : i≠j) : gain i j 1=if h i=h j then s j*p j/(1-p j) else 0 := by
    simpa only [gain,pow_one] using raw i j ij (s j)
  refine ⟨?_,?_,?_,by norm_num⟩
  · intro i j ij; rw [first i j ij]; split_ifs with eq
    · exact ⟨fun _ ↦ eq,fun _ ↦ div_pos (mul_pos (hit j).1 (inside j).1) (sub_pos.mpr (inside j).2)⟩
    · simp [eq]
  · intro i j ij eq a b; have aa : a=s j*p j/(1-p j) := by
      dsimp only [a]; rw [first i j ij,ite_eq_left eq]
    have bb : b=(1-(1-s j)^2)*p j/(1-p j) := by
      dsimp only [b,gain]; convert raw i j ij (1-(1-s j)^2) using 1 <;> simp [eq]
    rw [aa,bb]; have nz := (sub_pos.mpr (inside j).2).ne'
    have e1 : 2-((1-(1-s j)^2)*p j/(1-p j))/(s j*p j/(1-p j))=s j := by
      field_simp [nz,(hit j).1.ne',(inside j).1.ne']; ring
    rw [e1]; refine ⟨rfl,?_⟩
    have pos := div_pos (mul_pos (hit j).1 (inside j).1) (sub_pos.mpr (inside j).2)
    apply (div_eq_iff (add_pos pos (hit j).1).ne').mpr
    field_simp [nz]; ring
  · intro i; change (e i*p i*_)/(p i*_)=e i
    rw [mul_assoc,mul_div_cancel_right₀ _ (mul_pos (inside i).1 (prodPos i)).ne']

end MathlibExt.Combinatorics.DoubleSuppressionBucketIsolation
