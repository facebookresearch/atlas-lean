/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unknown gains on two root inventories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomials by point values. The two cleared
readouts and their coupled reconstruction from exclusive roots are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ColoredRootMultiplicityGains
open Finset Polynomial

/-- **Cleared simple-pole numerator on a catalog of possible message roots.** The
weight at $r$ multiplies the product of the linear factors for all other catalog
roots. For root multiplicity weights this is the logarithmic derivative multiplied
by one copy of each catalog factor, rather than by the full message polynomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomials by their values. The simple-pole
numerator for mixed multiplicity readouts is defined here. -/
noncomputable def numerator (K : Finset ℝ) (w : ℝ → ℝ) : ℝ[X] :=
  ∑ r∈K,C (w r)*∏ z∈K.erase r,(X-C z)

/-- **Two exclusive roots calibrate two hidden gains without being named in advance.**
On a fixed finite catalog each proposed pair of monic split messages has a root
exclusive to each of its two channels. The gains are real and strictly ordered in each
model. At least as many sample sites as catalog roots suffice. The ordinary and weighted
numerators identify both gains and all multiplicities on the catalog. Sample and root
sites need not coincide. Multiplicities away from the prescribed catalog are not used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses point values as code symbols. The paired numerator
readouts and separation of colored multiplicities and gains are proved here. -/
theorem identify (K S : Finset ℝ) (x y X' Y : ℝ → ℕ) (a b A B : ℝ) (ab : a < b)
    (AB : A < B) (many : K.card ≤ S.card) :
    let pure := fun (f g : ℝ → ℕ) ↦ ∃ r∈K,0<f r ∧ g r=0
    let obs := fun (f g : ℝ → ℕ) (a b : ℝ) z ↦
      ((numerator K (fun r ↦ (f r:ℝ)+g r)).eval z,(numerator K (fun r ↦ a*f r+b*g r)).eval z)
    pure x y → pure y x → pure X' Y → pure Y X' →
      ((∀ z∈S,obs x y a b z=obs X' Y A B z) ↔ a=A ∧ b=B ∧ ∀ r∈K,x r=X' r ∧ y r=Y r) := by
  classical
  rintro pure obs px py pX pY
  have recover (w v : ℝ → ℝ) (eq : ∀ z∈S,(numerator K w).eval z=(numerator K v).eval z)
      r (hr : r∈K) :
      w r=v r := by
    have deg (w : ℝ → ℝ) : (numerator K w).natDegree≤K.card-1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr; intro d hd; simp only [numerator,finsetSum_coeff]
      apply sum_eq_zero; intro z hz; apply coeff_eq_zero_of_natDegree_lt
      apply lt_of_le_of_lt (natDegree_C_mul_le ..) _; apply lt_of_le_of_lt (natDegree_prod_le ..) _
      simpa only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hz] using hd
    have E : numerator K w=numerator K v := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun z : S ↦ (z:ℝ)) Subtype.val_injective
        (fun i ↦ eq _ i.2)
      have h := card_pos.mpr ⟨r,hr⟩; simp only [Fintype.card_coe]
      have := deg w; have := deg v; omega
    have atRoot (u : ℝ → ℝ) : (numerator K u).eval r=u r*∏ z∈K.erase r,(r-z) := by
      simp only [numerator,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
      rw [sum_eq_single_of_mem r hr]; intro z hz ne; apply mul_eq_zero_of_right
      apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne,hr⟩); ring
    have nz : (∏ z∈K.erase r,(r-z))≠0 :=
      prod_ne_zero_iff.mpr (fun z hz ↦ sub_ne_zero.mpr (Ne.symm (mem_erase.mp hz).1))
    apply mul_right_cancel₀ nz; rw [← atRoot,← atRoot,E]
  constructor
  · intro O
    have sum r (hr : r∈K) := recover _ _ (fun z hz ↦ congrArg Prod.fst (O z hz)) r hr
    have mix r (hr : r∈K) := recover _ _ (fun z hz ↦ congrArg Prod.snd (O z hz)) r hr
    change ∀ r∈K,(x r:ℝ)+y r=X' r+Y r at sum
    change ∀ r∈K,a*x r+b*y r=A*X' r+B*Y r at mix
    have bound (f g u v : ℝ → ℕ) (a b A B : ℝ) (le : A<B) (p : pure f g)
        (hs : ∀ r∈K,(f r:ℝ)+g r=u r+v r) (hw : ∀ r∈K,a*f r+b*g r=A*u r+B*v r) : A≤a := by
      obtain ⟨r,hr,nz,z⟩ := p; have l := hs r hr; have w := hw r hr; rw [z] at l w
      push_cast at l w; have N : 0<(f r:ℝ) := by exact_mod_cast nz
      apply le_of_mul_le_mul_right (a := (f r:ℝ)) _ N
      nlinarith only [l,w,mul_nonneg (sub_nonneg.mpr le.le) (Nat.cast_nonneg (v r) (α := ℝ)),
        congrArg (fun z ↦ A*z) l]
    have aa := le_antisymm
      (bound _ _ _ _ _ _ _ _ ab pX (fun r h ↦ (sum r h).symm) (fun r h ↦ (mix r h).symm))
      (bound _ _ _ _ _ _ _ _ AB px sum mix)
    have upper (f g u v : ℝ → ℕ) (a b A B : ℝ) (le : A<B) (p : pure g f)
        (hs : ∀ r∈K,(f r:ℝ)+g r=u r+v r) (hw : ∀ r∈K,a*f r+b*g r=A*u r+B*v r) : b≤B := by
      have e := bound g f v u (-b) (-a) (-B) (-A) (by linarith) p
        (fun r h ↦ by linear_combination hs r h) (fun r h ↦ by linear_combination -(hw r h))
      linarith only [e]
    have bb := le_antisymm (upper _ _ _ _ _ _ _ _ AB py sum mix)
      (upper _ _ _ _ _ _ _ _ ab pY (fun r h ↦ (sum r h).symm) (fun r h ↦ (mix r h).symm))
    refine ⟨aa,bb,?_⟩; subst A; subst B; intro r hr
    have e : (x r:ℝ)=X' r := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ab.ne); linear_combination mix r hr-b*sum r hr
    exact ⟨by exact_mod_cast e,by exact_mod_cast (show (y r:ℝ)=Y r by linarith only [sum r hr,e])⟩
  · rintro ⟨rfl,rfl,h⟩ z _; simp only [obs,numerator,eval_finsetSum,Prod.mk.injEq]; constructor <;>
      apply sum_congr rfl <;> intro r hr <;> rw [(h r hr).1,(h r hr).2]

end MathlibExt.InformationTheory.ColoredRootMultiplicityGains
