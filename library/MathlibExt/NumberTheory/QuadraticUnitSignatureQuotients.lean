/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Unit signatures in three real quadratic integer rings

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, Example 1.8(b).
-/

namespace Zsqrtd
private abbrev G := ℤˣ × ℤˣ

private noncomputable def sig {d : ℤ} (u : (Zsqrtd d)ˣ) : G :=
  let a : ℝ := u.val.re; let b : ℝ := u.val.im * Real.sqrt d
  (if 0<a+b then 1 else -1,if 0<a-b then 1 else -1)

private def diag : Subgroup G where
  carrier := {z | z.1=z.2}
  one_mem' := rfl
  mul_mem' := by rintro ⟨a,b⟩ ⟨c,d⟩ h g; change a=b at h; change c=d at g; simp [h,g]
  inv_mem' := by rintro ⟨a,b⟩ h; change a=b at h; simp [h]

private lemma diag_range (d : ℤ) (hd : d = 3 ∨ d = 6) : Set.range (@sig d) = (diag : Set G) := by
  ext z; constructor
  · rintro ⟨u,rfl⟩; change (sig u).1=(sig u).2
    have un := (isUnit_iff_norm_isUnit _).mp u.isUnit
    have n : u.val.norm=1 := by
      rcases Int.isUnit_iff.mp un with h|h
      · exact h
      have im := congrArg (Int.castRingHom (ZMod 3)) h
      have no : ∀ a : ZMod 3, a*a≠ -1 := by decide
      rcases hd with rfl|rfl <;> exact False.elim (no _ (by
        simpa [norm_def,show (3 : ZMod 3)=0 by decide,show (6 : ZMod 3)=0 by decide] using im))
    have ns : (u.val.re:ℝ)*u.val.re-(d:ℝ)*u.val.im*u.val.im=1 := by exact_mod_cast n
    have sq := Real.sq_sqrt (show 0≤(d:ℝ) by rcases hd with rfl|rfl <;> norm_num)
    have eqn : ((u.val.re:ℝ)+u.val.im*Real.sqrt d)*(u.val.re-u.val.im*Real.sqrt d)=1 := by
      linear_combination ns - (u.val.im:ℝ)^2*sq
    rcases mul_pos_iff.mp (eqn ▸ (zero_lt_one : (0:ℝ)<1)) with h|h
    · simp only [sig,ite_eq_left h.1,ite_eq_left h.2]
    · simp only [sig,ite_eq_right h.1.not_gt,ite_eq_right h.2.not_gt]
  · intro h; change z.1=z.2 at h; obtain ⟨a,b⟩ := z; dsimp at h; subst b
    rcases Int.units_eq_one_or a with rfl|rfl
    · exact ⟨1,by norm_num [sig]⟩
    · exact ⟨-1,by norm_num [sig]⟩

/-- **Unit signature quotients for the real quadratic fields of radicands two, three and six.**
For a unit $a+b\sqrt d$ in $\mathbb Z[\sqrt d]$, take the signs of $a+b\sqrt d$ and
$a-b\sqrt d$ in that order. For $d=2$ all four sign pairs occur. For $d=3,6$ precisely
the two equal-sign pairs occur. Thus the respective sign quotient orders are $1,2,2$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03, Chapter V, Example 1.8(b), pp. 151–152, describes these sign quotients as the narrow-to-ordinary class group kernels and gives the examples. The congruence obstruction to norm minus one used here is derived here. -/
public theorem quadratic_unit_signature_quotients_two_three_six :
    let s := fun {d : ℤ} (u : (Zsqrtd d)ˣ) =>
      let a : ℝ := u.val.re; let b : ℝ := u.val.im * Real.sqrt d
      ((if 0<a+b then 1 else -1 : ℤˣ),(if 0<a-b then 1 else -1 : ℤˣ))
    let R := fun d : ℤ => Set.range (@s d)
    R 2=Set.univ ∧ R 3={z | z.1=z.2} ∧ R 6={z | z.1=z.2} ∧
      (Subgroup.closure (R 2)).index=1 ∧
      (Subgroup.closure (R 3)).index=2 ∧ (Subgroup.closure (R 6)).index=2 := by
  classical
  intro s R
  let u : (Zsqrtd 2)ˣ := ⟨⟨1,1⟩,⟨-1,1⟩,by decide,by decide⟩
  have all : R 2=Set.univ := by
    apply Set.eq_univ_of_forall; rintro ⟨a,b⟩
    rcases Int.units_eq_one_or a with rfl|rfl <;> rcases Int.units_eq_one_or b with rfl|rfl
    · exact ⟨1,by norm_num [s]⟩
    · refine ⟨u,?_⟩; dsimp [s,u]; norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
    · refine ⟨-u,?_⟩; dsimp [s,u]; norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
    · exact ⟨-1,by norm_num [s]⟩
  have three : R 3=diag := diag_range 3 (Or.inl rfl)
  have six : R 6=diag := diag_range 6 (Or.inr rfl)
  have card : Nat.card ℤˣ=2 := by rw [Nat.card_eq_fintype_card]; decide
  let e : diag ≃ ℤˣ := ⟨fun x => x.val.1,fun a => ⟨(a,a),rfl⟩,
    fun ⟨⟨a,b⟩,h⟩ => Subtype.ext (Prod.ext rfl h), fun _ => rfl⟩
  have cd := (Nat.card_congr e).trans card
  have idx := diag.index_mul_card
  rw [cd,Nat.card_prod,card] at idx
  refine ⟨all,three,six,by simp [all],?_,?_⟩
  · rw [three,Subgroup.closure_eq]; omega
  · rw [six,Subgroup.closure_eq]; omega

end Zsqrtd
