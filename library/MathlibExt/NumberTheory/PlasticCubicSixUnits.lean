/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Six units from the cubic relation $t^3=t+1$

## References

* P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
  September 2026, §5, Exercise 23, p. 64.
-/

namespace MetaMathlibExt
open scoped NumberField

private lemma formulas {K : Type*} [Field K] [CharZero K] {t : K} (h : t ^ 3 = t + 1) :
    t-1=t^(-4:ℤ) ∧ t^2-1=t^(-1:ℤ) ∧ t^3-1=t ∧
      (t-2)^2/(t+3)=t^(-8:ℤ) ∧ (2*t-1)^2/(t+5)=t^(-3:ℤ) := by
  have ht : t ≠ 0 := by intro he; simp [he] at h
  have h3 : t+3 ≠ 0 := by
    intro he; have he' : t = -3 := by linear_combination he
    rw [he'] at h; norm_num at h
  have h5 : t+5 ≠ 0 := by
    intro he; have he' : t = -5 := by linear_combination he
    rw [he'] at h; norm_num at h
  norm_num only [zpow_neg,zpow_natCast,zpow_one]
  refine ⟨?_,?_,by linear_combination h,?_,?_⟩
  · field_simp; linear_combination (t^2-t+1)*h
  · field_simp; linear_combination h
  · field_simp; linear_combination (3-2*t+2*t^2+t^3-3*t^4+5*t^5-4*t^6+t^7)*h
  · field_simp; linear_combination ((5)*t^0+(-4)*t^1+(4)*t^2)*h

/-- **Six explicit units in the plastic cubic field.**
Let $K$ be a number field, $t$ an algebraic integer in $K$ with $t^3=t+1$, and suppose $t$
is positive at a real embedding of $K$. The six numbers $t,t-1,t^2-1,t^3-1,(t-2)^2/(t+3)$
and $(2t-1)^2/(t+5)$ are powers of the unit $t$ with respective exponents $1,-4,-1,1,-8,-3$.
They generate precisely its cyclic subgroup of integral units, which excludes $-1$.

Source: posed as an exercise in P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
§5, Exercise 23, p. 64. The formulation in any containing number field is derived here. -/
public theorem plastic_cubic_six_units {K : Type*} [Field K] [NumberField K]
    (t : 𝓞 K) (ht : t ^ 3 = t + 1) (σ : K →+* ℝ) (hpos : 0 < σ (t : K)) :
    ∃ u : (𝓞 K)ˣ, u.val=t ∧
      let T := (t:K)
      let V (i : ℤ) := ((u^i).val : K)
      T-1=V (-4) ∧ T^2-1=V (-1) ∧ T^3-1=V 1 ∧
        (T-2)^2/(T+3)=V (-8) ∧ (2*T-1)^2/(T+5)=V (-3) ∧
        Subgroup.closure ({u,u^(-4:ℤ),u^(-1:ℤ),u^(-8:ℤ),u^(-3:ℤ)} : Set (𝓞 K)ˣ) =
          Subgroup.zpowers u ∧ (-1 : (𝓞 K)ˣ) ∉ Subgroup.zpowers u := by
  have H : t*(t^2-1)=1 := by linear_combination ht
  let u : (𝓞 K)ˣ := ⟨t,t^2-1,H,by rw [mul_comm]; exact H⟩
  let j := algebraMap (𝓞 K) K
  have hf := congrArg j ht
  simp only [map_pow,map_add,map_one] at hf
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := formulas hf
  have hv (i : ℤ) : j (u^i).val=(j t)^i := by
    let F := Units.map j.toMonoidHom
    change (F (u^i)).val = _; rw [map_zpow,Units.val_zpow_eq_zpow_val]; rfl
  refine ⟨u,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h₁.trans (hv _).symm
  · exact h₂.trans (hv _).symm
  · simpa only [zpow_one] using h₃
  · exact h₄.trans (hv _).symm
  · exact h₅.trans (hv _).symm
  · apply le_antisymm
    · apply (Subgroup.closure_le _).2; intro a ha
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;>
        first | exact Subgroup.mem_zpowers _ | exact Subgroup.zpow_mem_zpowers ..
    · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  · rintro ⟨n,he⟩
    have h := congrArg (fun v : (𝓞 K)ˣ ↦ σ (j v.val)) he
    change σ (j (u^n).val) = σ (j (-1)) at h
    rw [hv,map_zpow₀,map_neg,map_one,map_neg,map_one] at h
    have := zpow_pos hpos n; change 0 < σ (j t)^n at this; linarith

end MetaMathlibExt
