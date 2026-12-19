/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.LambdaIntegralHecke

open CongruenceSubgroup MetaMathlibExt.DeligneSerre67

/-- The recurrences at `2` and `3` commute on any sequence. -/
example (e e' : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    heckeSeq 2 e (heckeSeq 3 e' c) n = heckeSeq 3 e' (heckeSeq 2 e c) n :=
  heckeSeq_comm (by norm_num) (by norm_num) (by norm_num) e e' c n

/-- At level `1`, weight `4` and trivial character, the family `heckeFamily` satisfies
`IsHeckeFamily`. -/
private theorem isHeckeFamily_heckeFamily_one_four :
    IsHeckeFamily (1 : DirichletCharacter ℂ 1) (heckeFamily 1 4 1) :=
  isHeckeFamily_heckeFamily (by norm_num) 1

/-- With `O = ℂ`, level `1`, weight `4`, trivial character and `p = 2`: the restriction of the
family to the λ-integral forms, coerced back to modular forms, is the classical `T₂` on each
form. -/
example (f : lambdaIntegral (⊤ : Subring ℂ) 1 ((4 : ℕ) : ℤ) (1 : DirichletCharacter ℂ 1)) :
    (lambdaIntegralHeckeT (fun _ => Subring.mem_top _) isHeckeFamily_heckeFamily_one_four
        Nat.prime_two (by norm_num) f : ModularForm (Gamma1 1) ((4 : ℕ) : ℤ)) =
      ModularForm.heckeTGamma1 Nat.prime_two (f : ModularForm (Gamma1 1) ((4 : ℕ) : ℤ)) := by
  have hf := ((mem_lambdaIntegral (O := (⊤ : Subring ℂ))).mp f.2).1
  have h2 : ¬2 ∣ 1 := by norm_num
  rw [coe_lambdaIntegralHeckeT_apply]
  refine ModularFormClass.eq_of_forall_qCoeff_eq (one_mem_strictPeriods_Gamma1 1) fun n => ?_
  rw [(isHeckeFamily_heckeFamily_one_four 2 Nat.prime_two h2 _ hf).2 n,
    ModularForm.qCoeff_heckeTGamma1 Nat.prime_two h2 hf, heckeCoeff]
  norm_num

/-- At level `2` the family `heckeFamily` is `0` at the prime `2`, which divides the level. -/
example (k : ℕ) (ε : DirichletCharacter ℂ 2) : heckeFamily 2 k ε 2 = 0 :=
  dite_eq_right fun h => h.2 dvd_rfl
