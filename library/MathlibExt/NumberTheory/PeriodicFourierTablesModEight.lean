/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Two cyclic Fourier tables

We use Mathlib's discrete Fourier transform with counting measure and negative exponent.
Pairing the odd eighth roots with their negatives allows the table entries to be evaluated
without a choice of square root of the imaginary unit.
-/

namespace MathlibExt.NumberTheory
open Complex Finset

private lemma character_row : ∀ j : ZMod 8, ZMod.stdAddChar j =
    ![1, ZMod.stdAddChar (1 : ZMod 8), I, I * ZMod.stdAddChar (1 : ZMod 8),
      -1, -ZMod.stdAddChar (1 : ZMod 8), -I, -I * ZMod.stdAddChar (1 : ZMod 8)] j := by
  let χ := ZMod.stdAddChar (N := 8)
  have h2 : χ 2 = I := by
    change ZMod.stdAddChar (2 : ℤ) (N := 8) = I
    rw [ZMod.stdAddChar_coe]; convert exp_pi_div_two_mul_I using 2; norm_num; ring
  have h3 : χ 3 = I * χ 1 := by rw [show (3:ZMod 8)=2+1 by decide,χ.map_add_eq_mul,h2]
  have h4 : χ 4 = -1 := by rw [show (4:ZMod 8)=2+2 by decide,χ.map_add_eq_mul,h2,I_mul_I]
  have h5 : χ 5 = -χ 1 := by rw [show (5:ZMod 8)=4+1 by decide,χ.map_add_eq_mul,h4,neg_one_mul]
  have h6 : χ 6 = -I := by rw [show (6:ZMod 8)=4+2 by decide,χ.map_add_eq_mul,h4,h2,neg_one_mul]
  have h7 : χ 7 = -I * χ 1 := by rw [show (7:ZMod 8)=6+1 by decide,χ.map_add_eq_mul,h6]
  intro j; fin_cases j
  exacts [χ.map_zero_eq_one,rfl,h2,h3,h4,h5,h6,h7]

/-- **Two periodic sequences modulo eight and their Fourier transforms.**
On $\mathbb Z/8\mathbb Z$, with $\hat f(k)=\sum_j f(j)e^{-2\pi ijk/8}$, the sequence
$1,2,1,2,1,2,1,2$ has transform $12,0,0,0,-4,0,0,0$, and $5,3,1,1,5,3,1,1$ has transform
$20,0,8-4i,0,4,0,8+4i,0$, listed from $k=0$ to $k=7$. This is Fourier analysis on the additive group
of residue classes, not a transform on the group of units.

Source: Keith Conrad, *Characters of finite abelian groups*, Examples 4.9–4.10,
Tables 4–5, p. 16, <https://kconrad.math.uconn.edu/blurbs/grouptheory/charthy.pdf>. -/
public theorem periodic_fourier_tables_mod_eight :
    ZMod.dft (N := 8) (![1,2,1,2,1,2,1,2] : Fin 8 → ℂ) = ![12,0,0,0,-4,0,0,0] ∧
      ZMod.dft (N := 8) (![5,3,1,1,5,3,1,1] : Fin 8 → ℂ) = ![20,0,8-4*I,0,4,0,8+4*I,0] := by
  have expand (a : ZMod 8 → ℂ) (k : ZMod 8) : ZMod.dft (N := 8) a k =
      ∑ j : ZMod 8, ZMod.stdAddChar (N := 8) (-(j*k)) * a j := ZMod.dft_apply (N := 8) a k
  let w := ZMod.stdAddChar (1 : ZMod 8)
  constructor <;> funext k
  all_goals
    refine (expand _ (k : ZMod 8)).trans ?_
    simp_rw [character_row (-( _ * k))]
    change (∑ j : Fin 8, _) = _
    fin_cases k <;> simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  · change 1*1+(1*2+(1*1+(1*2+(1*1+(1*2+(1*1+(1*2+(0)))))))) = 12
    ring
  · change 1*1+((-I*w)*2+((-I)*1+((-w)*2+((-1)*1+((I*w)*2+(I*1+(w*2+(0)))))))) = 0
    ring
  · change 1*1+((-I)*2+((-1)*1+(I*2+(1*1+((-I)*2+((-1)*1+(I*2+(0)))))))) = 0
    ring
  · change 1*1+((-w)*2+(I*1+((-I*w)*2+((-1)*1+(w*2+((-I)*1+((I*w)*2+(0)))))))) = 0
    ring
  · change 1*1+((-1)*2+(1*1+((-1)*2+(1*1+((-1)*2+(1*1+((-1)*2+(0)))))))) = -4
    ring
  · change 1*1+((I*w)*2+((-I)*1+(w*2+((-1)*1+((-I*w)*2+(I*1+((-w)*2+(0)))))))) = 0
    ring
  · change 1*1+(I*2+((-1)*1+((-I)*2+(1*1+(I*2+((-1)*1+((-I)*2+(0)))))))) = 0
    ring
  · change 1*1+(w*2+(I*1+((I*w)*2+((-1)*1+((-w)*2+((-I)*1+((-I*w)*2+(0)))))))) = 0
    ring
  · change 1*5+(1*3+(1*1+(1*1+(1*5+(1*3+(1*1+(1*1+(0)))))))) = 20
    ring
  · change 1*5+((-I*w)*3+((-I)*1+((-w)*1+((-1)*5+((I*w)*3+(I*1+(w*1+(0)))))))) = 0
    ring
  · change 1*5+((-I)*3+((-1)*1+(I*1+(1*5+((-I)*3+((-1)*1+(I*1+(0)))))))) = 8-4*I
    ring
  · change 1*5+((-w)*3+(I*1+((-I*w)*1+((-1)*5+(w*3+((-I)*1+((I*w)*1+(0)))))))) = 0
    ring
  · change 1*5+((-1)*3+(1*1+((-1)*1+(1*5+((-1)*3+(1*1+((-1)*1+(0)))))))) = 4
    ring
  · change 1*5+((I*w)*3+((-I)*1+(w*1+((-1)*5+((-I*w)*3+(I*1+((-w)*1+(0)))))))) = 0
    ring
  · change 1*5+(I*3+((-1)*1+((-I)*1+(1*5+(I*3+((-1)*1+((-I)*1+(0)))))))) = 8+4*I
    ring
  · change 1*5+(w*3+(I*1+((I*w)*1+((-1)*5+((-w)*3+((-I)*1+((-I*w)*1+(0)))))))) = 0
    ring

end MathlibExt.NumberTheory
