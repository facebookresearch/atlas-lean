/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Two-radius trapezoid defects of evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial evaluations over finite fields. The
real coefficient-level window-defect inverse is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DoubleRadiusTrapezoidWordFibers
open Finset

/-- **Truncated derivative coordinates of endpoint average minus window average.** The word has
Taylor data $p_i=P^{(i)}(0)$, zero above its degree. In derivative coordinate $i$,
the even shift of order $k$ has endpoint weight $1/k!$ and uniform-window weight
$1/((k+1)k!)$. The first two nonzero differences are $1/3,1/30$. The register
returns the truncated defect times $g$: after these two terms the sum keeps $N$ more. It is the full
defect when the omitted derivatives vanish, for example when $N$ is at least the word degree; $N$
may safely exceed that degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines polynomial evaluation words. This real
two-instrument window defect is defined here in derivative coordinates. -/
noncomputable def defect (N : ℕ) (p : ℕ → ℝ) (h g : ℝ) (i : ℕ) :=
  h^2*(g*p (i+2))/3+h^4*(g*p (i+4))/30+
    ∑ j∈range N,let k := 6+2*j
      h^k*(1-1/((k:ℝ)+1))/(k.factorial:ℝ)*(g*p (i+k))

/-- **Two radii separate a hidden width from gain-scaled polynomial coefficients.**
Both words vanish above $d+4$, where the reference coefficient is nonzero. At the
single and doubled unknown widths compare all defect derivatives through $d+2$.
Widths and gains are positive. The readings match exactly when the widths agree
and all coefficients from order two up agree after scaling by their own gain.
Affine additions are completely invisible. Cubic words instead have a live cubic
coefficient yet can preserve every reading at two unequal widths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan's code uses polynomial symbols over finite fields. The
unknown-width identification threshold and the cubic counterexample for real defect registers are
derived here. -/
theorem identify (d : ℕ) (p q : ℕ → ℝ) (h H g G : ℝ) (width : 0 < h ∧ 0 < H) (gain : g ≠ 0)
    (live : p (d + 4) ≠ 0) (top : ∀ i, d + 4 < i → p i = 0 ∧ q i = 0) :
    ((∀ i≤d+2,defect (d+4) p h g i=defect (d+4) q H G i ∧
        defect (d+4) p (2*h) g i=defect (d+4) q (2*H) G i) ↔
      h=H ∧ ∀ k,2≤k → g*p k=G*q k) ∧
      (let a := fun k : ℕ ↦ if k=3 then (4:ℝ) else 0
       let b := fun k : ℕ ↦ if k=3 then (1:ℝ) else 0
       ∀ i,defect 3 a 1 1 i=defect 3 b 2 1 i ∧ defect 3 a 2 1 i=defect 3 b 4 1 i) := by
  classical
  have trunc (z : ℕ → ℝ) (zero : ∀ k,d+4<k → z k=0) (s t : ℝ) i (hi : d ≤ i) :
      defect (d+4) z s t i=s^2*(t*z (i+2))/3+s^4*(t*z (i+4))/30 := by
    dsimp only [defect]; rw [sum_eq_zero,add_zero]; intro j _; rw [zero _ (by omega)]; ring
  constructor
  · constructor
    · intro obs; have cutP := trunc p (fun i hi ↦ (top _ hi).1)
      have cutQ := trunc q (fun i hi ↦ (top _ hi).2)
      have a := (obs (d+2) le_rfl).1; rw [cutP _ _ _ (by omega),cutQ _ _ _ (by omega)] at a
      have far := top (d+2+4) (by omega); rw [far.1,far.2] at a
      have b := (obs d (by omega)).1; have c := (obs d (by omega)).2
      rw [cutP _ _ _ le_rfl,cutQ _ _ _ le_rfl] at b c
      have aa : h^2*(g*p (d+4))=H^2*(G*q (d+4)) := by linear_combination 3*a
      have bb : h^4*(g*p (d+4))=H^4*(G*q (d+4)) := by linear_combination (c-4*b)*5/2
      have diff : (h^2-H^2)*(h^2*(g*p (d+4)))=0 := by linear_combination bb-H^2*aa
      have sqr := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right
        (mul_ne_zero (pow_ne_zero 2 width.1.ne') (mul_ne_zero gain live)))
      obtain rfl := (pow_left_inj₀ width.1.le width.2.le (by decide : 2≠0)).mp sqr
      have clean i (bound : d+4 < i) : g*p i=G*q i := by rw [(top i bound).1,(top i bound).2]; ring
      have back (n : ℕ) : ∀ i : ℕ, 2 ≤ i → d+4-i=n → g*p i=G*q i := by
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro i pi eq; by_cases far : d+4 < i
          · exact clean _ far
          · have next k (hk : i < k) : g*p k=G*q k := by
              by_cases stop : d+4<k
              · exact clean _ stop
              · exact ih (d+4-k) (by omega) k (by omega) rfl
            let a := i-2; have hit := (obs a (by dsimp [a]; omega)).1
            dsimp only [defect] at hit; have t : a+2=i := by dsimp [a]; omega
            rw [t,next (a+4) (by omega)] at hit
            have tail := sum_congr (s₁:=range (d+4)) rfl (fun j _ ↦ congrArg
              (fun Z : ℝ ↦ h^(6+2*j)*(1-1/(((6+2*j:ℕ):ℝ)+1))/((6+2*j).factorial:ℝ)*Z)
              (next (a+(6+2*j)) (by omega)))
            rw [tail] at hit
            apply mul_left_cancel₀ (pow_ne_zero 2 width.1.ne'); linear_combination 3*hit
      exact ⟨rfl,fun k hk ↦ back _ k hk rfl⟩
    · rintro ⟨rfl,z⟩ i _
      have high j : g*p (i+(6+2*j))=G*q (i+(6+2*j)) := z _ (by omega)
      constructor <;> dsimp only [defect] <;> simp only [z (i+2) (by omega),z (i+4) (by omega),high]
  · intro a b i; dsimp only [defect,a,b]; have high (j : ℕ) : i+(6+2*j)≠3 := by omega
    simp only [high,ite_false,mul_zero,sum_const_zero,add_zero,ite_eq_right (show i+4≠3 by omega)]
    split_ifs <;> norm_num

end MathlibExt.InformationTheory.DoubleRadiusTrapezoidWordFibers
