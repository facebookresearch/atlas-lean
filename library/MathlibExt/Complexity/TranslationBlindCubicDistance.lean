/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Six-bit translation data conceal a table at least one eighth away from every quadratic phase.**
Write a six-bit string as a three-bit row and a three-bit column. Compare binary inner
product with its twist by the product of the three column bits. All translate-pair
disagreement counts are identical. Nevertheless every column-quadratic competitor,
even with arbitrary row-dependent coefficients, disagrees with the twist on at least
eight of the 64 inputs. Every choice of one correction column in each row is possible
for an optimal competitor, independently across rows. Column truth tables are
encoded as eight-bit masks in binary column order, least significant column first.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 3.25, p. 78, describes cube translations on the Fourier side. The
distance separation for identical translation-agreement data is proved here. -/
theorem translation_blind_cubic_distance :
    let base := fun x : Fin 8 => (![0,170,204,102,240,90,60,150] : Fin 8 → BitVec 8) x
    let twist := fun x => base x ^^^ (128 : BitVec 8)
    let shift := fun (x h : Fin 8) => (x ^^^ h)
    let cost := fun (A B : Fin 8 → BitVec 8) =>
      ∑ x : Fin 8,((univ : Finset (Fin 8)).filter fun y =>
        (A x).getLsbD y.val ≠ (B x).getLsbD y.val).card
    let move := fun (A : Fin 8 → BitVec 8) (s t : Fin 8) =>
      ∑ x : Fin 8,((univ : Finset (Fin 8)).filter fun y =>
        (A x).getLsbD y.val ≠ (A (shift x s)).getLsbD (shift y t).val).card
    let quad := fun (w : BitVec 7) => (if w.getLsbD 0 then 255 else 0) ^^^
      (if w.getLsbD 1 then 170 else 0) ^^^ (if w.getLsbD 2 then 204 else 0) ^^^
      (if w.getLsbD 3 then 240 else 0) ^^^ (if w.getLsbD 4 then 136 else 0) ^^^
      (if w.getLsbD 5 then 160 else 0) ^^^ (if w.getLsbD 6 then 192 else (0 : BitVec 8))
    (∀ s t,move base s t=move twist s t) ∧ cost twist base=8 ∧
      (∃ b : Fin 8 → BitVec 7,∀ i,quad (b i)=base i) ∧
      (∀ b : Fin 8 → BitVec 7,8≤cost twist (fun i => quad (b i))) ∧
      ∀ f : Fin 8 → Fin 8,∃ b : Fin 8 → BitVec 7,∀ i j,
        ((twist i).getLsbD j.val≠(quad (b i)).getLsbD j.val ↔ j=f i) := by
  intro base twist shift cost move quad
  have same (s t : Fin 8) : move base s t=move twist s t := by
    fin_cases s <;> fin_cases t <;> decide
  refine ⟨same,by decide,⟨fun i => BitVec.ofNat 7 (2*i.val),?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> decide
  · intro b
    have row (x : Fin 8) (w : BitVec 7) :
        ∃ y : Fin 8,(twist x).getLsbD y.val≠(quad w).getLsbD y.val := by
      revert w; fin_cases x <;> decide
    have low i : 1≤((univ : Finset (Fin 8)).filter fun y =>
        (twist i).getLsbD y.val≠(quad (b i)).getLsbD y.val).card := by
      obtain ⟨y,hy⟩ := row i (b i); exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    have sum := sum_le_sum (s := (univ : Finset (Fin 8))) fun i _ => low i
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using sum
  · intro f
    let fix := (![127,50,84,16,104,32,64,0] : Fin 8 → BitVec 7)
    refine ⟨fun i => BitVec.ofNat 7 (2*i.val) ^^^ fix (f i),?_⟩
    have check (i v : Fin 8) : ∀ j : Fin 8,((twist i).getLsbD j.val≠
        (quad (BitVec.ofNat 7 (2*i.val) ^^^ fix v)).getLsbD j.val ↔ j=v) := by
      fin_cases i <;> fin_cases v <;> decide
    exact fun i => check i (f i)

end MathlibExt.Probability
