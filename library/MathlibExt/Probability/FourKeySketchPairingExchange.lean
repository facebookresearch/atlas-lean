/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Worst-error exchange for a paired sign counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed frequency counters, pp. 75–76. Vadhan uses independently generated sign
counters for a frequency moment. The compensated opposite-pair design and its four-key worst-error
threshold are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourKeySketchPairingExchange

/-- **Signed deviation of the compensated squared counter.** Give paired keys opposite
signs, orienting their nonnegative frequency gap by the Boolean label. The random part
of the compensated frequency-moment error is the squared signed gap sum minus the sum of
the gap squares. The latter is the mean square for independent fair orientations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed frequency counters, pp. 75–76. Vadhan accumulates signed frequencies.
The opposite-pair compensated error is defined here. -/
def error (L : List (ℝ × Bool)) :=
  ((L.map (fun p ↦ if p.2 then p.1 else -p.1)).sum)^2-(L.map (fun p ↦ p.1^2)).sum

/-- **Sharp worst-orientation error and a four-key rematching threshold.** For any
finite list of nonnegative pair gaps, aligning all gaps attains the greatest absolute
error. Keep all pairs except two fixed, and write the three consecutive gaps between four
sorted candidate frequencies as $x,y,z$. The crossing pairing costs exactly $2xz$ more
than the nested pairing. The adjacent pairing is at least as good as the nested pairing
precisely when $xz$ does not exceed $y(x+y+z+2T)$, where $T$ is the total untouched gap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed frequency counters, pp. 75–76. Vadhan studies signed frequency
sketches. The sharp absolute error and the background-dependent pairing choice are proved here.
-/
theorem exchange :
    let peak := fun (L : List ℝ) ↦ L.sum^2-(L.map (·^2)).sum
    (∀ L : List (ℝ × Bool),(∀ p∈L,0 ≤ p.1) → |error L| ≤ peak (L.map Prod.fst)) ∧
      (∀ L : List ℝ,(∀ x∈L,0 ≤ x) → |error (L.map (fun x ↦ (x,true)))|=peak L) ∧
      ∀ (L : List ℝ) (x y z : ℝ),
        peak ((x+y)::(y+z)::L)-peak ((x+y+z)::y::L)=2*x*z ∧
        (peak (x::z::L) ≤ peak ((x+y+z)::y::L) ↔ x*z ≤ y*(x+y+z+2*L.sum)) := by
  intro peak
  let signed := fun L : List (ℝ × Bool) ↦ (L.map (fun p ↦ if p.2 then p.1 else -p.1)).sum
  have bound (L : List (ℝ × Bool)) (nn : ∀ p∈L,0 ≤ p.1) :
      |signed L| ≤ (L.map Prod.fst).sum ∧ |error L| ≤ peak (L.map Prod.fst) := by
    induction L with
    | nil => simp [signed,error,peak]
    | cons p L ih =>
      obtain ⟨s,e⟩ := ih (fun q hq ↦ nn q (List.mem_cons_of_mem _ hq))
      have non := nn p (List.mem_cons_self ..)
      let w := if p.2 then p.1 else -p.1
      have aw : |w|=p.1 := by dsimp [w]; split <;> simp [abs_of_nonneg non]
      have ds : signed (p::L)=w+signed L := rfl
      have er : error (p::L)=error L+2*w*signed L := by
        have ww : w^2=p.1^2 := by dsimp [w]; split <;> ring
        let q := (L.map (fun p ↦ p.1^2)).sum
        change (w+signed L)^2-(p.1^2+q)=((signed L)^2-q)+2*w*signed L
        linear_combination ww
      have ab : |2*w*signed L| ≤ 2*p.1*(L.map Prod.fst).sum := by
        rw [abs_mul,abs_mul,aw,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left s (by linarith)
      refine ⟨?_,?_⟩
      · rw [ds]; change _ ≤ p.1+_; exact (abs_add_le w (signed L)).trans (add_le_add aw.le s)
      · rw [er]; apply (abs_add_le ..).trans; apply (add_le_add e ab).trans
        simp only [peak,List.map_cons,List.sum_cons]; ring_nf; exact le_rfl
  refine ⟨fun L h ↦ (bound L h).2,?_,?_⟩
  · intro L nn; let A := L.map (fun x ↦ (x,true)); have eq : error A=peak L := by
      simp [A,error,peak,List.map_map,Function.comp_def]
    have h := (bound A (by intro p hp; obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hp; exact nn _ mem)).2
    simp only [A,List.map_map,Function.comp_def] at h
    rw [eq]
    exact le_antisymm (by simpa [eq,A,List.map_map,Function.comp_def] using h) (le_abs_self _)
  · intro L x y z; simp only [peak,List.map_cons,List.sum_cons]; constructor
    · ring
    · constructor <;> intro h <;> nlinarith only [h]

end MathlibExt.Probability.FourKeySketchPairingExchange
