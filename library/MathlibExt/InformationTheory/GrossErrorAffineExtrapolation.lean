/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Extrapolating affine words through gross errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes evaluation words. The combination of gross
errors and bounded noise and its extrapolation diameter are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.GrossErrorAffineExtrapolation
open Finset

/-- **Transcript compatibility of a scalar affine message.** Among the first $N$
integer sites at most $k$ named exceptions are allowed; at every other site the
reported value differs by at most the absolute tolerance $e$. Each candidate is
allowed its own exceptional set, so the common transcript need not disclose it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes polynomial evaluation words. This combination
of bounded and gross errors on affine messages is defined here. -/
def fits (N k : ℕ) (e a b : ℝ) (y : ℕ → ℝ) := ∃ S : Finset ℕ,S.card≤k ∧
  ∀ i<N,i∉S → |a*i+b-y i|≤e

/-- **The exact largest ambiguity outside an equally spaced affine probe panel.**
Use $m+1+2k$ readings with $m$ positive. At a target $z$ at or to the right of the
last probe, two fits to the same transcript can differ by at most the displayed
quantity. The diameter is attained for any nonnegative error tolerance and any
gross-error budget, even though neither exceptional set is supplied to the reader.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial values. The sharp outside-panel
ambiguity with two individually budgeted fits is derived here. -/
theorem diameter (m k : ℕ) (hm : 0 < m) (e z : ℝ) (he : 0 ≤ e) (far : (m : ℝ) + 2 * k ≤ z) :
    let N := m+1+2*k; let slope := 2*e/(m:ℝ)
    IsGreatest {d | ∃ a b A B : ℝ, ∃ y : ℕ → ℝ,fits N k e a b y ∧ fits N k e A B y ∧
      d=|(a*z+b)-(A*z+B)|} (2*(slope*z-e)) := by
  classical
  intro N slope; have pm : 0<(m:ℝ) := by exact_mod_cast hm
  have scaled : slope*m=2*e := (div_mul_cancel₀ _ pm.ne')
  have ps : 0≤slope := div_nonneg (by linarith) pm.le
  have zm : (m:ℝ)≤z := by
    have nonneg : 0≤(k:ℝ) := by positivity
    linarith only [far,nonneg]
  let f := fun i : ℕ ↦ slope*i-e
  let y := fun i ↦ if i<m+1 then 0 else if i<m+1+k then f i else -f i
  constructor
  · have early i (h : i<m+1) : |f i|≤e := by
      have le : (i:ℝ)≤m := by exact_mod_cast (show i≤m by omega)
      dsimp [f]; apply abs_le.mpr; constructor
      · nlinarith only [mul_nonneg ps (Nat.cast_nonneg (α := ℝ) i)]
      · nlinarith only [scaled,mul_le_mul_of_nonneg_left le ps]
    have one : fits N k e slope (-e) y := by
      refine ⟨Ico (m+1+k) N,by simp [N]; omega,?_⟩; intro i hi outside
      by_cases cut : i<m+1
      · simpa only [y,cut,↓reduceIte,sub_zero,f,sub_eq_add_neg,neg_zero,add_zero] using early i cut
      · have inside : i<m+1+k := by simp only [mem_Ico] at outside; omega
        simp only [y,cut,inside,↓reduceIte,f,sub_eq_add_neg]; ring_nf; simpa using he
    have two : fits N k e (-slope) e y := by
      refine ⟨Ico (m+1) (m+1+k),by simp,?_⟩; intro i hi outside
      by_cases cut : i<m+1
      · have h := abs_le.mp (early i cut); dsimp only [f] at h
        simp only [y,cut,↓reduceIte,sub_zero]; apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · have late : ¬i<m+1+k := by simp only [mem_Ico] at outside; omega
        simp only [y,cut,late,↓reduceIte,f]; ring_nf; simpa using he
    refine ⟨slope,-e,-slope,e,y,one,two,?_⟩
    rw [abs_of_nonneg (by nlinarith only [he,scaled,mul_le_mul_of_nonneg_left zm ps])]; ring
  · rintro d ⟨a,b,A,B,Y,⟨S,sc,one⟩,⟨T,tc,two⟩,rfl⟩
    let G := range N \ (S∪T)
    have size : m+1≤G.card := by
      have j := card_union_le S T
      calc m+1 ≤ N-(S∪T).card := by dsimp only [N]; omega
           _ ≤ G.card := by
              dsimp only [G]; rw [card_sdiff,card_range]; apply Nat.sub_le_sub_left
              apply card_le_card; intro i hi; exact (mem_inter.mp hi).1
    have ne : G.Nonempty := card_pos.mp (by omega)
    let l := G.min' ne; let u := G.max' ne
    have ul : u-l≥m := by
      have h : G⊆Icc l u := fun i hi ↦ mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
      have c := card_le_card h; rw [Nat.card_Icc] at c
      have lu := min'_le G u (max'_mem G ne); omega
    have gap : (m:ℝ)≤(u:ℝ)-l := by
      apply (le_sub_iff_add_le).mpr; exact_mod_cast (show m+l≤u by omega)
    have tail : (u:ℝ)≤z := by
      have h := mem_range.mp (mem_sdiff.mp (max'_mem G ne)).1
      have c : (u:ℝ)≤(m:ℝ)+2*k := by exact_mod_cast (show u≤m+2*k by dsimp [N] at h; omega)
      exact c.trans far
    let diff := fun x : ℝ ↦ (a*x+b)-(A*x+B)
    have good i (h : i∈G) : |diff i|≤2*e := by
      obtain ⟨ii,nm⟩ := mem_sdiff.mp h; have iN := mem_range.mp ii
      have p := abs_le.mp (one i iN (fun n ↦ nm (mem_union_left T n)))
      have q := abs_le.mp (two i iN (fun n ↦ nm (mem_union_right S n)))
      dsimp only [diff]; apply abs_le.mpr; constructor <;> linarith
    have gu := abs_le.mp (good u (max'_mem G ne)); have gl := abs_le.mp (good l (min'_mem G ne))
    have bound : |a-A|≤2*slope := by
      apply le_of_mul_le_mul_right (a := (u:ℝ)-l) _ (lt_of_lt_of_le pm gap)
      have id : (a-A)*((u:ℝ)-l)=diff u-diff l := by dsimp [diff]; ring
      have eq : |a-A| * ((u:ℝ)-l)=|diff u-diff l| := by
        rw [← id,abs_mul,abs_of_pos (lt_of_lt_of_le pm gap)]
      rw [eq]; apply abs_le.mpr
      constructor <;> nlinarith only [gu.1,gu.2,gl.1,gl.2,scaled,mul_le_mul_of_nonneg_left gap ps]
    have endpt : diff z=diff u+(a-A)*(z-u) := by dsimp [diff]; ring
    change |diff z|≤_; rw [endpt]; calc
      _ ≤ |diff u|+|(a-A)*(z-u)| := abs_add_le ..
      _ ≤ 2*e+2*slope*(z-u) := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr tail)]; gcongr; exact good u (max'_mem G ne)
      _ ≤ _ := by
        have um : (m:ℝ)≤u := by exact_mod_cast (show m≤u by omega)
        nlinarith only [scaled,mul_le_mul_of_nonneg_left um ps]

end MathlibExt.InformationTheory.GrossErrorAffineExtrapolation
