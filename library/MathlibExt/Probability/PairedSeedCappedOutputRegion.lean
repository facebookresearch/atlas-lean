/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Joint outputs at two fixed seeds under an atom cap

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, atom caps, pp. 171–173; §6.1, seeded maps, pp. 176–179. Vadhan defines capped sources and
seeded extraction. The simultaneous two-seed image and the existence of lifts are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedSeedCappedOutputRegion
open Finset

/-- **Mass reaching one joint seed-output cell.** Label the four outputs of two
fixed binary maps on a common input by zero for neither, one for only the first, two for
only the second and three for both. Sum the input weights within the named fiber.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, atom caps, pp. 171–173; §6.1, seeded maps, pp. 176–179. Vadhan considers the output of a
map at a public seed. The paired cell mass uses two designated seeds on the same input. -/
noncomputable def cell {I : Type*} [Fintype I] (f : I → Fin 4) (w : I → ℝ) (k : Fin 4) :=
  ∑ i ∈ univ.filter (fun i ↦ f i=k),w i

/-- **Sharp interval of joint success for two fixed seeds on a capped source.**
On a finite input space prescribe nonnegative atom caps and marginal success rates $p,q$.
Use the four fiber capacities $c_0,c_1,c_2,c_3$ in neither, first only, second only and
both order. Joint mass $t$ ranges between the maximum of $0,p+q-1,p-c_1,q-c_2$ and the
minimum of $p,q,c_3,c_0+p+q-1$. Each point lifts to a nonnegative normalized input law
within the caps, including when a fiber has no capacity. The disagreement mass is then fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, atom caps, pp. 171–173; §6.1, seeded maps, pp. 176–179. Vadhan models weak sources by
bounds on atom masses. The two-seed joint range with prescribed single-seed reports is proved
here. -/
theorem region {I : Type*} [Fintype I] (f : I → Fin 4) (cap : I → ℝ) (nn : ∀ i, 0 ≤ cap i)
    (p q t : ℝ) :
    let c := cell f cap
    let lo := max (max 0 (p+q-1)) (max (p-c 1) (q-c 2))
    let hi := min (min p q) (min (c 3) (c 0+p+q-1))
    (lo ≤ t ∧ t ≤ hi ↔ ∃ w : I → ℝ,(∀ i,0 ≤ w i ∧ w i ≤ cap i) ∧ (∑ i,w i)=1 ∧
      cell f w 1+cell f w 3=p ∧ cell f w 2+cell f w 3=q ∧ cell f w 3=t) ∧
      ∀ w : I → ℝ,cell f w 1+cell f w 3=p → cell f w 2+cell f w 3=q → cell f w 3=t →
        cell f w 1+cell f w 2=p+q-2*t := by
  classical
  intro c lo hi
  have total w : (∑ k,cell f w k)=∑ i,w i := sum_fiberwise univ f w
  have lift (v : Fin 4 → ℝ) (ok : ∀ k,0 ≤ v k ∧ v k ≤ c k) :
      ∃ w : I → ℝ,(∀ i,0 ≤ w i ∧ w i ≤ cap i) ∧ cell f w=v := by
    let w := fun i ↦ cap i*(v (f i)/c (f i))
    have cn k : 0 ≤ c k := sum_nonneg (fun i _ ↦ nn i)
    have rate k : 0 ≤ v k/c k ∧ v k/c k ≤ 1 := by
      by_cases z : c k=0; · simp [z]
      exact ⟨div_nonneg (ok k).1 (cn k),
        (div_le_one (lt_of_le_of_ne (cn k) (Ne.symm z))).mpr (ok k).2⟩
    refine ⟨w,fun i ↦ ⟨mul_nonneg (nn i) (rate _).1,
      by simpa [w] using mul_le_mul_of_nonneg_left (rate (f i)).2 (nn i)⟩,?_⟩
    funext k; dsimp only [cell,w]; have term i (h : i∈univ.filter (fun i ↦ f i=k)) :
        cap i*(v (f i)/c (f i))=cap i*(v k/c k) := by rw [(mem_filter.mp h).2]
    rw [sum_congr rfl term,← sum_mul]; change c k*(v k/c k)=v k
    by_cases z : c k=0
    · have vv := (ok k).1.antisymm' ((ok k).2.trans z.le); simp [z,vv]
    · field_simp [z]
  constructor
  · constructor
    · rintro ⟨low,high⟩; dsimp [lo] at low; dsimp [hi] at high
      simp only [max_le_iff] at low; simp only [le_min_iff] at high
      let v : Fin 4 → ℝ := ![1-p-q+t,p-t,q-t,t]
      have ok k : 0 ≤ v k ∧ v k ≤ c k := by fin_cases k <;> dsimp [v] <;> constructor <;> linarith
      obtain ⟨w,bound,eq⟩ := lift v ok
      refine ⟨w,bound,?_,?_,?_,?_⟩
      · rw [← total w,eq,Fin.sum_univ_four]; dsimp [v]; ring
      · rw [eq]; dsimp [v]; ring
      · rw [eq]; dsimp [v]; ring
      · rw [eq]; rfl
    · rintro ⟨w,ok,norm,a,b,h⟩
      have bound k : 0 ≤ cell f w k ∧ cell f w k ≤ c k :=
        ⟨sum_nonneg (fun i _ ↦ (ok i).1),sum_le_sum (fun i _ ↦ (ok i).2)⟩
      have eq := total w; rw [norm,Fin.sum_univ_four] at eq
      dsimp only [lo,hi]; simp only [max_le_iff,le_min_iff]; grind [bound 0,bound 1,bound 2,bound 3]
  · intro w a b h; linarith only [a,b,h]

end MathlibExt.Probability.PairedSeedCappedOutputRegion
