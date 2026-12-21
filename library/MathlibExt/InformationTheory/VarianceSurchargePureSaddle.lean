/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace InformationTheory

private theorem fused_square {I : Type*} [Fintype I] [Nonempty I] (u w : I → ℝ)
    (pu : ∀ i, 0 < u i) (sw : ∑ i, w i = 1) :
    let h := (∑ i, (u i)⁻¹)⁻¹
    ∑ i, u i*(w i)^2 = h+∑ i, u i*(w i-h/u i)^2 := by
  let T := ∑ i, (u i)⁻¹
  have pt : 0<T := sum_pos (fun i _ => inv_pos.mpr (pu i)) univ_nonempty
  have e (i : I) : u i*(w i-T⁻¹/u i)^2 = u i*(w i)^2-2*T⁻¹*w i+T⁻¹^2*(u i)⁻¹ := by
    field_simp [(pu i).ne']; ring
  change _ = T⁻¹+∑ i,u i*(w i-T⁻¹/u i)^2
  simp_rw [e]; rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sw]
  change _ = T⁻¹+(_ - 2*T⁻¹*1+T⁻¹^2*T); field_simp; ring

/-- **When assigning all surcharges to one set maximizes the least weighted quadratic form.**
Let $v_i>0$ on a finite index set. A fixed surcharge $c>0$ may be spread across the indices: each
receives $a_i\in[0,c]$, with the same total as charging the nonempty set $S$ in full. For any such
allocation let $W(a)=(\sum_i(v_i+a_i)^{-1})^{-1}$. The weights $W(a)/(v_i+a_i)$ sum to one, and
for real weights $w$ summing to one, $\sum_i(v_i+a_i)w_i^2$ equals $W(a)$ plus an exact squared
residual. Charging precisely $S$ maximizes $W$ if and only if $v_i+c\le v_j$ for every $i\in S$
and $j\notin S$. At an inverted pair, moving a positive portion of a single surcharge from the
member of $S$ to the outsider strictly raises $W$.

Read with $v_i+a_i$ the variances of uncorrelated unbiased readings fused by the weights $w$,
$\sum_i(v_i+a_i)w_i^2$ is the variance of the fused reading and $W(a)$ is its least value (for
pairwise independent readings, main's `variance_inverseVariance_le` in
`MathlibExt/Probability/Statistics/MetaAnalysis.lean`, not imported here, states this); the
theorem proves the stated facts about the quadratic form, not this model.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §28.1, pp. 558–560, for estimating a parameter under squared loss.
Proved here: the pure-allocation criterion over a capped variance budget and the swap witness.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem variance_surcharge_pure_saddle {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (v : I → ℝ) (pv : ∀ i, 0 < v i) (c : ℝ) (pc : 0 < c)
    (S : Finset I) (hs : S.Nonempty) :
    let z := fun i => if i ∈ S then c else 0
    let ok := fun a : I → ℝ => (∀ i, 0≤a i ∧ a i≤c) ∧ ∑ i,a i=∑ i,z i
    let W := fun a : I → ℝ => (∑ i,(v i+a i)⁻¹)⁻¹
    (∀ a, ok a → (∑ i, W a/(v i+a i))=1 ∧ ∀ w : I → ℝ, (∑ i,w i)=1 →
      ∑ i,(v i+a i)*(w i)^2 = W a + ∑ i,(v i+a i)*(w i-W a/(v i+a i))^2) ∧
    ((∀ a, ok a → W a≤W z) ↔ ∀ i ∈ S, ∀ j ∉ S, v i+c≤v j) ∧
    ∀ i ∈ S, ∀ j ∉ S, v j<v i+c →
      let e := min c ((v i+c-v j)/2)
      let a := fun k => z k-(if k=i then e else 0)+(if k=j then e else 0)
      ok a ∧ W z<W a := by
  let z := fun i => if i∈S then c else 0
  let ok := fun a : I → ℝ => (∀ i, 0≤a i ∧ a i≤c) ∧ ∑ i,a i=∑ i,z i
  let P := fun a : I → ℝ => ∑ i,(v i+a i)⁻¹
  let W := fun a => (P a)⁻¹
  change (∀ a, ok a → _) ∧ ((∀ a, ok a → W a≤W z) ↔ _) ∧ _
  have zo : ok z := ⟨fun i => by dsimp [z]; split_ifs <;> constructor <;> linarith,rfl⟩
  have positive (a : I → ℝ) (h : ok a) (i : I) : 0<v i+a i := add_pos_of_pos_of_nonneg
    (pv i) (h.1 i).1
  have pp (a : I → ℝ) (h : ok a) : 0<P a :=
    sum_pos (fun i _ => inv_pos.mpr (positive a h i)) univ_nonempty
  have swap (i : I) (hi : i∈S) (j : I) (hj : j∉S) (lt : v j<v i+c) :
      let e := min c ((v i+c-v j)/2)
      let a := fun k => z k-(if k=i then e else 0)+(if k=j then e else 0)
      ok a ∧ W z<W a := by
    let e := min c ((v i+c-v j)/2)
    let a := fun k => z k-(if k=i then e else 0)+(if k=j then e else 0)
    have ij : i≠j := fun eq => hj (eq ▸ hi)
    have ep : 0<e := lt_min pc (by linarith)
    have ec : e≤c := min_le_left _ _; have ed : e≤(v i+c-v j)/2 := min_le_right _ _
    have ai : a i=c-e := by simp [a,z,hi,ij]
    have aj : a j=e := by simp [a,z,hj,ij.symm]
    have ha : ok a := by
      refine ⟨fun k => ?_,?_⟩
      · by_cases ki : k=i
        · subst k; rw [ai]; constructor <;> linarith
        by_cases kj : k=j
        · subst k; rw [aj]; exact ⟨ep.le,ec⟩
        simpa [a,ki,kj] using zo.1 k
      · dsimp [a]; rw [sum_add_distrib,sum_sub_distrib]; simp
    change ok a ∧ W z<W a
    have nz : 0<v i+c-e := by linarith [pv i]
    have pi : 0<v i+c := add_pos (pv i) pc; have pj := pv j; have nj := add_pos pj ep
    have gap : (v i+c-e)⁻¹+(v j+e)⁻¹ < (v i+c)⁻¹+(v j)⁻¹ := by
      rw [← sub_pos]; have eqn : (v i+c)⁻¹+(v j)⁻¹-((v i+c-e)⁻¹+(v j+e)⁻¹) =
          (v i+c+v j)*e*(v i+c-v j-e)/((v i+c)*(v j)*(v i+c-e)*(v j+e)) := by
        field_simp; ring
      rw [eqn]; exact div_pos (mul_pos (mul_pos (by linarith) ep) (by linarith)) (by positivity)
    have term (k : I) : (v k+a k)⁻¹ = (v k+z k)⁻¹+
        (if k=i then (v i+c-e)⁻¹-(v i+c)⁻¹ else 0)+
        (if k=j then (v j+e)⁻¹-(v j)⁻¹ else 0) := by
      by_cases ki : k=i
      · subst k; rw [ai]; simp [z,hi,ij,add_sub_assoc]
      by_cases kj : k=j
      · subst k; rw [aj]; simp [z,hj,ij.symm]
      simp [a,ki,kj]
    have small : P a<P z := by
      dsimp [P]; simp_rw [term]; rw [sum_add_distrib,sum_add_distrib]; simp; linarith
    exact ⟨ha,by simpa [W,one_div] using one_div_lt_one_div_of_lt (pp a ha) small⟩
  refine ⟨?_,⟨?_,?_⟩,swap⟩
  · intro a ha
    have e : ∑ i, W a/(v i+a i)=1 := by
      simp only [div_eq_mul_inv,← mul_sum]; change (P a)⁻¹*P a=1
      exact inv_mul_cancel₀ (pp a ha).ne'
    exact ⟨e,fun w sw => fused_square (fun i => v i+a i) w (positive a ha) sw⟩
  · intro win i hi j hj; by_contra! bad
    obtain ⟨ha,g⟩ := swap i hi j hj bad
    exact (not_le.mpr g) (win _ ha)
  · intro sep a ha
    obtain ⟨i,hi,largest⟩ := exists_max_image S v hs
    let T := v i+c; have pt : 0<T := add_pos (pv i) pc
    have lin (j : I) : (a j-z j)/(v j+z j)^2 ≤ (a j-z j)/T^2 := by
      by_cases h : j∈S
      · have le : v j+c≤T := by linarith [largest j h]
        simp only [z,ite_eq_left h]
        apply (div_le_div_iff₀ (sq_pos_of_pos (add_pos (pv j) pc)) (sq_pos_of_pos pt)).mpr
        apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr (ha.1 j).2)
        exact sq_le_sq' (by linarith [pv j]) le
      · have le := sep i hi j h; simp only [z,ite_eq_right h,add_zero,sub_zero]
        exact div_le_div_of_nonneg_left (ha.1 j).1 (sq_pos_of_pos pt)
          (sq_le_sq' (by linarith [pv j]) le)
    have tangent (j : I) : (v j+z j)⁻¹-(v j+a j)⁻¹ ≤ (a j-z j)/(v j+z j)^2 := by
      have p := positive z zo j; have q := positive a ha j
      have e : (a j-z j)/(v j+z j)^2-((v j+z j)⁻¹-(v j+a j)⁻¹) =
          (a j-z j)^2/((v j+z j)^2*(v j+a j)) := by field_simp; ring
      linarith only [e, show 0≤(a j-z j)^2/((v j+z j)^2*(v j+a j)) by positivity]
    have le := sum_le_sum (s:=univ) fun j _ => (tangent j).trans (lin j)
    rw [sum_sub_distrib,← sum_div,sum_sub_distrib,ha.2,sub_self,zero_div] at le
    change (P a)⁻¹ ≤ (P z)⁻¹
    simpa only [one_div] using one_div_le_one_div_of_le (pp z zo) (sub_nonpos.mp le)

end InformationTheory
