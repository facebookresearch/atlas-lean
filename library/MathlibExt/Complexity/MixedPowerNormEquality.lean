/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset

/-- **Swapping two finite weighted power sums is exact precisely for proportional columns.**
Let $I$ and $J$ be finite nonempty index sets with positive weights $w_i$ and $v_j$ (not
necessarily summing to one), let $F_{ij}>0$, and let $0<p<q$. Form the unnormalised weighted
power sums with roots $L=\bigl(\sum_i w_i\,h_i^{q/p}\bigr)^{1/q}$, where
$h_i=\sum_j v_j F_{ij}^p$, and $R=\bigl(\sum_j v_j c_j^p\bigr)^{1/p}$, where
$c_j=\bigl(\sum_i w_i F_{ij}^q\bigr)^{1/q}$. Then $L\le R$, and $L=R$ exactly when
$F_{ij}/c_j=F_{ik}/c_k$ for all $i,j,k$, that is, when all columns are positive scalar
multiples of one another.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.1, p. 312, which asks for the mixed-norm inequality for
independent inputs and 0<p≤q≤∞. For finite positive tables with arbitrary positive finite
weights (normalization is not needed) and finite 0<p<q, the comparison and its equality
classification by proportional columns are proved here; no endpoint at infinity or zero-entry
equality classification is claimed. -/
theorem mixed_power_norm_equality {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (w : I → ℝ) (v : J → ℝ) (f : I → J → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j)
    (hf : ∀ i j, 0 < f i j) (p q : ℝ) (pp : 0 < p) (pq : p < q) :
    let h := fun i => ∑ j,v j*(f i j)^p
    let c := fun j => (∑ i,w i*(f i j)^q)^(1/q)
    let L := (∑ i,w i*(h i)^(q/p))^(1/q)
    let R := (∑ j,v j*(c j)^p)^(1/p)
    L≤R ∧ (L=R ↔ ∀ i j k, f i j/c j=f i k/c k) := by
  classical
  intro h c L R
  have qp := pp.trans pq
  let r := q/p; have rp : 1<r := (one_lt_div pp).mpr pq
  have cm j : 0<∑ i,w i*(f i j)^q :=
    sum_pos (fun i _ => mul_pos (hw _) (rpow_pos_of_pos (hf ..) _)) univ_nonempty
  have cp j : 0<c j := rpow_pos_of_pos (cm j) _
  have norm j : c j^q=∑ i,w i*(f i j)^q := by
    dsimp [c]; rw [← rpow_mul (cm j).le]; simp [qp.ne']
  let W := ∑ j,v j*(c j)^p
  have wp : 0<W := sum_pos (fun j _ => mul_pos (hv _) (rpow_pos_of_pos (cp _) _)) univ_nonempty
  let t j := v j*(c j)^p/W; let g i j := (f i j/c j)^p
  have tp j : 0<t j := div_pos (mul_pos (hv _) (rpow_pos_of_pos (cp _) _)) wp
  have prob : ∑ j,t j=1 := by dsimp [t]; rw [← sum_div,div_self wp.ne']
  have col j : (∑ i,w i*(g i j)^r)=1 := by
    dsimp only [g]
    simp_rw [← rpow_mul (div_pos (hf _ _) (cp _)).le,show p*r=q by dsimp [r]; field_simp,
      div_rpow (hf _ _).le (cp _).le,← mul_div_assoc,← sum_div,norm,div_self (cm _).ne']
  have row i : (∑ j,t j*g i j)=h i/W := by
    dsimp only [h]; rw [sum_div]; apply sum_congr rfl; intro j _; dsimp only [g,t]
    rw [div_rpow (hf ..).le (cp _).le]; field_simp [(rpow_pos_of_pos (cp j) p).ne']
  let D i := ∑ j,t j*(g i j)^r-(h i/W)^r
  have jensen i : (h i/W)^r ≤ ∑ j,t j*(g i j)^r := by
    rw [← row]; simpa [smul_eq_mul] using (strictConvexOn_rpow rp).convexOn.map_sum_le
      (fun j (_ : j∈univ) => (tp j).le) prob
      (fun j _ => (rpow_pos_of_pos (div_pos (hf i j) (cp j)) p).le)
  have tight i : D i=0 ↔ ∀ j k,f i j/c j=f i k/c k := by
    dsimp only [D]; rw [sub_eq_zero,eq_comm,← row]
    have e := (strictConvexOn_rpow rp).map_sum_eq_iff_of_pos
      (fun j (_ : j∈univ) => tp j) prob
      (fun j _ => (rpow_pos_of_pos (div_pos (hf i j) (cp j)) p).le)
    simp only [smul_eq_mul,mem_univ,true_implies] at e; rw [e]
    simp only [rpow_left_inj (div_pos (hf ..) (cp _)).le (div_pos (hf ..) (cp _)).le pp.ne']
  have hp i : 0<h i := sum_pos (fun j _ => mul_pos (hv _) (rpow_pos_of_pos (hf ..) _)) univ_nonempty
  let Z := ∑ i,w i*(h i)^r
  have expEq : (∑ i,w i*D i)=1-Z/W^r := by
    dsimp only [D,Z]
    simp_rw [mul_sub,sum_sub_distrib,div_rpow (hp _).le wp.le,← mul_div_assoc,← sum_div]
    congr 1; simp_rw [mul_sum]; rw [sum_comm]; have fac j :
        (∑ i,w i*(t j*g i j^r))=t j*(∑ i,w i*(g i j)^r) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    simp_rw [fac,col,mul_one,prob]
  have wz : 0<Z := sum_pos (fun i _ => mul_pos (hw _) (rpow_pos_of_pos (hp _) _)) univ_nonempty
  have wr := rpow_pos_of_pos wp r
  have compare : Z≤W^r := by
    have z := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hw i).le (sub_nonneg.mpr (jensen i)))
    rw [expEq] at z; apply (div_le_one wr).mp; linarith
  have rhs : R=(W^r)^(1/q) := by
    dsimp only [R]; rw [← rpow_mul wp.le]; congr 1; dsimp [r]; field_simp
  change Z^(1/q)≤R ∧ (Z^(1/q)=R ↔ _); rw [rhs,rpow_left_inj wz.le wr.le (one_div_pos.mpr qp).ne']
  refine ⟨rpow_le_rpow wz.le compare (one_div_pos.mpr qp).le,?_⟩
  rw [← div_eq_one_iff_eq wr.ne',← sub_eq_zero,← neg_eq_zero];
  have z : -(Z/W^r-1)=∑ i,w i*D i := by rw [expEq]; ring
  rw [z,sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i).le (sub_nonneg.mpr (jensen i)))]
  constructor
  · intro h i; exact (tight i).mp ((mul_eq_zero.mp (h i (mem_univ i))).resolve_left (hw i).ne')
  · intro h i _; change w i*D i=0; rw [(tight i).mpr (h i),mul_zero]

end MathlibExt.Complexity
