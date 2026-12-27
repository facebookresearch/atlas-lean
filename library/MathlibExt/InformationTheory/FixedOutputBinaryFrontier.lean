/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real

private lemma cell_gap (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ u*(log u-log v)-u+v ∧ (u*(log u-log v)-u+v=0 ↔ u=v) := by
  rcases hu.eq_or_lt with h|pos
  · subst u; simp [hv.ne',hv.ne,hv.le]
  · have e : u*(log u-log v)-u+v = u*(v/u-1-log (v/u)) := by
      rw [log_div hv.ne' pos.ne']; field_simp; ring
    rw [e]
    refine ⟨mul_nonneg pos.le (sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos hv pos))),⟨?_,?_⟩⟩
    · intro z; by_contra ne
      have d : v/u≠1 := fun h => ne ((div_eq_one_iff_eq pos.ne').mp h).symm
      exact (mul_pos pos (sub_pos.mpr (log_lt_sub_one_of_pos (div_pos hv pos) d))).ne' z
    · rintro rfl; simp [pos.ne']

/-- **Least information with binary input and output margins and a mismatch budget.**
With success probabilities $p,q$ fixed in $(0,1)$, the whole joint law is determined by
its double-success mass $u$. With mean Hamming loss at most $d>|p-q|$, mutual information
is uniquely minimized at $t=\max(pq,(p+q-d)/2)$. The excess for any feasible law is its
KL divergence to this fitted table plus $(u-t)$ times the fitted table's log odds ratio.
The formula covers competitors with empty cells, and independence when the budget permits it.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.11, p. 547 (a bound on average reconstruction weight). The
excess-information identity is the decomposition in the proof of Theorem 15.10, p. 303, of the
same book, specialized to a 2×2 table. Proved here: the fixed-output-margin optimizer.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_output_binary_frontier (p q d : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Ioo 0 1) (hd : |p - q| < d) :
    let t := max (p*q) ((p+q-d)/2)
    let K := fun x y : ℝ => x*(log x-log y)-x+y
    let D := fun x y => K x y+K (p-x) (p-y)+K (q-x) (q-y)+K (1-p-q+x) (1-p-q+y)
    let I := fun x => D x (p*q)
    let ok := fun x => 0≤x ∧ x≤p ∧ x≤q ∧ 0≤1-p-q+x ∧ p+q-2*x≤d
    let slope := log t+log (1-p-q+t)-log (p-t)-log (q-t)
    ok t ∧ IsLeast {r | ∃ x,ok x ∧ I x=r} (I t) ∧ ∀ x,ok x →
      I x-I t=D x t+(x-t)*slope ∧ (I x=I t ↔ x=t) := by
  intro t K D I ok slope
  have lower : p*q ≤ t := le_max_left _ _
  have cap := le_max_right (p*q) ((p+q-d)/2)
  have lt := abs_lt.mp hd
  have pt : t < p := max_lt (by nlinarith only [mul_pos hp.1 (sub_pos.mpr hq.2)]) (by linarith)
  have qt : t < q := max_lt (by nlinarith only [mul_pos hq.1 (sub_pos.mpr hp.2)]) (by linarith)
  have tp := (mul_pos hp.1 hq.1).trans_le lower
  have rest : 0<1-p-q+t := by nlinarith only [mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2),lower]
  have good : ok t := ⟨tp.le,pt.le,qt.le,rest.le,by change (p+q-d)/2 ≤ t at cap; linarith⟩
  have logs (v : ℝ) (v0 : 0<v) (v1 : v<p) (v2 : v<q) (v3 : 0<1-p-q+v) :
      log v+log (1-p-q+v)-log (p-v)-log (q-v) = log ((v*(1-p-q+v))/((p-v)*(q-v))) := by
    rw [log_div (mul_pos v0 v3).ne' (mul_pos (sub_pos.mpr v1) (sub_pos.mpr v2)).ne',
      log_mul v0.ne' v3.ne',log_mul (sub_pos.mpr v1).ne' (sub_pos.mpr v2).ne']; ring
  have ind : log (p*q)+log (1-p-q+p*q)-log (p-p*q)-log (q-p*q)=0 := by
    rw [logs _ (mul_pos hp.1 hq.1) (lt_of_le_of_lt lower pt) (lt_of_le_of_lt lower qt)
      (by nlinarith only [mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)])]
    rw [div_eq_one_iff_eq (mul_pos (by nlinarith only [mul_pos hp.1 (sub_pos.mpr hq.2)])
      (by nlinarith only [mul_pos hq.1 (sub_pos.mpr hp.2)])).ne' |>.mpr (by ring),log_one]
  have sn : 0 ≤ slope := by
    dsimp only [slope]; rw [logs _ tp pt qt rest]; apply log_nonneg
    apply (one_le_div (mul_pos (sub_pos.mpr pt) (sub_pos.mpr qt))).mpr; nlinarith only [lower]
  have cert x (h : ok x) : I x-I t=D x t+(x-t)*slope ∧ I t ≤ I x ∧ (I x=I t ↔ x=t) := by
    have eq : I x-I t=D x t+(x-t)*slope := by
      dsimp only [I,D,K,slope]; linear_combination -(x-t)*ind
    have pen : 0 ≤ (x-t)*slope := by
      by_cases le : (p+q-d)/2 ≤ p*q
      · have e : t=p*q := max_eq_left le; have z : slope=0 := by dsimp only [slope]; rwa [e]
        rw [z,mul_zero]
      · have e : t=(p+q-d)/2 := max_eq_right (le_of_not_ge le); rw [e]
        exact mul_nonneg (by linarith only [h.2.2.2.2]) sn
    have a := cell_gap _ _ h.1 tp
    have b := cell_gap _ _ (sub_nonneg.mpr h.2.1) (sub_pos.mpr pt)
    have c := cell_gap _ _ (sub_nonneg.mpr h.2.2.1) (sub_pos.mpr qt)
    have f := cell_gap _ _ h.2.2.2.1 rest
    refine ⟨eq,?_,⟨?_,fun e => e ▸ rfl⟩⟩
    · dsimp only [D,K] at eq; linarith only [eq,pen,a.1,b.1,c.1,f.1]
    · intro e; apply a.2.mp; dsimp only [D,K] at eq; linarith only [eq,pen,e,a.1,b.1,c.1,f.1]
  refine ⟨good,⟨⟨t,good,rfl⟩,?_⟩,fun x h => ⟨(cert x h).1,(cert x h).2.2⟩⟩
  rintro _ ⟨x,h,rfl⟩; exact (cert x h).2.1

end InformationTheory
