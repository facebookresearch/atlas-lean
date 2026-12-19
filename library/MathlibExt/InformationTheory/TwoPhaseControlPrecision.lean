/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **When should a two-phase control estimate buy unpaired cheap readings?**
A paired unit supplies an expensive response and its cheap predictor. All cheap readings,
including the paired ones, enter the pooled predictor mean. Write $q\ge1$ for the ratio
of all to paired readings, and let the two costs be $a^2$ per expensive response and $b^2$
per cheap reading. In standard-deviation units the response has residual part $s$ and predictable
part $c$, and the predictor has scale $v$; here $a$, $b$, $s$, $c$ and $v$ are all positive. In the
continuous allocation problem,
additional cheap readings improve the best cost-scaled variance exactly when $ac>bs$.
Then $q=ac/(bs)$ and the unique control coefficient is $c/v$. Otherwise $q=1$ is uniquely
optimal and the coefficient is immaterial, since the two predictor means coincide.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear estimation with quadratic risk).
Proved here: the optimal nested two-phase design and the threshold for unpaired readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_phase_control_precision (a b s c v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (hc : 0 < c) (hv : 0 < v) :
    let R := fun q w : ℝ => (a^2+b^2*q)*
      (s^2+(c-w*v*(1-1/q))^2+(q-1)*(w*v/q)^2)
    let k := a*c/(b*s); let rate := max 1 k
    let best := if a*c≤b*s then (a^2+b^2)*(s^2+c^2) else (a*s+b*c)^2
    R rate (c/v)=best ∧
      (∀ q w : ℝ,1≤q → best≤R q w ∧ (R q w=best ↔ q=rate ∧ (q=1 ∨ w=c/v))) ∧
      (best<R 1 0 ↔ b*s<a*c) := by
  intro R k rate best
  have kp : 0<k := div_pos (mul_pos ha hc) (mul_pos hb hs)
  let F := fun q : ℝ => (a^2+b^2*q)*(s^2+c^2/q)
  have decomp q w (qp : 0<q) : R q w=F q+(a^2+b^2*q)*((q-1)/q)*(w*v-c)^2 := by
    dsimp only [R,F]; field_simp; ring
  have cost q (qp : 0<q) : 0<a^2+b^2*q := by positivity
  have cfit q (hq : 1≤q) (w : ℝ) : F q≤R q w ∧ (R q w=F q ↔ q=1 ∨ w=c/v) := by
    have qp : 0<q := lt_of_lt_of_le zero_lt_one hq; rw [decomp _ _ qp]
    have non := div_nonneg (sub_nonneg.mpr hq) qp.le
    constructor
    · linarith only [mul_nonneg (mul_nonneg (cost q qp).le non) (sq_nonneg (w*v-c))]
    · rw [add_eq_left,mul_eq_zero,mul_eq_zero,div_eq_zero_iff,sq_eq_zero_iff,sub_eq_zero,
        sub_eq_zero,eq_div_iff hv.ne']; simp [(cost q qp).ne',qp.ne']
  have gap q (qp : 0<q) : F q-(a*s+b*c)^2=(b*s*q-a*c)^2/q := by dsimp only [F]; field_simp; ring
  have kfit q : b*s*q-a*c=0 ↔ q=k := by
    dsimp only [k]; rw [eq_div_iff (mul_pos hb hs).ne']
    constructor <;> intro h <;> linarith only [h]
  have opt q (hq : 1≤q) : best≤F q ∧ (F q=best ↔ q=rate) := by
    have qp := lt_of_lt_of_le zero_lt_one hq; dsimp only [rate,best]
    by_cases h : a*c≤b*s
    · have k1 : k≤1 := by dsimp only [k]; rwa [div_le_one (mul_pos hb hs)]
      rw [ite_eq_left h,max_eq_left k1]
      have id : F q-(a^2+b^2)*(s^2+c^2)=(q-1)*(b^2*s^2*q-a^2*c^2)/q := by
        dsimp only [F]; field_simp; ring
      have sq : (a*c)^2≤(b*s)^2 := pow_le_pow_left₀ (mul_pos ha hc).le h 2
      have mul := mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (b*s))
      have d : 0≤b^2*s^2*q-a^2*c^2 := by nlinarith only [sq,mul]
      refine ⟨by linarith only [id,div_nonneg (mul_nonneg (sub_nonneg.mpr hq) d) qp.le],⟨?_,?_⟩⟩
      · intro e; by_contra ne; have l : 0<q-1 := sub_pos.mpr (lt_of_le_of_ne hq (Ne.symm ne))
        have p : 0<b^2*s^2*q-a^2*c^2 := by
          nlinarith only [sq,mul_pos l (sq_pos_of_pos (mul_pos hb hs))]
        linarith only [id,e,div_pos (mul_pos l p) qp]
      · rintro rfl; simp [F]
    · have k1 : 1<k := by dsimp only [k]; exact (one_lt_div (mul_pos hb hs)).mpr (lt_of_not_ge h)
      rw [ite_eq_right h,max_eq_right k1.le]; have z := gap q qp
      exact ⟨by linarith only [z,div_nonneg (sq_nonneg (b*s*q-a*c)) qp.le],⟨fun e =>
        (kfit q).mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith only [z,e] :
          (b*s*q-a*c)^2/q=0)).resolve_right qp.ne')),fun e => by
            rw [(kfit q).mpr e] at z; simpa [sub_eq_zero] using z⟩⟩
  have bestq (q w : ℝ) (hq : 1≤q) : best≤R q w ∧ (R q w=best ↔ q=rate ∧ (q=1 ∨ w=c/v)) := by
    obtain ⟨l,kq⟩ := opt q hq; obtain ⟨l',kw⟩ := cfit q hq w; refine ⟨l.trans l',⟨?_,?_⟩⟩
    · intro h; exact ⟨kq.mp (le_antisymm (l'.trans_eq h) l),kw.mp (le_antisymm (h ▸ l) l')⟩
    · rintro ⟨h,j⟩; exact (kw.mpr j).trans (kq.mpr h)
  refine ⟨((bestq rate (c/v) (le_max_left _ _)).2.mpr ⟨rfl,Or.inr rfl⟩),bestq,?_⟩
  have z := bestq 1 0 le_rfl; rw [lt_iff_le_and_ne]; dsimp only [rate,k] at z
  constructor
  · rintro ⟨_,ne⟩; by_contra! h; have k1 := (div_le_one (mul_pos hb hs)).mpr h
    exact ne ((z.2.mpr ⟨(max_eq_left k1).symm,Or.inl rfl⟩).symm)
  · intro h; refine ⟨z.1,?_⟩; intro eq; have t := (z.2.mp eq.symm).1
    have k1 := (one_lt_div (mul_pos hb hs)).mpr h; rw [max_eq_right k1.le] at t; exact k1.ne t

end InformationTheory
