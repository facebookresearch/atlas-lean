/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Keeping an optimal silent cohort can force the wrong distortion at a larger quota.**
The three possible source values $0,1,L$ have masses $a,a,h$, where $1/4<a<1/3$,
$h=1-2a$ and $L>1$. Report the value exactly or send a common silent symbol. Randomization
within each atom is allowed. Reconstruct silence by its conditional mean and charge squared
error over the full population. At silence quota $h$, only suppressing the whole last atom
has zero loss. At the higher quota $2a$, put $d=2a-h$ and $B=h d(L-1)^2/(2a)$. The least
loss is $\min(a/2,B)$. The only possible winning allocations are the first two atoms in full
(loss $a/2$) and masses $0,d,h$ in value order (loss $B$); both win at equality. If all
reports suppressed by the zero-loss lower-quota rule must stay silent, only the second of
these placements can minimize the new loss, and its loss is $B$, even when $B>a/2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1, p. 477, introduces quantization with prescribed reconstructions.
Proved here: the incompatible silence allocations and the exact nested-quota cost.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem nested_silence_quota_penalty (a L : ℝ)
    (ha : a ∈ Ioo (1 / 4 : ℝ) (1 / 3)) (hL : 1 < L) :
    let h:=1-2*a; let d:=2*a-h
    let legal:=fun s u v c : ℝ=>u∈Icc 0 a ∧ v∈Icc 0 a ∧ c∈Icc 0 h ∧ u+v+c=s
    let loss:=fun u v c : ℝ=>(u*v+u*c*L^2+v*c*(L-1)^2)/(u+v+c)
    let B:=h*d*(L-1)^2/(2*a)
    (∀ u v c,legal h u v c → (loss u v c=0 ↔ u=0 ∧ v=0 ∧ c=h)) ∧
      legal (2*a) a a 0 ∧ loss a a 0=a/2 ∧ legal (2*a) 0 d h ∧ loss 0 d h=B ∧
      ∀ u v c,legal (2*a) u v c → min (a/2) B≤loss u v c ∧
        (loss u v c=min (a/2) B ↔
          (u=a ∧ v=a ∧ c=0 ∧ a/2≤B) ∨ (u=0 ∧ v=d ∧ c=h ∧ B≤a/2)) ∧
        (c=h → B≤loss u v c ∧ (loss u v c=B ↔ u=0 ∧ v=d)) := by
  intro h d legal loss B
  obtain ⟨al,au⟩:=ha; have ap : 0<a := by linarith
  have ah : a<h := by dsimp [h]; linarith
  have dp : 0<d := by dsimp [d,h]; linarith
  have da : d<a := by dsimp [d]; linarith
  have sum : d+h=2*a := by dsimp [d]; ring
  let k:=(L-1)^2; have kp : 0<k := sq_pos_of_pos (sub_pos.mpr hL)
  have cmp : k<L^2 := by dsimp [k]; nlinarith only [hL]
  have den : 0<2*a := by linarith
  have e0 : loss a a 0=a/2 := by dsimp [loss]; field_simp; ring
  have e1 : loss 0 d h=B := by dsimp [loss,B]; rw [zero_add,sum]; ring
  refine ⟨?_,⟨⟨ap.le,le_rfl⟩,⟨ap.le,le_rfl⟩,⟨le_rfl,by linarith⟩,by ring⟩,e0,
    ⟨⟨le_rfl,ap.le⟩,⟨dp.le,da.le⟩,⟨by linarith,le_rfl⟩,by linarith⟩,e1,?_⟩
  · intro u v c ⟨hu,hv,hc,s⟩; constructor
    · intro z; change (_/(u+v+c):ℝ)=0 at z; rw [s,div_eq_zero_iff] at z
      have zero:=z.resolve_right (by linarith : h≠0)
      have uv:=mul_nonneg hu.1 hv.1; have uc:=mul_nonneg hu.1 hc.1; have vc:=mul_nonneg hv.1 hc.1
      have lc : 0<L^2 := kp.trans cmp
      have uc0 : u*c=0 := by
        by_contra ne; nlinarith only [zero,uv,mul_pos (lt_of_le_of_ne uc (Ne.symm ne)) lc,
          mul_nonneg vc kp.le]
      have vc0 : v*c=0 := by
        by_contra ne
        nlinarith only [zero,uv,mul_pos (lt_of_le_of_ne vc (Ne.symm ne)) kp,congrArg (·*L^2) uc0]
      have cp : c≠0 := by
        rintro rfl; have uv0 : u*v=0 := by simpa using zero
        rcases mul_eq_zero.mp uv0 with e|e <;> linarith [hu.2,hv.2]
      have u0:=(mul_eq_zero.mp uc0).resolve_right cp
      have v0:=(mul_eq_zero.mp vc0).resolve_right cp
      exact ⟨u0,v0,by linarith⟩
    · rintro ⟨rfl,rfl,rfl⟩; simp [loss]
  · intro u v c ⟨hu,hv,hc,s⟩
    let Z:=min (a/2) B; have za : Z≤a/2 := min_le_left ..; have zb : Z≤B := min_le_right ..
    have bk : B*(2*a)=h*d*k := div_mul_cancel₀ _ den.ne'
    have strict : B*(2*a)<a^2*k := by
      rw [bk]; apply mul_lt_mul_of_pos_right _ kp
      nlinarith only [sq_pos_of_pos (sub_pos.mpr ah),congrArg (·*h) sum]
    have eq : loss u v c*(2*a)=u*v+u*c*(L^2-k)+c*(2*a-c)*k := by
      change (_/(u+v+c):ℝ)*(2*a)=_; rw [s,div_mul_cancel₀ _ den.ne']; dsimp only [k]
      linear_combination c*(L-1)^2*s
    have extra:=mul_nonneg (mul_nonneg hu.1 hc.1) (sub_nonneg.mpr cmp.le)
    have uv:=mul_nonneg hu.1 hv.1
    have forced (ce : c=h) : B≤loss u v c ∧ (loss u v c=B ↔ u=0 ∧ v=d) := by
      have base : c*(2*a-c)*k=B*(2*a) := by rw [ce,bk]
      refine ⟨by apply (mul_le_mul_iff_left₀ den).mp; linarith only [eq,uv,extra,base],?_⟩
      constructor
      · intro e; have uz : u=0 := by
          by_contra ne
          have pos:=mul_pos (mul_pos (lt_of_le_of_ne hu.1 (Ne.symm ne)) (by linarith : 0<c))
              (sub_pos.mpr cmp)
          rw [e] at eq; linarith only [eq,base,uv,pos]
        exact ⟨uz,by linarith⟩
      · rintro ⟨rfl,rfl⟩; rw [ce,e1]
    have mid (cp : 0<c) (ch : c<h) : Z<loss u v c := by
      rcases le_total c a with lo|hi
      · have uvb : a*(a-c)≤u*v := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2),congrArg (·*a) s]
        have ca : c*a*k≤c*(2*a-c)*k := by
          nlinarith only [mul_nonneg (mul_nonneg hc.1 (sub_nonneg.mpr lo)) kp.le]
        have b0 : Z*(2*a)≤a^2 := by nlinarith only [mul_le_mul_of_nonneg_right za den.le]
        have b1 : Z*(2*a)<a^2*k := (mul_le_mul_of_nonneg_right zb den.le).trans_lt strict
        have pos:=add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr b0))
          (mul_pos cp (sub_pos.mpr b1))
        apply (mul_lt_mul_iff_left₀ den).mp; apply (mul_lt_mul_iff_right₀ ap).mp
        nlinarith only [pos,mul_le_mul_of_nonneg_left uvb ap.le,mul_le_mul_of_nonneg_left ca ap.le,
          mul_nonneg ap.le extra,congrArg (a*·) eq]
      · have sep : h*d*k<c*(2*a-c)*k := by
          apply mul_lt_mul_of_pos_right _ kp
          nlinarith only [mul_pos (sub_pos.mpr ch) (by linarith : 0<h+c-2*a),congrArg (·*h) sum]
        apply (mul_lt_mul_iff_left₀ den).mp
        nlinarith only [sep,bk,eq,uv,extra,mul_le_mul_of_nonneg_right zb den.le]
    rcases eq_or_lt_of_le hc.1 with zero|cp
    · have ua : u=a := by linarith [hu.2,hv.2]
      have va : v=a := by linarith [hu.2,hv.2]
      rw [ua,va,←zero,e0]; simp [eq_comm (a:=a/2),(by linarith : (0:ℝ)≠h)]
    · rcases eq_or_lt_of_le hc.2 with ce|ch
      · obtain ⟨le,pin⟩:=forced ce; refine ⟨zb.trans le,?_,fun _=>⟨le,pin⟩⟩
        constructor
        · intro e; have eqB:=le_antisymm (e.trans_le zb) le
          exact Or.inr ⟨(pin.mp eqB).1,(pin.mp eqB).2,ce,by linarith [e,eqB,za]⟩
        · rintro (⟨_,_,z,_⟩|⟨x,y,_,b⟩)
          · linarith
          · rw [pin.mpr ⟨x,y⟩,min_eq_right b]
      · have l:=mid cp ch; exact ⟨l.le,iff_of_false l.ne' (by rintro (⟨_,_,e,_⟩|⟨_,_,e,_⟩) <;>
          linarith),fun e=>False.elim (ch.ne e)⟩

end InformationTheory
