/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Two assigned filter channels can hide different persistence rates, but never three.**
A stationary signal has geometric covariance with positive persistence $r<1$. Subtract a
scaled previous sample at each of two ends. On channel $i$ the nominal past-sample weights
are $u_i,v_i$, both multiplied by one unknown positive gain. At lags one, three and five,
the directed covariance, up to a positive scale and additive floor specific to that channel,
is $(H-u_i)(L-v_i)(L/H)^n$ for $n=0,1,2$: the two one-step factors vanish at $H=1/(gr)$
and $L=r/g$, where $g$ is the common gain. In particular $L/H=r^2$.
Both banks of nominal weights are strictly increasing along the same finite index order.
All weights are positive and every right weight is below every left weight. Two models
with different persistence can agree at all three lags on at most two channels in the finite
bank. For any specified two channels, different persistences can make exactly those two agree,
even with unchanged channel scales and floors; the common filter gain can differ.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.26, p. 467, considers Gauss–Markov noise.
Proved here: the sharp agreement limit and prescribed-location aliases for directed filter banks.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem directed_filter_persistence_distance {n : ℕ} (u v : Fin n → ℝ)
    (ord : StrictMono u ∧ StrictMono v) (gap : ∀ i j, 0 < v i ∧ v i < u j) :
    let F := fun (H L : ℝ) (a b : Fin n → ℝ) i (k : ℕ) =>
      b i+a i*(H-u i)*(L-v i)*(L/H)^k
    (∀ H L h l : ℝ,0<L → L<H → 0<l → l<h → L/H≠l/h → ∀ a b A B : Fin n → ℝ,
      (∀ i,0<a i ∧ 0<A i) → ∀ i j k : Fin n,i<j → j<k →
        ¬∀ z∈({i,j,k} : Set (Fin n)),∀ d≤2,F H L a b z d=F h l A B z d) ∧
      ∀ i j : Fin n,i<j → ∃ H L h l : ℝ,0<L ∧ L<H ∧ 0<l ∧ l<h ∧ L/H≠l/h ∧
        ∀ z : Fin n,(∀ d≤2,F H L (fun _ => 1) (fun _ => 0) z d=
          F h l (fun _ => 1) (fun _ => 0) z d) ↔ z=i ∨ z=j := by
  intro F; obtain ⟨us,vs⟩ := ord
  have blind H L h l (Lp : 0<L) (LH : L<H) (lp : 0<l) (lh : l<h) (ne : L/H≠l/h)
      (a b A B : Fin n → ℝ) z (ap : 0<a z)
      (read : ∀ d≤2,F H L a b z d=F h l A B z d) : H=u z ∨ L=v z := by
    let x:=L/H; let y:=l/h; let s:=a z*(H-u z)*(L-v z); let t:=A z*(h-u z)*(l-v z)
    have r0 := read 0 (by decide); have r1 := read 1 (by decide); have r2 := read 2 (by decide)
    simp only [F,pow_zero,mul_one,pow_one] at r0 r1 r2
    change b z+s=B z+t at r0; change b z+s*x=B z+t*y at r1; change b z+s*x^2=B z+t*y^2 at r2
    have eq : s*(x-1)*(x-y)=0 := by linear_combination r2-(y+1)*r1+y*r0
    have xu : x<1 := (div_lt_one (Lp.trans LH)).mpr LH
    have prod := (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ne)
    have zero := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr xu.ne)
    rcases mul_eq_zero.mp zero with g|g
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left ap.ne'))
    · exact Or.inr (sub_eq_zero.mp g)
  constructor
  · intro H L h l Lp LH lp lh ne a b A B ap i j k ij jk all
    have part z (hz : z∈({i,j,k} : Set (Fin n))) := blind H L h l Lp LH lp lh ne a b A B z
      (ap z).1 (all z hz)
    rcases part i (by simp) with a1|a1 <;> rcases part j (by simp) with b1|b1 <;>
      rcases part k (by simp) with c1|c1
    all_goals first | exact (us ij).ne (a1.symm.trans b1) | exact (us jk).ne (b1.symm.trans c1)
                    | exact (us (ij.trans jk)).ne (a1.symm.trans c1)
                    | exact (vs ij).ne (a1.symm.trans b1) | exact (vs jk).ne (b1.symm.trans c1)
                    | exact (vs (ij.trans jk)).ne (a1.symm.trans c1)
  · intro i j ij; have ui := (gap i i).1.trans (gap i i).2
    have uj := (gap j j).1.trans (gap j j).2
    have ratio : v i/u j<v j/u i := (div_lt_div_iff₀ uj ui).mpr
      ((mul_lt_mul_of_pos_right (vs ij) ui).trans (mul_lt_mul_of_pos_left (us ij) (gap j j).1))
    refine ⟨u i,v j,u j,v i,(gap j i).1,(gap j i).2,(gap i j).1,(gap i j).2,ratio.ne',?_⟩
    intro z; constructor
    · intro read; have hz := blind _ _ _ _ (gap j i).1 (gap j i).2 (gap i j).1 (gap i j).2
        ratio.ne' (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) z (by norm_num) read
      rcases hz with h|h; · exact Or.inl (us.injective h.symm)
      exact Or.inr (vs.injective h.symm)
    · rintro (rfl|rfl) d _ <;> simp [F]

end InformationTheory
