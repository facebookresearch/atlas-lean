/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Set

/-- **Remote logarithmic prediction and the information bottleneck.**
Let $X,Y$ have a positive joint law on finite nonempty alphabets. A finite message $W$ is
sampled using only $Y$, by a positive stochastic encoder; a decoder reports a positive law
on $X$ given $W$. For any real budget on $I(Y;W)$ and threshold $d$, expected log loss at most
$d$ is feasible exactly when an encoder within budget has $I(X;W)\ge H(X)-d$. This equivalence
holds for each fixed finite message alphabet. For every such encoder, its posterior
report attains loss $H(X)-I(X;W)$; any other report pays the mean posterior-to-report KL
in addition. Entropy, information and loss use natural logarithms.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.20(a), p. 549. The exercise asks for the noisy-source
block log-loss infimum via the information bottleneck curve. The positive finite-channel
feasibility equivalence at one observation and the exact report-dependent excess in nats
are proved here, not tensorization or an operational coding result.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem remote_log_loss_bottleneck {X Y W : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [Fintype W] (p : X → Y → ℝ)
    (pp : ∀ x y, 0 < p x y) (pn : ∑ x, ∑ y, p x y = 1) (R d : ℝ) :
    let u := fun x => ∑ y, p x y
    let v := fun y => ∑ x, p x y
    let H := -∑ x, u x * log (u x)
    let enc := fun (k : Y → W → ℝ) => (∀ y w, 0 < k y w) ∧ ∀ y, ∑ w, k y w = 1
    let dec := fun (q : W → X → ℝ) => (∀ w x, 0 < q w x) ∧ ∀ w, ∑ x, q w x = 1
    let P := fun k w x => ∑ y, p x y * k y w
    let m := fun k w => ∑ x, P k w x
    let post := fun k w x => P k w x / m k w
    let ix := fun k => ∑ w, ∑ x, P k w x * log (post k w x / u x)
    let iy := fun k => ∑ y, ∑ w, v y * k y w * log (k y w / m k w)
    let loss := fun k (q : W → X → ℝ) => -∑ w, ∑ x, P k w x * log (q w x)
    (∑ x, u x) = 1 ∧ (∀ k, enc k → dec (post k) ∧ loss k (post k) = H - ix k ∧
      ∀ q, dec q → loss k q - loss k (post k) =
        ∑ w, m k w * ∑ x, post k w x * log (post k w x / q w x)) ∧
      ((∃ k q, enc k ∧ dec q ∧ iy k ≤ R ∧ loss k q ≤ d) ↔
        ∃ k, enc k ∧ iy k ≤ R ∧ H - d ≤ ix k) := by
  intro u v H enc dec P m post ix iy loss
  have up x : 0 < u x := sum_pos (fun y _ => pp x y) univ_nonempty
  have facts k (hk : enc k) : dec (post k) ∧ loss k (post k)=H-ix k ∧
      ∀ q, dec q → loss k q-loss k (post k)=
        ∑ w,m k w*∑ x,post k w x*log (post k w x/q w x) := by
    have pos w x : 0<P k w x := sum_pos (fun y _ => mul_pos (pp _ _) (hk.1 _ _)) univ_nonempty
    have mp w : 0<m k w := sum_pos (fun x _ => pos w x) univ_nonempty
    have ep : dec (post k) := ⟨fun w x => div_pos (pos w x) (mp w),fun w => by
      dsimp only [post]; rw [← sum_div,show (∑ x,P k w x)=m k w from rfl,div_self (mp w).ne']⟩
    have marg x : ∑ w,P k w x=u x := by
      dsimp only [P,u]; rw [sum_comm]; simp_rw [← mul_sum,hk.2,mul_one]
    have cross : (∑ w,∑ x,P k w x*log (u x))=∑ x,u x*log (u x) := by
      rw [sum_comm]; simp_rw [← sum_mul,marg]
    have atom w x : P k w x*log (post k w x/u x)=
        P k w x*log (post k w x)-P k w x*log (u x) := by
      rw [log_div (ep.1 _ _).ne' (up _).ne']; ring
    refine ⟨ep,?_,?_⟩
    · dsimp only [loss,H,ix]; simp_rw [atom,sum_sub_distrib,cross]; ring
    · intro q hq; have atom' w x : m k w*(post k w x*log (post k w x/q w x)) =
          P k w x*log (post k w x)-P k w x*log (q w x) := by
        rw [log_div (ep.1 _ _).ne' (hq.1 _ _).ne']; dsimp only [post]; field_simp [(mp w).ne']
      dsimp only [loss]; simp_rw [mul_sum,atom',sum_sub_distrib]; ring
  refine ⟨pn,facts,?_⟩; constructor
  · rintro ⟨k,q,hk,hq,rate,ls⟩; obtain ⟨ep,e,diff⟩ := facts k hk
    have nn w : 0 ≤ ∑ x, post k w x*log (post k w x/q w x) := by
      have h := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ _ _
        (fun x _ => (ep.1 w x).le) (fun x _ => hq.1 w x)
      simpa only [ep.2,hq.2,div_self one_ne_zero,log_one,mul_zero] using h
    have mp w : 0 ≤ m k w := sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (pp _ _).le (hk.1 _ _).le
    exact ⟨k,hk,rate,by
      linarith [diff q hq,sum_nonneg (s := univ) (fun w _ => mul_nonneg (mp w) (nn w))]⟩
  · rintro ⟨k,hk,rate,hi⟩; refine ⟨k,post k,hk,(facts k hk).1,rate,?_⟩
    rw [(facts k hk).2.1]; linarith

end InformationTheory
