/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real
open scoped BigOperators
noncomputable section

private def normAt {A : Type*} [Fintype A] [Nonempty A] (w : A → ℝ) (a : ℝ) (f : A → ℝ) :=
  if a=0 then univ.sup' univ_nonempty (fun i => |f i|) else (∑ i,w i*|f i|^(a⁻¹))^a
private lemma posNorm {A : Type*} [Fintype A] [Nonempty A] (w : A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : ℝ) (f : A → ℝ) : 0≤normAt w a f := by
  unfold normAt; split_ifs
  · exact (abs_nonneg (f (Classical.arbitrary A))).trans
      (le_sup' (fun i : A => |f i|) (mem_univ (Classical.arbitrary A)))
  · exact rpow_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (rpow_nonneg (abs_nonneg _) _)) _
private lemma edge {A : Type*} [Fintype A] [Nonempty A] (w : A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f g : A → ℝ) : (∑ i,w i*(f i*g i))≤normAt w 0 f*normAt w 1 g := by
  simp only [normAt,ite_true,one_ne_zero,ite_false,inv_one,rpow_one,mul_sum]
  apply sum_le_sum; intro i _
  have H : |f i|≤univ.sup' univ_nonempty (fun j => |f j|) :=
    le_sup' (fun j : A => |f j|) (mem_univ i)
  have V := (le_abs_self (f i*g i)).trans_eq (abs_mul _ _)
  nlinarith only [mul_le_mul_of_nonneg_left V (hw i),
    mul_le_mul_of_nonneg_right H (mul_nonneg (hw i) (abs_nonneg (g i)))]
private lemma holder {A : Type*} [Fintype A] [Nonempty A] (w : A → ℝ) (hw : ∀ i, 0 < w i)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1) (f g : A → ℝ) :
    (∑ i,w i*(f i*g i))≤normAt w a f*normAt w b g := by
  rcases ha.eq_or_lt with z|ap
  · subst a; simp only [zero_add] at sum; subst b; exact edge w (fun i => (hw i).le) f g
  rcases hb.eq_or_lt with z|bp
  · subst b; simp only [add_zero] at sum; subst a
    simpa only [mul_comm (g _) (f _),mul_comm (normAt w 0 g)] using edge w (fun i => (hw i).le) g f
  have conj : (a⁻¹).HolderConjugate b⁻¹ := holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ ap).mpr (by linarith),by simpa using sum⟩
  let F (i : A) := w i^a*|f i|; let G (i : A) := w i^b*|g i|
  have pw (t : ℝ) (tp : 0<t) (z : A → ℝ) i : (w i^t*|z i|)^(t⁻¹)=w i*|z i|^(t⁻¹) := by
    rw [mul_rpow (rpow_nonneg (hw i).le _) (abs_nonneg _),rpow_rpow_inv (hw i).le tp.ne']
  have H := inner_le_Lp_mul_Lq_of_nonneg (f := F) (g := G) univ conj
    (fun i _ => mul_nonneg (rpow_nonneg (hw i).le _) (abs_nonneg _))
    (fun i _ => mul_nonneg (rpow_nonneg (hw i).le _) (abs_nonneg _))
  dsimp only [F,G] at H; simp_rw [pw a ap,pw b bp] at H
  simp only [one_div,inv_inv] at H; simp only [normAt,ap.ne',bp.ne',ite_false]
  apply le_trans (sum_le_sum fun i _ => ?_) H
  rw [show w i^a*|f i| * (w i^b*|g i|)=w i^a*w i^b*(|f i| * |g i|) by ring,
    ← rpow_add (hw i),sum,rpow_one, ← abs_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self (f i*g i)) (hw i).le
private lemma detect {A : Type*} [Fintype A] [Nonempty A] (w : A → ℝ) (hw : ∀ i, 0 < w i)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1) (g : A → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (bound : ∀ f : A → ℝ, (∑ i,w i*(f i*g i))≤normAt w a f*C) : normAt w b g ≤ C := by
  classical
  let s i : ℝ := if 0≤g i then 1 else -1
  have sg i : s i*g i=|g i| := by
    dsimp only [s]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have sa i : |s i|=1 := by dsimp only [s]; split_ifs <;> norm_num
  rcases ha.eq_or_lt with z|ap
  · subst a; simp only [zero_add] at sum; subst b; have h := bound s
    simp only [normAt,ite_true,sg,sa,Finset.sup'_const] at h
    simpa only [normAt,one_ne_zero,ite_false,inv_one,rpow_one,one_mul] using h
  rcases hb.eq_or_lt with z|bp
  · subst b; simp only [add_zero] at sum; subst a; simp only [normAt,ite_true,sup'_le_iff]
    intro i _; let f j := if j=i then s i else 0
    have h := bound f
    have lhs : (∑ j,w j*(f j*g j))=w i*|g i| := by
      rw [sum_eq_single i]
      · simp [f,sg]
      · intro j _ h; simp [f,h]
      · simp
    have rhs : normAt w 1 f=w i := by
      simp only [normAt,one_ne_zero,ite_false,inv_one,rpow_one]; rw [sum_eq_single i]
      · simp [f,sa]
      · intro j _ h; simp [f,h]
      · simp
    rw [lhs,rhs] at h; exact le_of_mul_le_mul_left h (hw i)
  let S := ∑ i,w i*|g i|^b⁻¹
  have sn : 0≤S := sum_nonneg fun i _ => mul_nonneg (hw i).le (rpow_nonneg (abs_nonneg _) _)
  simp only [normAt,bp.ne',ite_false]; change S^b≤C
  rcases sn.eq_or_lt with z|sp
  · rw [← z,zero_rpow bp.ne']; exact hc
  let f i := s i*|g i|^(a/b)
  have E i : f i*g i=|g i|^b⁻¹ := by
    change s i*|g i|^(a/b)*g i=_; rw [mul_right_comm,sg]
    have eq : 1+a/b=b⁻¹ := by field_simp; linarith
    calc
      _ = |g i|^(1:ℝ)*|g i|^(a/b) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add_of_nonneg (abs_nonneg _) zero_le_one (by positivity),eq]
  have F : normAt w a f=S^a := by
    simp only [normAt,ap.ne',ite_false]; congr 1; apply sum_congr rfl; intro i _
    dsimp only [f]
    rw [abs_mul,sa,one_mul,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _), ← rpow_mul (abs_nonneg _)]
    congr 2; field_simp
  have H := bound f; simp_rw [E] at H; rw [F] at H
  apply le_of_mul_le_mul_left (a := S^a) _ (rpow_pos_of_pos sp _)
  rw [← rpow_add sp,sum,rpow_one]; exact H

/-- **Self-adjoint score bounds reverse the conjugate exponents.**
On a finite nonempty alphabet with positive probability weights, let $T$ be a real linear
operator self-adjoint for the weighted product pairing. Write $N_a$ for the probability
$L^{1/a}$ norm, using the maximum absolute value at $a=0$. For $a,b\in[0,1]$ and $C\ge0$,
if $N_b(Tf)\le C N_a(f)$ for every score, then $N_{1-a}(Tg)\le C N_{1-b}(g)$ for every $g$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 9.19, p. 259, in the finite full-support real setting. The
reciprocal-exponent parametrization of the norms, including zero for infinity, is used here. -/
theorem self_adjoint_test_duality {A : Type*} [Fintype A] [Nonempty A]
    (w : {d : A → ℝ // (∑ i, d i) = 1})
    (hw : ∀ i, 0 < w.val i) (T : (A → ℝ) →ₗ[ℝ] (A → ℝ))
    (symm : ∀ f g, (∑ i, w.val i * (f i * T g i)) = ∑ i, w.val i * (T f i * g i))
    (a b : Set.Icc (0 : ℝ) 1) (C : ℝ) (hc : 0 ≤ C) :
    let N := fun (t : ℝ) (f : A → ℝ) => if t=0 then univ.sup' univ_nonempty (fun i => |f i|)
      else (∑ i, w.val i*|f i|^t⁻¹)^t
    (∀ f, N b (T f) ≤ C*N a f) → ∀ g, N (1-a) (T g) ≤ C*N (1-b) g := by
  intro N hyp g
  have pos := posNorm w.val (fun i => (hw i).le) (1-b) g
  apply detect w.val hw a (1-a) a.property.1 (sub_nonneg.mpr a.property.2) (by ring) (T g) _
    (mul_nonneg hc pos)
  intro f; rw [symm]
  apply (holder w.val hw b (1-b) b.property.1 (sub_nonneg.mpr b.property.2) (by ring) (T f) g).trans
  have H := mul_le_mul_of_nonneg_right (hyp f) pos
  change normAt w.val b (T f)*normAt w.val (1-b) g≤C*normAt w.val a f*normAt w.val (1-b) g at H
  linarith only [H]

end
end MathlibExt.Complexity
