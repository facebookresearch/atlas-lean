/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Set

universe u

/-- **Capacities add exponentially for channels with distinguishable branches.**
Take two channels on finite alphabets with attained capacities $C_1,C_2$ in nats. Form the
disjoint sum: the sender chooses a branch and a letter, and the receiver sees the branch
label along with that channel's output. Its attained capacity is $\log(e^{C_1}+e^{C_2})$.
Input laws are parameterized by a branch probability $t\in[0,1]$ and two conditional input
laws, and every input law on the disjoint alphabet has this form. The first-branch
probability $e^{C_1}/(e^{C_1}+e^{C_2})$, together with capacity-achieving laws on each branch,
attains $\log(e^{C_1}+e^{C_2})$. Here each capacity maximizes output entropy minus expected
row entropy, allowing zero probabilities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.16, displayed capacity of a channel sum, p. 465. The
exercise asks for the log-sum-exp capacity of two disjoint memoryless channels. The finite,
attained one-letter formulation in nats, including a branch weight that attains it and
zero-weight branches, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem disjoint_channel_capacity {A B U V : Type u} [Fintype A] [Fintype B]
    [Fintype U] [Fintype V] (K : A → U → ℝ) (L : B → V → ℝ)
    (kn : ∀ x, (∀ y, 0 ≤ K x y) ∧ (∑ y, K x y) = 1)
    (ln : ∀ x, (∀ y, 0 ≤ L x y) ∧ (∑ y, L x y) = 1) (c d : ℝ) :
    let law := fun {X : Type u} [Fintype X] (p : X → ℝ) => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    let info := fun {X Y : Type u} [Fintype X] [Fintype Y] (p : X → ℝ) (K : X → Y → ℝ) =>
      (∑ y, negMulLog (∑ x, p x * K x y)) - ∑ x, p x * ∑ y, negMulLog (K x y)
    let W : A ⊕ B → U ⊕ V → ℝ := Sum.elim (fun x => Sum.elim (K x) (fun _ => 0))
      (fun x => Sum.elim (fun _ => 0) (L x))
    let input := fun t (p : A → ℝ) (q : B → ℝ) =>
      Sum.elim (fun x => t * p x) (fun x => (1 - t) * q x)
    let branch := exp c / (exp c + exp d)
    (IsGreatest {v | ∃ p : A → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ v = info p K} c) →
      (IsGreatest {v | ∃ q : B → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧ v = info q L} d) →
      IsGreatest {v | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ p q, law p ∧ law q ∧ v = info (input t p q) W}
        (log (exp c + exp d)) ∧ (∀ p q, law p → law q → info p K = c → info q L = d →
        info (input branch p q) W = log (exp c + exp d)) ∧
        ∀ r : A ⊕ B → ℝ, law r → ∃ t ∈ Set.Icc (0 : ℝ) 1,
          ∃ p q, law p ∧ law q ∧ r = input t p q := by
  intro law info W input branch C D
  let Z := exp c+exp d
  have zp : 0<Z := add_pos (exp_pos _) (exp_pos _)
  have bp : 0<branch := div_pos (exp_pos _) zp
  have bc : 1-branch=exp d/Z := by dsimp [branch,Z]; field_simp; ring
  have gp : 0<1-branch := bc ▸ div_pos (exp_pos _) zp
  have splitI t p q (hp : law p) (hq : law q) : info (input t p q) W = negMulLog t+
      negMulLog (1-t)+t*info p K+(1-t)*info q L := by
    have nx : (∑ y, ∑ x, p x*K x y)=1 := by rw [sum_comm]; simp_rw [← mul_sum,(kn _).2,mul_one,hp.2]
    have ny : (∑ y, ∑ x, q x*L x y)=1 := by rw [sum_comm]; simp_rw [← mul_sum,(ln _).2,mul_one,hq.2]
    dsimp only [info]; simp only [Fintype.sum_sum_type,input,W,Sum.elim_inl,Sum.elim_inr,mul_zero,
      sum_const_zero,add_zero,zero_add,negMulLog_zero,mul_assoc,← mul_sum,negMulLog_mul,
      sum_add_distrib,← sum_mul,nx,ny,one_mul]; ring
  have logb : log branch=c-log Z := by dsimp [branch]; rw [log_div (exp_pos _).ne' zp.ne',log_exp]
  have logg : log (1-branch)=d-log Z := by rw [bc,log_div (exp_pos _).ne' zp.ne',log_exp]
  have gain t (ht : 0≤t) (h1 : t≤1) : negMulLog t+negMulLog (1-t)+t*c+(1-t)*d≤log Z := by
    have gib x y (h : 0≤x) (hy : 0<y) : x-y ≤ x*log x-x*log y := by
      rcases h.eq_or_lt with e|e
      · simp [← e,hy.le]
      · have k := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (div_nonneg e.le hy.le)) hy.le
        rw [log_div e.ne' hy.ne'] at k; field_simp [hy.ne'] at k; linarith
    have h := gib t branch ht bp; have k := gib (1-t) (1-branch) (sub_nonneg.mpr h1) gp
    rw [logb] at h; rw [logg] at k; simp only [negMulLog_def]; nlinarith
  have opt p q (hp : law p) (hq : law q) (hc : info p K=c) (hd : info q L=d) :
      info (input branch p q) W=log Z := by
        rw [splitI _ _ _ hp hq,hc,hd]
        simp only [negMulLog_def,logb,logg]
        ring
  obtain ⟨p,p0,pn,pc⟩ := C.1; obtain ⟨q,q0,qn,qd⟩ := D.1
  refine ⟨⟨⟨branch,⟨bp.le,by linarith⟩,p,q,⟨p0,pn⟩,⟨q0,qn⟩,
    (opt p q ⟨p0,pn⟩ ⟨q0,qn⟩ pc.symm qd.symm).symm⟩,?_⟩,opt,?_⟩
  · rintro _ ⟨t,ht,p,q,hp,hq,rfl⟩; rw [splitI _ _ _ hp hq]
    have c1 := C.2 (show info p K ∈ _ from ⟨p,hp.1,hp.2,rfl⟩)
    have d1 := D.2 (show info q L ∈ _ from ⟨q,hq.1,hq.2,rfl⟩)
    linarith [gain t ht.1 ht.2,mul_le_mul_of_nonneg_left c1 ht.1,
      mul_le_mul_of_nonneg_left d1 (sub_nonneg.mpr ht.2)]
  · intro r hr
    let t := ∑ i, r (Sum.inl i)
    have target : (∑ i, r (Sum.inr i))=1-t := by
      have h := hr.2; rw [Fintype.sum_sum_type] at h; dsimp [t]; linarith
    have left : 0≤t := sum_nonneg fun i _ => hr.1 _
    have right : 0≤1-t := target ▸ sum_nonneg fun i _ => hr.1 _
    have normalize {X : Type u} [Fintype X] (v fallback : X → ℝ) (hf : law fallback)
        (vp : ∀ i, 0≤v i) (z : ℝ) (sum : ∑ i,v i=z) :
        ∃ a, law a ∧ ∀ i,v i=z*a i := by
      by_cases zero : z=0
      · refine ⟨fallback,hf,fun i => ?_⟩
        have le := single_le_sum (s := univ) (fun j _ => vp j) (mem_univ i)
        rw [sum,zero] at le; rw [zero,zero_mul]; exact le_antisymm le (vp _)
      · refine ⟨fun i => v i/z,
          ⟨fun i => div_nonneg (vp _) (sum ▸ sum_nonneg fun j _ => vp j),?_⟩,?_⟩
        · rw [← sum_div,sum,div_self zero]
        · intro i; field_simp
    obtain ⟨a,al,ai⟩ := normalize (fun i => r (.inl i)) p ⟨p0,pn⟩ (fun i => hr.1 _) t rfl
    obtain ⟨b,bl,bi⟩ := normalize (fun i => r (.inr i)) q ⟨q0,qn⟩ (fun i => hr.1 _) (1-t) target
    refine ⟨t,⟨left,by linarith⟩,a,b,al,bl,?_⟩
    funext i; cases i with | inl i => exact ai i | inr i => exact bi i


end InformationTheory
