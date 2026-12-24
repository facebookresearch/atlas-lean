/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Free
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **A stake cap gives an exact dual price for covering a binary-tree payoff on every path.**
Each leaf specifies a real payment. Before each binary outcome a strategy stakes at most
its nonnegative local cap in absolute value, losing the signed stake on the left or gaining
it on the right. The smallest initial capital sufficient on every path is the larger of the
mean child price and the more expensive child price minus the cap. Equivalently it is the
largest expected payment under arbitrary nodewise right probabilities $p$, net of a charge
of the local cap times $|2p-1|$ at each visited fork. Both bounds are attained. In a
one-leaf tree both prices are the payment, with no stake or charge.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 3.13, p. 73, sets out binary decision trees. The least
initial capital and dual branch-bias representation with bounded stakes are proved here. -/
theorem capped_binary_tree_payoff (tree : FreeMagma ℝ) (cap : List Bool → ℝ)
    (pos : ∀ h, 0 ≤ cap h) :
    let price : FreeMagma ℝ → List Bool → ℝ := FreeMagma.rec (fun a _ => a)
      (fun _ _ L R h => max ((L (false::h)+R (true::h))/2) (max (L (false::h)) (R (true::h))-cap h))
    let cover : FreeMagma ℝ → List Bool → ℝ → Prop := FreeMagma.rec (fun a _ c => a≤c)
      (fun _ _ L R h c => ∃ s : ℝ, |s|≤cap h ∧ L (false::h) (c-s) ∧ R (true::h) (c+s))
    let adversary : FreeMagma ℝ → List Bool → ℝ → Prop := FreeMagma.rec (fun a _ z => z=a)
      (fun _ _ L R h z => ∃ p u v : ℝ, p∈Set.Icc 0 1 ∧ L (false::h) u ∧ R (true::h) v ∧
        z=(1-p)*u+p*v-cap h*|2*p-1|)
    ∀ h, IsLeast {c | cover tree h c} (price tree h) ∧
      IsGreatest {z | adversary tree h z} (price tree h) := by
  intro price cover adversary
  have fork a b M (nn : 0≤M) :
      let v := max ((a+b)/2) (max a b-M)
      (∀ c : ℝ,v≤c ↔ ∃ s : ℝ, |s|≤M ∧ a≤c-s ∧ b≤c+s) ∧
      (∀ p∈Set.Icc (0:ℝ) 1,(1-p)*a+p*b-M*|2*p-1|≤v) ∧
      ∃ p∈Set.Icc (0:ℝ) 1,(1-p)*a+p*b-M*|2*p-1|=v := by
    intro v
    have primal c : v≤c ↔ ∃ s : ℝ, |s|≤M ∧ a≤c-s ∧ b≤c+s := by
      dsimp only [v]; rw [max_le_iff,sub_le_iff_le_add,max_le_iff]; constructor
      · rintro ⟨z,A,B⟩
        refine ⟨max (-M) (b-c),abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (by linarith)⟩,?_,?_⟩
        · apply le_sub_comm.mp; exact max_le (by linarith) (by linarith)
        · linarith only [le_max_right (-M) (b-c)]
      · rintro ⟨s,bd,l,r⟩; obtain ⟨lo,hi⟩ := abs_le.mp bd
        exact ⟨by linarith,by linarith,by linarith⟩
    obtain ⟨s,bd,L,R⟩ := (primal v).mp le_rfl
    refine ⟨primal,?_,?_⟩
    · intro p hp; have l := mul_le_mul_of_nonneg_left L (sub_nonneg.mpr hp.2)
      have r := mul_le_mul_of_nonneg_left R hp.1
      have z : (2*p-1)*s≤M*|2*p-1| := (le_abs_self _).trans (by
        rw [abs_mul,mul_comm M]
        exact mul_le_mul_of_nonneg_left bd (abs_nonneg _))
      linarith only [l,r,z]
    · by_cases e : max a b-M≤(a+b)/2
      · refine ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
        dsimp only [v]; rw [max_eq_left e]; norm_num; ring
      · dsimp only [v]; rw [max_eq_right (le_of_not_ge e)]; rcases le_total a b with h|h
        · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [max_eq_right h]; norm_num⟩
        · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [max_eq_left h]; norm_num⟩
  have main : ∀ h,(∀ c,cover tree h c ↔ price tree h≤c) ∧
      IsGreatest {z | adversary tree h z} (price tree h) := by
    induction tree using FreeMagma.rec with
    | of a => intro h; exact ⟨fun _ => Iff.rfl,⟨rfl,fun _ e => le_of_eq e⟩⟩
    | mul l r il ir =>
      intro h; obtain ⟨L,AL⟩ := il (false::h); obtain ⟨R,AR⟩ := ir (true::h)
      obtain ⟨P,D,⟨p,hp,eq⟩⟩ := fork (price l (false::h)) (price r (true::h)) _ (pos h)
      refine ⟨?_,⟨⟨p,_,_,hp,AL.1,AR.1,eq.symm⟩,?_⟩⟩
      · intro c; change (∃ s : ℝ, |s|≤cap h ∧ cover l (false::h) (c-s) ∧
          cover r (true::h) (c+s)) ↔ _
        rw [P]; simp_rw [L,R]
      · rintro z ⟨q,u,v,hq,hu,hv,rfl⟩; exact (sub_le_sub_right (add_le_add
          (mul_le_mul_of_nonneg_left (AL.2 hu) (sub_nonneg.mpr hq.2))
          (mul_le_mul_of_nonneg_left (AR.2 hv) hq.1)) _).trans (D q hq)
  intro h; obtain ⟨C,A⟩ := main h; exact ⟨⟨(C _).mpr le_rfl,fun _ e => (C _).mp e⟩,A⟩

end MathlibExt.Probability
