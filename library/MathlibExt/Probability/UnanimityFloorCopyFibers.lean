/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unanimity under copying and additive label offsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan analyzes
independent repetitions. The copy mixture, floors and horizon-invariant parameter region are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnanimityFloorCopyFibers

/-- **Label readout in a panel whose entries may all be copies.** The copy probability
is $x/(1+x)$ and the noncopy mode uses independent draws. A label with probability $p$
contributes its unanimity probability scaled by its efficiency $e$ above an additive
instrument offset $f$. Thus these are readings, not necessarily probabilities after offset.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan uses independent
repetitions. The shared-copy alternative and label-specific readout are defined here. -/
noncomputable def readout (x p e f : ℝ) (k : ℕ) := f+e*(x*p+p^k)/(1+x)

/-- **Three consecutive unanimity readings identify the source and the whole copy-odds region.**
Use panel sizes one, two and three with interior source masses, nonnegative common copy odds,
nonnegative offsets and positive efficiencies at most one. The ratios of the two successive
losses give each source mass. Two further identifiable coefficients give lower and upper
constraints for any proposed copy odds and recover its only possible efficiencies and
offsets. Every admissible fit of the three panels predicts all larger panels as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan studies
independent sampling and error reduction. The three-panel readout inverse and its full ambiguity
with copying are proved here. -/
theorem fibers {I : Type*} (x : ℝ) (p e f : I → ℝ) (px : 0 ≤ x)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (he : ∀ i, 0 < e i ∧ e i ≤ 1) (hf : ∀ i, 0 ≤ f i) :
    let Y := fun i ↦ readout x (p i) (e i) (f i)
    let P := fun i ↦ (Y i 2-Y i 3)/(Y i 1-Y i 2)
    let B := fun i ↦ (Y i 1-Y i 2)/(P i*(1-P i)); let C := fun i ↦ Y i 1-B i*P i
    P=p ∧ (∀ i,B i=e i/(1+x) ∧ C i=f i+B i*x*p i) ∧
      (∀ i,B i*(1+x) ≤ 1 ∧ 0 ≤ C i-B i*x*P i) ∧
      ∀ z : ℝ,0 ≤ z → let E := fun i ↦ B i*(1+z); let F := fun i ↦ C i-B i*z*P i
        ((∀ i,E i ≤ 1 ∧ 0 ≤ F i) ↔ ∀ i,z ≤ 1/B i-1 ∧ z ≤ C i/(B i*P i)) ∧
        (∀ i k,readout z (P i) (E i) (F i) k=Y i k) ∧
        ∀ q u v : I → ℝ,(∀ i,0 < q i ∧ q i < 1) → (∀ i,0 < u i) →
          (∀ i k,1 ≤ k → k ≤ 3 → readout z (q i) (u i) (v i) k=Y i k) → q=P ∧ u=E ∧ v=F := by
  intro Y P B C
  have get i (a b c d : ℝ) (pa : 0 ≤ a) (pb : 0 < b ∧ b < 1) (pc : 0 < c)
      (r : ∀ k,1 ≤ k → k ≤ 3 → readout a b c d k=Y i k) :
      P i=b ∧ B i=c/(1+a) ∧ C i=d+B i*a*b := by
    have den : 0 < 1+a := by linarith
    have one := (r 1 (by decide) (by decide)).symm
    have two := (r 2 (by decide) (by decide)).symm
    have three := (r 3 (by decide) (by decide)).symm
    have loss : Y i 1-Y i 2=c/(1+a)*b*(1-b) := by rw [one,two]; dsimp [readout]; ring
    have pos : 0 < Y i 1-Y i 2 := loss ▸ mul_pos (mul_pos (div_pos pc den) pb.1) (sub_pos.mpr pb.2)
    have src : P i=b := by
      dsimp only [P]; apply (div_eq_iff pos.ne').mpr
      rw [one,two,three]; dsimp [readout]; ring
    have gain : B i=c/(1+a) := by
      dsimp only [B]; rw [src,loss]; field_simp [pb.1.ne',(sub_ne_zero.mpr pb.2.ne')]
    refine ⟨src,gain,?_⟩; dsimp only [C]; rw [src,gain,one]; dsimp [readout]
    field_simp [den.ne']; ring
  have orig i := get i x (p i) (e i) (f i) px (hp i) (he i).1 (fun _ _ _ ↦ rfl)
  have eq : P=p := funext fun i ↦ (orig i).1
  have actual i : B i*(1+x) ≤ 1 ∧ 0 ≤ C i-B i*x*P i := by
    rw [eq,(orig i).2.2,(orig i).2.1,div_mul_cancel₀ _ (by linarith : 1+x≠0)]
    exact ⟨(he i).2,by linarith only [hf i]⟩
  refine ⟨eq,fun i ↦ (orig i).2,actual,?_⟩; intro z pz E F
  have nz : 1+z≠0 := by linarith
  have bp i : 0 < B i := (orig i).2.1 ▸ div_pos (he i).1 (by linarith)
  refine ⟨?_,?_,?_⟩
  · have each i : E i ≤ 1 ∧ 0 ≤ F i ↔ z ≤ 1/B i-1 ∧ z ≤ C i/(B i*P i) := by
      dsimp only [E,F]; rw [le_div_iff₀ (mul_pos (bp i) (eq ▸ (hp i).1))]
      constructor <;> rintro ⟨h,k⟩ <;> constructor
      · apply le_sub_iff_add_le.mpr; apply (le_div_iff₀ (bp i)).mpr; nlinarith only [h]
      · linarith only [k]
      · have j := (le_div_iff₀ (bp i)).mp (le_sub_iff_add_le.mp h); linarith only [j]
      · linarith only [k]
    exact forall_congr' each
  · intro i k; dsimp only [E,F,Y,readout]; rw [eq,(orig i).2.2,(orig i).2.1]
    field_simp [nz,show 1+x≠0 by linarith]; ring
  · intro q u v pq pu fit; have other i := get i z (q i) (u i) (v i) pz (pq i) (pu i) (fit i)
    refine ⟨funext fun i ↦ (other i).1.symm,?_,?_⟩
    · funext i; dsimp only [E]; rw [(other i).2.1,div_mul_cancel₀ _ nz]
    · funext i; dsimp only [F]; rw [(other i).1,(other i).2.2]; ring

end MathlibExt.Probability.UnanimityFloorCopyFibers
