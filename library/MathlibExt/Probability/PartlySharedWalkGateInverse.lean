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
# Inferring a partially shared clock from replicated moves

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and loops, pp. 35–37; §2.2.3, independent repetitions, pp. 22–23.
Vadhan discusses walk transitions and independent trials. The common-versus-private gate
measurement and reconstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PartlySharedWalkGateInverse

/-- **Replicate mass for an off-diagonal event under a partially shared gate.**
Use $k>0$ walkers with independent transition proposals of event probability $p$. With
weight $c$ all proposals use one common Bernoulli gate of chance $t$; otherwise they use
$k$ mutually independent Bernoulli($t$) gates. The regime choice and the gate draws are
independent of the proposal vector. Count only the event that every replica moves as marked.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and loops, pp. 35–37; §2.2.3, independent repetitions, pp. 22–23.
Vadhan treats finite walks and independent repetitions. The partially synchronized gate and its
replicate measurement are defined here. -/
def allMove (t c p : ℝ) (k : ℕ) := (c*t+(1-c)*t^k)*p^k

/-- **A replicated move separates a shared clock from private holding.** Assume
a gate chance strictly between zero and one, sharing weight $0<c≤1$ and a marked
off-diagonal probability $0<p≤1$. The same parameters apply for all replica counts.
From the one-, two- and three-replica masses recover
both gate parameters without observing the gates. Then every marginal row of the lazy walk
recovers its original row. With independent gates only, even arbitrarily many replicate
readings can agree between different gate and move probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and loops, pp. 35–37; §2.2.3, independent repetitions, pp. 22–23.
Vadhan describes loops of a finite walk. The three-replica calibration and the private-gate
nonidentifiability are proved here. -/
theorem identify {I : Type*} [DecidableEq I] (P : I → I → ℝ) (t c p : ℝ)
    (gate : t ∈ Set.Ioo (0 : ℝ) 1) (share : 0 < c) (mark : 0 < p) :
    let h := allMove t c p; let U := h 2/(h 1)^2-1; let V := h 3/(h 1)^3-1
    let T := U/(V-U); let C := U*T/(1-T)
    let A := fun i j ↦ (if i=j then 1-t else 0)+t*P i j
    T=t ∧ C=c ∧ (∀ i j,(A i j-(if i=j then 1-T else 0))/T=P i j) ∧
      (∀ u d z : ℝ,u∈Set.Ioo (0:ℝ) 1 → 0 < d → 0 < z →
        (∀ k,1 ≤ k → k ≤ 3 → h k=allMove u d z k) → t=u ∧ c=d ∧ p=z) ∧
      (∀ k,allMove (1/2) 0 (1/3) k=allMove (1/3) 0 (1/2) k) := by
  intro h U V T C A
  have calc' (t c p : ℝ) (ht : t∈Set.Ioo (0:ℝ) 1) (hc : 0 < c) (hp : 0 < p) :
      let h := allMove t c p; let u := h 2/(h 1)^2-1; let v := h 3/(h 1)^3-1
      u/(v-u)=t ∧ u*t/(1-t)=c ∧ h 1=t*p := by
    intro h u v
    have f : h 1=t*p := by dsimp [h,allMove]; ring
    have a : u=c*(1-t)/t := by
      dsimp only [u]; rw [f]; dsimp [h,allMove]
      field_simp [ht.1.ne',hp.ne']; ring
    have b : v-u=c*(1-t)/t^2 := by
      dsimp only [v]; rw [f,a]; dsimp [h,allMove]
      field_simp [ht.1.ne',hp.ne']; ring
    rw [b,a]; refine ⟨?_,?_,f⟩ <;> field_simp [hc.ne',ht.1.ne',(sub_pos.mpr ht.2).ne']
  obtain ⟨first,second,raw⟩ := calc' t c p gate share mark
  change T=t at first; change U*t/(1-t)=c at second
  refine ⟨first,by dsimp only [C]; rwa [first],?_,?_,?_⟩
  · intro i j; dsimp only [A]; rw [first,add_sub_cancel_left,mul_div_cancel_left₀ _ gate.1.ne']
  · intro u d z hu hd hz obs; obtain ⟨ft,sc,rz⟩ := calc' u d z hu hd hz
    have H1 := obs 1 (by decide) (by decide); have H2 := obs 2 (by decide) (by decide)
    have H3 := obs 3 (by decide) (by decide); rw [← H1,← H2,← H3] at ft
    have eq := first.symm.trans ft
    rw [← H1,← H2,← eq] at sc; rw [← eq] at rz H1
    exact ⟨eq,second.symm.trans sc,mul_left_cancel₀ gate.1.ne' (raw.symm.trans (H1.trans rz))⟩
  · intro k; simp only [allMove,zero_mul,sub_zero,one_mul,zero_add,mul_comm]

end MathlibExt.Probability.PartlySharedWalkGateInverse
