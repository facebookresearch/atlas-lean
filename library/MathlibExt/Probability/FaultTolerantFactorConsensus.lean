/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Sharp factor consensus under faulty interval reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45; §2.3.2, multiplicative approximation, pp. 27–29. Vadhan asks about
multiplicative approximation guarantees. The faulty-interval model and its sharp symmetric
multiplicative center are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FaultTolerantFactorConsensus
open Finset
variable {I : Type*} [Fintype I]

/-- **Feasibility by interval depth.** A real target is consistent with the
transcript if it lies in at least $k$ of the labelled closed intervals. The $k$ reports
need not be specified in advance and different targets can have different supporters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45; §2.3.2, multiplicative approximation, pp. 27–29. Vadhan asks for
multiplicative approximation with a success guarantee. Interval support models uncertainty about
which reports are reliable here. -/
noncomputable def fits (l u : I → ℝ) (k : ℕ) (z : ℝ) := k≤#{i | l i≤z ∧ z≤u i}

/-- **Sharp multiplicative consensus with potentially false reports.** For finitely many reports,
suppose all lower endpoints are positive and at least one target is covered by $k>0$ reports. There
is a smallest feasible target $a$ equal to a supplied lower endpoint and a largest one $b$ equal to
a supplied upper endpoint. For factor $t>0$ the estimates simultaneously covering every feasible
target are exactly $b/t\le c\le ta$. An estimate exists exactly when $t\ge\sqrt{b/a}$; at that least
factor its value is uniquely $a\sqrt{b/a}$. This uses only the attained extremes, not an assumption
that all values between them are feasible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45; §2.3.2, multiplicative approximation, pp. 27–29. Vadhan discusses
multiplicative approximation in Problem 2.11. The faulty-interval uncertainty model and its sharp
simultaneous factor guarantee are proved here. -/
theorem minimax (l u : I → ℝ) (pl : ∀ i, 0 < l i) (k : ℕ) (pk : 0 < k)
    (consistent : ∃ z, fits l u k z) :
    ∃ L H : I,let a := l L; let b := u H; let t0 := Real.sqrt (b/a)
      fits l u k a ∧ fits l u k b ∧ (∀ z,fits l u k z → a≤z ∧ z≤b) ∧
      (∀ c t : ℝ,0<t → ((∀ z,fits l u k z → c≤t*z ∧ z≤t*c) ↔ b/t≤c ∧ c≤t*a)) ∧
      (∀ t : ℝ,0<t → ((∃ c : ℝ,∀ z,fits l u k z → c≤t*z ∧ z≤t*c) ↔ t0≤t)) ∧
      (∀ c : ℝ,(∀ z,fits l u k z → c≤t0*z ∧ z≤t0*c) ↔ c=a*t0) := by
  classical
  let supporters := fun z ↦ univ.filter (fun i ↦ l i≤z ∧ z≤u i)
  have snap z (hz : fits l u k z) :
      (∃ i,fits l u k (l i) ∧ l i≤z) ∧ (∃ i,fits l u k (u i) ∧ z≤u i) := by
    have non : (supporters z).Nonempty := card_pos.mp (lt_of_lt_of_le pk hz)
    obtain ⟨a,ha,la⟩ := exists_max_image (supporters z) l non
    obtain ⟨b,hb,ub⟩ := exists_min_image (supporters z) u non
    have aZ := (mem_filter.mp ha).2.1; have bZ := (mem_filter.mp hb).2.2
    refine ⟨⟨a,?_,aZ⟩,⟨b,?_,bZ⟩⟩
    · apply le_trans hz (card_le_card ?_); intro i hi; have h := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,la i hi,aZ.trans h.2⟩
    · apply le_trans hz (card_le_card ?_); intro i hi; have h := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,h.1.trans bZ,ub i hi⟩
  let A := univ.filter fun i ↦ fits l u k (l i); let B := univ.filter fun i ↦ fits l u k (u i)
  obtain ⟨z,ok⟩ := consistent; obtain ⟨⟨a,fa,_⟩,⟨b,fb,_⟩⟩ := snap z ok
  obtain ⟨L,inL,least⟩ := exists_min_image A l ⟨a,mem_filter.mpr ⟨mem_univ _,fa⟩⟩
  obtain ⟨H,inH,most⟩ := exists_max_image B u ⟨b,mem_filter.mpr ⟨mem_univ _,fb⟩⟩
  have low := (mem_filter.mp inL).2; have high := (mem_filter.mp inH).2
  have bounds x (hx : fits l u k x) : l L≤x ∧ x≤u H := by
    obtain ⟨⟨i,li,le⟩,⟨j,uj,ge⟩⟩ := snap x hx
    exact ⟨(least i (mem_filter.mpr ⟨mem_univ _,li⟩)).trans le,
      ge.trans (most j (mem_filter.mpr ⟨mem_univ _,uj⟩))⟩
  refine ⟨L,H,?_⟩; intro a b t0
  have pa : 0<a := pl L; have pb : 0<b := pa.trans_le (bounds _ high).1
  have pt : 0<t0 := Real.sqrt_pos.mpr (div_pos pb pa)
  have sq : t0^2=b/a := Real.sq_sqrt (div_nonneg pb.le pa.le)
  have product : t0^2*a=b := (eq_div_iff pa.ne').mp sq
  let good := fun c t : ℝ ↦ ∀ z,fits l u k z → c≤t*z ∧ z≤t*c
  have cover c t (pos : 0<t) : good c t ↔ b/t≤c ∧ c≤t*a := by
    constructor
    · intro h; exact ⟨(div_le_iff₀ pos).mpr (by linarith [(h b high).2]),(h a low).1⟩
    · rintro ⟨bl,ca⟩ z hz; have bz := bounds z hz
      exact ⟨ca.trans (mul_le_mul_of_nonneg_left bz.1 pos.le),
        bz.2.trans (by linarith [(div_le_iff₀ pos).mp bl])⟩
  refine ⟨low,high,bounds,cover,?_,?_⟩
  · intro t pos; constructor
    · rintro ⟨c,h⟩; have z := cover c t pos |>.mp h
      have le := (div_le_iff₀ pos).mp (z.1.trans z.2)
      have sqle : t0^2≤t^2 := by
        apply le_of_mul_le_mul_right (a := a) <;> first | exact pa | nlinarith
      exact (sq_le_sq₀ pt.le pos.le).mp sqle
    · intro ge; refine ⟨t*a,(cover _ _ pos).mpr ⟨(div_le_iff₀ pos).mpr ?_,le_rfl⟩⟩
      have h := mul_le_mul_of_nonneg_right ((sq_le_sq₀ pt.le pos.le).mpr ge) pa.le; nlinarith
  · intro c; change good c t0 ↔ c=a*t0; rw [cover c t0 pt,div_le_iff₀ pt]; constructor
    · rintro ⟨bl,ca⟩; apply le_antisymm (by linarith); by_contra! bad
      nlinarith [mul_lt_mul_of_pos_right bad pt]
    · rintro rfl; constructor <;> nlinarith

end MathlibExt.Probability.FaultTolerantFactorConsensus
