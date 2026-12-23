/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Two largest reserves coincide on the optimal ladder for three partially shared bursts.**
Divide $6m$ reserve units, $m\ge1$, among three queues. A queue with $k$ units overflows
with probability $q^k$, $0<q<1$. With independent probability $0\le r<1$ all three face
the same geometric burst, otherwise their bursts are independent. Minimize the probability
that at least two queues overflow. In sorted order every optimal split is $(6m-2j,j,j)$
with $2m\le j\le3m$. Put $h_i=2q^{6m-2i-1}-(1+q)q^i$ for $2m\le i<3m$. The split at
$j$ is optimal exactly when $r/(1-r)$ is at least $h_{j-1}$ if $j>2m$, and at most $h_j$
if $j<3m$. The thresholds are strictly increasing, so a tie can involve only neighbors.
The regression counts independent and common burst outcomes at two different mixture odds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite-coordinate trials.
The optimal sorted reserves and the shared-burst threshold ladder are derived here. -/
theorem shared_burst_reserve_ladder (m : ℕ) (pm : 0 < m) (q r : ℝ) (pq : 0 < q) (cap : q < 1)
    (pr : 0 ≤ r) (notFull : r < 1) :
    let N := 6*m
    let ok := fun a b c : ℕ => a≤b ∧ b≤c ∧ a+b+c=N
    let bill := fun a b c : ℕ => (1-r)*(q^(a+b)+q^(a+c)+q^(b+c)-2*q^N)+r*q^b
    let h := fun j => 2*q^(N-2*j-1)-(1+q)*q^j
    StrictMonoOn h (Finset.Ico (2*m) (3*m) : Finset ℕ) ∧
      ∀ a b c,ok a b c → ((∀ x y z,ok x y z → bill a b c≤bill x y z) ↔
        b=c ∧ (2*m<b → h (b-1)≤r/(1-r)) ∧ (b<3*m → r/(1-r)≤h b)) := by
  intro N ok bill h
  let val := fun j => bill (N-2*j) j j
  have p j := pow_pos pq j; have one := sub_pos.mpr cap; have fresh := sub_pos.mpr notFull
  have grow {i j : ℕ} (il : 2*m ≤ i) (lt : i < j) (jh : j<3*m) : h i < h j := by
    have x := pow_lt_pow_right_of_lt_one₀ pq cap (show N-2*j-1<N-2*i-1 by dsimp only [N]; omega)
    have y := pow_lt_pow_right_of_lt_one₀ pq cap lt
    dsimp only [h]; linarith only [x,mul_pos (add_pos zero_lt_one pq) (sub_pos.mpr y)]
  have repair a b c (good : ok a b c) (ne : b≠c) :
      ∃ A B C,ok A B C ∧ C<c ∧ bill A B C<bill a b c := by
    obtain ⟨ab,bc,tot⟩ := good; let z := c-1
    have cz : c=z+1 := by dsimp only [z]; omega
    have drop k : q^(k+c)=q^(k+z)*q := by rw [cz,←add_assoc,pow_succ]
    by_cases far : b < z
    · refine ⟨a,b+1,z,⟨by omega,by omega,by omega⟩,by omega,?_⟩
      have e : b+1+z=b+c := by omega
      have d := pow_lt_pow_right_of_lt_one₀ pq cap (show a+b<a+z by omega)
      dsimp only [bill]; rw [e,drop a,←add_assoc a b 1,pow_succ,pow_succ]
      nlinarith only [mul_pos (mul_pos fresh one) (sub_pos.mpr d),
        mul_nonneg pr (mul_pos one (p b)).le]
    · have bz : b=z := by omega
      have l : a<b := by dsimp only [N] at tot; omega
      refine ⟨a+1,b,z,⟨by omega,by omega,by omega⟩,by omega,?_⟩
      have e : a+1+z=a+c := by omega
      have d := pow_lt_pow_right_of_lt_one₀ pq cap (show a+b<b+z by omega)
      dsimp only [bill]; rw [e,drop b,show a+1+b=(a+b)+1 by omega,pow_succ]
      nlinarith only [mul_pos (mul_pos fresh one) (sub_pos.mpr d)]
  have dom c : ∀ a b,ok a b c → ∃ j,2*m≤j ∧ j≤3*m ∧ val j≤bill a b c := by
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro a b good; by_cases eq : b=c
      · subst c; obtain ⟨ab,_,t⟩ := good
        refine ⟨b,by dsimp only [N] at t; omega,by dsimp only [N] at t; omega,?_⟩
        dsimp only [val]; rw [show N-2*b=a by omega]
      · obtain ⟨A,B,C,ok,lt,s⟩ := repair a b c good eq
        obtain ⟨j,l,u,d⟩ := ih C lt A B ok; exact ⟨j,l,u,d.trans s.le⟩
  have shape j (l : 2*m≤j) (u : j≤3*m) : ok (N-2*j) j j := by dsimp only [ok,N]; omega
  have cost j (u : j≤3*m) : val j=(1-r)*(2*q^(N-j)+q^(2*j)-2*q^N)+r*q^j := by
    dsimp only [val,bill]; rw [show N-2*j+j=N-j by dsimp only [N]; omega,two_mul j]; ring
  let t := r/(1-r); have T : t*(1-r)=r := div_mul_cancel₀ _ fresh.ne'
  have inc j (u : j<3*m) : val (j+1)-val j=(1-q)*q^j*(1-r)*(h j-t) := by
    rw [cost _ (by omega),cost _ (by omega)]; dsimp only [h]
    have e : N-j=(N-2*j-1)+j+1 := by dsimp only [N]; omega
    have d : N-(j+1)=(N-2*j-1)+j := by dsimp only [N]; omega
    rw [e,d,pow_succ,pow_add,show 2*(j+1)=2*j+2 by omega,pow_add,pow_two,pow_succ,
      show q^(2*j)=q^j*q^j by rw [two_mul,pow_add]]
    linear_combination ((1-q)*q^j)*T
  have left j (u : j<3*m) : val j≤val (j+1) ↔ t≤h j := by
    rw [←sub_nonneg,inc _ u,mul_nonneg_iff_of_pos_left (mul_pos (mul_pos one (p j)) fresh),
      sub_nonneg]
  have right j (u : j<3*m) : val (j+1)≤val j ↔ h j≤t := by
    rw [←sub_nonpos,inc _ u]; constructor
    · intro e; apply le_of_not_gt; intro z
      exact (mul_pos (mul_pos (mul_pos one (p j)) fresh) (sub_pos.mpr z)).not_ge e
    · exact fun e => mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos one (p j)) fresh).le
        (sub_nonpos.mpr e)
  refine ⟨fun i hi j hj lt => grow (Finset.mem_Ico.mp hi).1 lt (Finset.mem_Ico.mp hj).2,?_⟩
  intro a b c good; constructor
  · intro best; by_cases bc : b=c
    · subst c; obtain ⟨ab,_,sum⟩ := good; have lb : 2*m ≤ b := by dsimp only [N] at sum; omega
      have ub : b≤3*m := by dsimp only [N] at sum; omega
      have e : bill a b b=val b := by dsimp only [val]; rw [show N-2*b=a by omega]
      have all j (l : 2*m≤j) (u : j≤3*m) : val b≤val j := e ▸ best _ _ _ (shape j l u)
      refine ⟨rfl,?_,?_⟩
      · intro gt; apply (right (b-1) (by omega)).mp; rw [Nat.sub_add_cancel (by omega : 1≤b)]
        exact all _ (by omega) (by omega)
      · intro lt; exact (left _ lt).mp (all _ (by omega) (by omega))
    · obtain ⟨x,y,z,g,_,lt⟩ := repair _ _ _ good bc; exact False.elim (lt.not_ge (best _ _ _ g))
  · rintro ⟨rfl,L,R⟩ x y z valid; obtain ⟨j,jl,ju,d⟩ := dom z x y valid
    obtain ⟨ab,_,sum⟩ := good; have lb : 2*m ≤ b := by dsimp only [N] at sum; omega
    have ub : b≤3*m := by dsimp only [N] at sum; omega
    have zero : a=N-2*b := by omega
    rw [zero]; change val b≤bill x y z; apply le_trans _ d; clear d
    rcases le_total b j with le|le
    · induction j,le using Nat.le_induction with
      | base => exact le_rfl
      | succ i bi ih =>
        have ib : h b≤h i := by
          rcases bi.eq_or_lt with rfl|lt; · rfl
          exact (grow lb lt (by omega)).le
        exact (ih (by omega) (by omega)).trans ((left i (by omega)).mpr ((R (by omega)).trans ib))
    · have lower i j (ij : i≤j) (il : 2*m ≤ i) (jb : j≤b) : val j≤val i := by
        induction j,ij using Nat.le_induction with
        | base => exact le_rfl
        | succ n inn ih =>
          have h : h n≤h (b-1) := by
            rcases (show n≤b-1 by omega).eq_or_lt with e|lt; · rw [e]
            exact (grow (by omega) lt (by omega)).le
          exact ((right n (by omega)).mpr (h.trans (L (by omega)))).trans (ih (by omega))
      exact lower j b le jl le_rfl

end MathlibExt.Probability
