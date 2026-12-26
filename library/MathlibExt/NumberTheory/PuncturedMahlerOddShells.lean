/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! # A punctured Mahler expansion with exact odd-shell growth -/

namespace MetaMathlibExt
open Filter Topology Finset PadicInt Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
private abbrev K := ℚ_[p]
private abbrev Z := ℤ_[p]
private noncomputable def t (r : ℕ) (x : ℤ_[p]) : ℚ_[p] :=
    (p:ℚ_[p])^(r/2)/(p:ℚ_[p])^r*Ring.choose (x:ℚ_[p]) (p^r-1)
private lemma prod (n : ℕ) (x : ℚ_[p]) : Ring.choose x n*(n.factorial:ℚ_[p])=∏ j∈range n,(x-j) := by
  rw [Ring.choose_eq_smul,smul_eq_mul,mul_comm,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
      n.factorial_ne_zero),one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right,smeval_mul,prod_range_succ,ih];simp [smeval_sub,smeval_X,
        smeval_natCast]
private lemma ch (n : ℕ) (x : ℤ_[p]) : ‖Ring.choose (x:ℚ_[p]) n‖≤1 := by
  have G := Ring.map_choose (algebraMap ℤ_[p] ℚ_[p]) x n
  change ((Ring.choose x n:ℤ_[p]):ℚ_[p])=Ring.choose (x:ℚ_[p]) n at G;rw [← G];exact norm_le_one _
private lemma ratio (r : ℕ)
    (x : ℤ_[p]) : ((x:ℚ_[p])+1)*t r x=(p:ℚ_[p])^(r/2)*Ring.choose ((x:ℚ_[p])+1) (p^r) := by
  have pp := hp.out.pos;let n := p^r-1;have N : n+1=p^r := Nat.sub_add_cancel
      (Nat.one_le_pow r p pp)
  have H := prod (p:=p) (n+1) ((x:ℚ_[p])+1);rw [prod_range_succ',Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one] at H
  simp only [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub,Nat.cast_zero,sub_zero] at H
  have E := prod (p:=p) n x;rw [← E] at H
  have P : ((p:ℚ_[p])^r)=(n:ℚ_[p])+1 := by exact_mod_cast N.symm
  have fac : (n.factorial:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  change _*((p:ℚ_[p])^(r/2)/(p:ℚ_[p])^r*Ring.choose (x:ℚ_[p]) n)=_
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hn0 : (n : ℚ_[p]) + 1 ≠ 0 := by
    rw [← P]
    exact pow_ne_zero r hp0
  have hchoose : Ring.choose ((x : ℚ_[p]) + 1) (n + 1) * ((n : ℚ_[p]) + 1) =
      ((x : ℚ_[p]) + 1) * Ring.choose (x : ℚ_[p]) n := by
    apply mul_right_cancel₀ fac
    calc
      _ = Ring.choose ((x : ℚ_[p]) + 1) (n + 1) * (((n : ℚ_[p]) + 1) * n.factorial) := by ring
      _ = Ring.choose (x : ℚ_[p]) n * n.factorial * ((x : ℚ_[p]) + 1) := H
      _ = _ := by ring
  rw [← N, P]
  calc
    _ = (p : ℚ_[p]) ^ (r / 2) *
        (((x : ℚ_[p]) + 1) * Ring.choose (x : ℚ_[p]) n / ((n : ℚ_[p]) + 1)) := by ring
    _ = _ := by rw [← hchoose, mul_div_cancel_right₀ _ hn0]
private lemma normP : ‖(p:ℚ_[p])‖=(p:ℝ)⁻¹ := by simpa only [one_div] using Padic.norm_p (p:=p)
private lemma inverseBound (r : ℕ) (x : ℤ_[p]) (X : (x : ℚ_[p]) + 1 ≠ 0) :
    ‖t r x‖≤(p:ℝ)⁻¹^(r/2)/‖(x:ℚ_[p])+1‖ := by
  have A := congrArg norm (ratio r x)
  rw [norm_mul,norm_mul,norm_pow,normP] at A
  have B : ‖Ring.choose ((x:ℚ_[p])+1) (p^r)‖≤1 := by
    simpa only [PadicInt.coe_add,PadicInt.coe_one] using ch (p:=p) (p^r) (x+1)
  apply (le_div_iff₀ (norm_pos_iff.mpr X)).mpr
  rw [mul_comm,A]; exact mul_le_of_le_one_right (by positivity) B
private lemma geom : Summable (fun n : ℕ ↦ (p:ℝ)⁻¹^(n/2)) := by
  have pp : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have H := summable_geometric_of_lt_one (by positivity : (0:ℝ)≤(p:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ pp)
  have A : Summable (fun n : ℕ ↦ (p:ℝ)⁻¹^((2*n)/2)) := by simpa using H
  have B : Summable (fun n : ℕ ↦ (p:ℝ)⁻¹^((2*n+1)/2)) := by
    simpa [show ∀ n : ℕ,(2*n+1)/2=n by intro n;omega] using H
  exact (Summable.even_add_odd A B)
private lemma summ (x : ℤ_[p]) (X : (x : ℚ_[p]) + 1 ≠ 0) : Summable (t · x) := by
  apply Summable.of_norm;exact (geom.div_const _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
      inverseBound n x X)
private lemma nchoose (k : ℕ) (x : ℤ_[p]) (X : ‖(x : ℚ_[p]) + 1‖ < (p : ℝ) ^ (-(k : ℤ) + 1)) :
    ‖Ring.choose (x:ℚ_[p]) (p^k-1)‖=1 := by
  let n := p^k-1; let z : ℚ_[p] := x
  have E := congrArg norm (prod n z);rw [norm_mul,norm_prod] at E
  have H (j : ℕ) (J : j∈range n) : ‖z-(j:ℚ_[p])‖=‖((j+1:ℕ):ℚ_[p])‖ := by
    have NN : j+1<p^k := by change j∈range (p^k-1) at J; rw [mem_range] at J;omega
    have L := Nat.log_lt_of_lt_pow (by omega : j+1≠0) NN
    have v := multiplicity_le_nat_log (p:=p) (j+1)
    have S : ‖z+1‖<‖((j+1:ℕ):ℚ_[p])‖ := by
      apply X.trans_le
      rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by omega : j+1≠0)),
          Padic.valuation_natCast];apply zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le)
      simpa only [Nat.succ_eq_add_one] using (show -(k:ℤ)+1≤ -(multiplicity p (j+1):ℤ) by omega)
    rw [show z-(j:ℚ_[p])=(z+1)+ -((j+1:ℕ):ℚ_[p]) by push_cast;ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact S.ne),norm_neg,
        max_eq_right S.le]
  rw [prod_congr rfl H] at E
  have fac (l : ℕ) : (∏ j∈range l, ‖((j+1:ℕ):ℚ_[p])‖)=‖(l.factorial:ℚ_[p])‖ := by
    induction l with | zero => simp | succ l ih => rw [prod_range_succ,ih,Nat.factorial_succ,
        Nat.cast_mul,norm_mul,mul_comm]
  rw [fac] at E
  exact (mul_left_inj' (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero))).mp
      (E.trans (one_mul _).symm)
private lemma shell (m : ℕ) (x : ℤ_[p]) (X : ‖(x : ℚ_[p]) + 1‖ = (p : ℝ) ^ (-(2 * (m : ℤ) + 1))) :
    ‖∑' r : ℕ,t r x‖=(p:ℝ)^(m+1) ∧ ‖t (2*m+1) x‖=(p:ℝ)^(m+1) ∧ ∀ r≠2*m+1, ‖t r x‖≤(p:ℝ)^m := by
  have pp : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have pp0 : (0:ℝ)<p := by linarith
  have ne : (x:ℚ_[p])+1≠0 := norm_ne_zero_iff.mp (X.trans_ne (zpow_ne_zero _ pp0.ne'))
  have bound (r : ℕ) : ‖t r x‖=(p:ℝ)^((r:ℤ)-(r/2:ℕ))*‖Ring.choose (x:ℚ_[p]) (p^r-1)‖ := by
    rw [t,norm_mul,norm_div,norm_pow,norm_pow,normP,inv_pow,inv_pow,inv_div_inv,← zpow_natCast,
        ← zpow_natCast,← zpow_sub₀ pp0.ne']
  have full : ‖t (2*m+1) x‖=(p:ℝ)^(m+1) := by
    rw [bound,nchoose (2*m+1) x (by rw [X];apply zpow_lt_zpow_right₀ pp;push_cast;omega),mul_one,
        ← zpow_natCast]
    congr 1;push_cast;omega
  have other (r : ℕ) (h : r≠2*m+1) : ‖t r x‖≤(p:ℝ)^m := by
    rcases lt_or_gt_of_ne h with h|h
    · rw [bound];apply (mul_le_of_le_one_right (by positivity) (ch _ x)).trans
      rw [← zpow_natCast];apply zpow_le_zpow_right₀ pp.le;omega
    · apply (inverseBound r x ne).trans;rw [X,inv_pow,← zpow_natCast,zpow_neg,div_inv_eq_mul,
        ← zpow_neg,← zpow_add₀ pp0.ne',← zpow_natCast];apply zpow_le_zpow_right₀ pp.le;omega
  let f := fun r : ℕ ↦ if r=2*m+1 then 0 else t r x
  have rem : ‖∑' r : ℕ,f r‖≤(p:ℝ)^m := by
    apply (IsUltrametricDist.norm_tsum_le _).trans;apply ciSup_le
    intro r;dsimp only [f];split_ifs with e
    · simp
    · exact other _ e
  have L : ‖∑' r : ℕ,f r‖<‖t (2*m+1) x‖ := by
    rw [full];exact rem.trans_lt (pow_lt_pow_right₀ pp (by omega))
  refine ⟨?_,full,other⟩
  rw [(summ x ne).tsum_eq_add_tsum_ite (2*m+1),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm L.ne',max_eq_left L.le,full]
private lemma negOne (r : ℕ) : ‖t (p:=p) r (-1)‖=(p:ℝ)^(r-r/2) := by
  have H (n : ℕ) : ‖Ring.choose (-1:ℚ_[p]) n‖=1 := by
    rw [Ring.choose_neg,show (1:ℚ_[p])+n-1=n by ring,Ring.choose_natCast,Nat.choose_self,
        Nat.cast_one]
    rw [Units.smul_def,Int.coe_negOnePow_natCast,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,
        Int.cast_one,mul_one,norm_pow];simp
  simp only [t,PadicInt.coe_neg,PadicInt.coe_one,norm_mul,norm_div,norm_pow,normP,H,mul_one,
      inv_pow,inv_div_inv];exact (pow_sub₀ (p:ℝ) (by exact_mod_cast hp.out.ne_zero)
      (by omega : r/2≤r)).symm

/-- **Odd-shell norms for the punctured Mahler expansion at minus one.**
With $a_r=p^{\lfloor r/2\rfloor}$, consider the terms $(a_r/p^r){x\choose p^r-1}$.
Their series converges uniformly where $|x+1|$ is bounded below, but diverges at $-1$.
If $v_p(x+1)=2m+1$, the term at $r=2m+1$ alone has norm $p^{m+1}$, while all others
have norm at most $p^m$; in particular the sum is unbounded near $-1$.

Source: K. Conrad, [*Mahler expansions*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mahlerexpansions.pdf),
Remark 3.1, p. 8, for the punctured series. The exact norms and shell witnesses are derived here. -/
public theorem odd_shell_norms_for_the_punctured_mahler_expansion_at_minus_one (p : ℕ)
    [Fact p.Prime] :
    let T (r : ℕ) (x : ℤ_[p]) := (p:ℚ_[p])^(r/2)/(p:ℚ_[p])^r*Ring.choose (x:ℚ_[p]) (p^r-1)
    (∀ x, Summable (T · x) ↔ x≠ -1) ∧
      (∀ δ : ℝ, 0<δ → TendstoUniformlyOn (fun n x ↦ ∑ r∈range n,T r x) (fun x ↦ ∑' r,T r x)
        atTop {x | δ≤‖(x:ℚ_[p])+1‖}) ∧
      (∀ (m : ℕ) (x : ℤ_[p]), ‖(x:ℚ_[p])+1‖=(p:ℝ)^(-(2*(m:ℤ)+1)) →
        ‖∑' r,T r x‖=(p:ℝ)^(m+1) ∧ ‖T (2*m+1) x‖=(p:ℝ)^(m+1) ∧ ∀ r≠2*m+1, ‖T r x‖≤(p:ℝ)^m) ∧
      ∀ m : ℕ, let x : ℤ_[p] := (p:ℤ_[p])^(2*m+1)-1; ‖∑' r,T r x‖=(p:ℝ)^(m+1) := by
  intro T; have pp : (1:ℝ)<p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  refine ⟨?_,?_,shell,?_⟩
  · intro x;constructor
    · rintro H rfl;have J := H.tendsto_atTop_zero.norm;rw [norm_zero] at J
      have e := (tendsto_order.mp J).2 1 zero_lt_one;obtain ⟨n,N⟩ := eventually_atTop.mp e
      have L := N n le_rfl;change ‖t (p:=p) n (-1)‖<1 at L
      rw [negOne] at L;exact (one_le_pow₀ pp.le).not_gt L
    · intro h;apply summ;intro X;apply h;apply PadicInt.coe_inj.mp
      change (x:ℚ_[p])= -1;linear_combination X
  · intro δ D;apply tendstoUniformlyOn_tsum_nat ((geom (p:=p)).div_const δ);intro n x H
    change δ≤‖(x:ℚ_[p])+1‖ at H;have ne := norm_pos_iff.mp
        (D.trans_le H);exact (inverseBound n x ne).trans (div_le_div_of_nonneg_left
        (by positivity) D H)
  · intro m;apply (shell (p:=p) m _ ?_).1;push_cast;rw [sub_add_cancel,norm_pow,normP,inv_pow,
      zpow_neg,← zpow_natCast];push_cast;ring_nf

end MetaMathlibExt
