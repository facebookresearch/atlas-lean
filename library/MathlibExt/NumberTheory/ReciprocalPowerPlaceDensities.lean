/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Multiplicity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic

/-! # Local limits and the distribution of denominators of reciprocal power sequences -/

namespace MetaMathlibExt
open Filter Topology Finset
private def count (P : ℕ → Prop) [DecidablePred P] (n : ℕ) := ((range n).filter P).card
private lemma density (m r : ℕ) (M : 0 < m) (R : r < m) :
    Tendsto (fun n : ℕ ↦ (count (fun k ↦ k%m=r) n:ℝ)/n) atTop (𝓝 (1/(m:ℝ))) := by
  let C := count (fun k ↦ k%m=r)
  have block (j : ℕ) : C (j*m)=j := by
    have E : ((range (j*m)).filter (fun k ↦ k%m=r))=(range j).image (fun i ↦ i*m+r) := by
      ext n; simp only [mem_filter,mem_range,mem_image];constructor
      · rintro ⟨h,T⟩;exact ⟨n/m,(Nat.div_lt_iff_lt_mul M).mpr h,by rw [← T,Nat.div_add_mod' ..]⟩
      · rintro ⟨i,I,rfl⟩
        have T := Nat.mul_le_mul_right m (Nat.succ_le_of_lt I);rw [Nat.succ_mul] at T
        exact ⟨by omega,by simp [Nat.mod_eq_of_lt R]⟩
    change ((range (j*m)).filter _).card=_;rw [E,card_image_of_injective _ (fun i j e ↦
        Nat.eq_of_mul_eq_mul_right M (Nat.add_right_cancel e)),card_range]
  have mono : Monotone C := fun a b h ↦
      card_le_card (filter_subset_filter _ (range_subset_range.mpr h))
  have bounds (n : ℕ) : (C n:ℝ)*m≤n+m ∧ n≤(C n:ℝ)*m+m := by
    have L := mono (Nat.div_mul_le_self n m)
    have HI : n≤(n/m+1)*m := by
      rw [Nat.add_one_mul]; have := Nat.mod_lt n M;have := Nat.div_add_mod' n m;omega
    have T := mono HI
    rw [block] at L T;have U := Nat.mul_le_mul_right m L;have V := Nat.mul_le_mul_right m T
    rw [Nat.add_one_mul] at V
    have diff := Nat.mod_lt n M;have sum := Nat.div_add_mod' n m;constructor <;> exact_mod_cast
        (by omega : _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr;apply squeeze_zero' (g:=fun n : ℕ ↦ 1/(n:ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn;rw [Real.norm_eq_abs];have ⟨L,U⟩ := bounds n
    change |(C n:ℝ)/n-1/m|≤1/(n:ℝ);rw [abs_le]; constructor <;> field_simp <;> linarith
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
private abbrev reci {K : Type*} [Field K] (a n : ℕ) : K := (1+(a:K)^n)⁻¹
private lemma realLim (a : ℕ) (A : 2 ≤ a) : Tendsto (reci (K:=ℝ) a) atTop (𝓝 0) := by
  apply Filter.Tendsto.inv_tendsto_atTop
  exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop_atTop_of_one_lt
    (by exact_mod_cast (show 1<a by omega)))
private lemma localLim (p a : ℕ) [hp : Fact p.Prime] (A : 2 ≤ a) :
    (p∣a → Tendsto (reci (K:=ℚ_[p]) a) atTop (𝓝 1) ∧ ∀ n : ℕ,0<n →
        (reci (K:=ℚ_[p]) a n-1).valuation=n*multiplicity p a) ∧
    (¬p∣a → ¬CauchySeq (reci (K:=ℚ_[p]) a)) := by
  have nz (n : ℕ) : (1+(a:ℚ_[p])^n)≠0 := by exact_mod_cast (by omega : 1+a^n≠0)
  have U : 0<‖(a:ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega : a≠0))
  have hn : ‖(a:ℚ_[p])‖≤1 := by exact_mod_cast Padic.norm_int_le_one (p:=p) (a:ℤ)
  have le (n : ℕ) : ‖1+(a:ℚ_[p])^n‖≤1 := by
    apply (Padic.nonarchimedean ..).trans;rw [norm_one,norm_pow]
    exact max_le le_rfl (pow_le_one₀ U.le hn)
  constructor
  · intro D
    have sm : ‖(a:ℚ_[p])‖<1 := lt_of_le_of_ne hn (fun E ↦ hp.out.coprime_iff_not_dvd.mp
        (Padic.norm_natCast_eq_one_iff.mp E) D)
    have T := tendsto_pow_atTop_nhds_zero_of_norm_lt_one sm
    have L := (tendsto_const_nhds.add T).inv₀ (by norm_num : (1:ℚ_[p])+0≠0)
    refine ⟨by simpa [reci] using L,?_⟩;intro n N
    have B : ‖1+(a:ℚ_[p])^n‖=1 := by
      have l : ‖(a:ℚ_[p])^n‖<‖(1:ℚ_[p])‖ := by
        rw [norm_one,norm_pow];exact pow_lt_one₀ U.le sm N.ne'
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne',max_eq_left l.le,norm_one]
    have E : reci (K:=ℚ_[p]) a n-1= -(a:ℚ_[p])^n/(1+(a:ℚ_[p])^n) := by
      dsimp [reci];field_simp [nz];ring
    have H := congrArg norm E;rw [norm_div,norm_neg,norm_pow,B,div_one] at H
    have ne : reci (K:=ℚ_[p]) a n-1≠0 := norm_ne_zero_iff.mp (H.trans_ne (pow_ne_zero n U.ne'))
    rw [Padic.norm_eq_zpow_neg_valuation ne,Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr
        (by omega : a≠0)),Padic.valuation_natCast,← zpow_natCast _ n,← zpow_mul] at H
    have e := (zpow_right_strictMono₀
        (by exact_mod_cast hp.out.one_lt : (1:ℝ)<p)).injective H;linarith
  · intro D C;have unit := Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr D)
    have diff (n : ℕ) :
        reci (K:=ℚ_[p]) a (n+1)-reci a n=(a:ℚ_[p])^n*(1-a)/((1+a^(n+1))*(1+a^n)) := by
      dsimp [reci];field_simp [nz];ring
    have L (n : ℕ) : ‖(1:ℚ_[p])-a‖≤‖reci (K:=ℚ_[p]) a (n+1)-reci a n‖ := by
      rw [diff,norm_div,norm_mul,norm_pow,unit,one_pow,one_mul,norm_mul,
          le_div_iff₀ (mul_pos (norm_pos_iff.mpr (nz _)) (norm_pos_iff.mpr
          (nz _)))];exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_mul (le _) (le _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have pos : 0<‖(1:ℚ_[p])-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast
        (show 1≠a by omega)))
    obtain ⟨k,H⟩ := Metric.cauchySeq_iff.mp C _ pos
    exact (L k).not_gt (by simpa only [dist_eq_norm] using H (k+1) (by omega) k le_rfl)
private lemma half {p a : ℕ} [hp : Fact p.Prime] (P : Odd p) (U : a.Coprime p) :
    let u := ZMod.unitOfCoprime a U; let d := orderOf u
    ∀ n : ℕ, p∣1+a^n ↔ Even d ∧ ∃ l : ℕ,n=d/2*(2*l+1) := by
  intro u d;have dp : 0<d := orderOf_pos _
  have non : (1:ZMod p)≠ -1 := by
    intro H;have zero : ((2:ℕ):ZMod p)=0 := by norm_num;linear_combination H
    have D := (ZMod.natCast_eq_zero_iff ..).mp zero;have pp := hp.out.two_le;have hl :=
        Nat.le_of_dvd (by decide : 0<2) D;obtain ⟨s,S⟩ := P;omega
  have Z (n : ℕ) : p∣1+a^n ↔ (u^n).val= -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    change 1+(a:ZMod p)^n=0 ↔ (a:ZMod p)^n= -1;constructor <;> intro h <;> linear_combination h
  have unit (n : ℕ) : d∣n ↔ (u^n).val=1 := by rw [orderOf_dvd_iff_pow_eq_one,Units.ext_iff];rfl
  intro n;rw [Z];constructor
  · intro N;have ds : d∣n*2 := (unit _).mpr (by rw [pow_mul,Units.val_pow_eq_pow_val,N];norm_num)
    have nd : ¬d∣n := fun e ↦ non (((unit _).mp e).symm.trans N)
    have ev : Even d := by
      by_contra h;have cop := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp
          h);exact nd (cop.dvd_of_dvd_mul_right ds)
    obtain ⟨j,J⟩ := ev; have hj : 0<j := by omega
    have hn : j∣n := by obtain ⟨k,K⟩ := ds;exact ⟨k,by rw [J] at K;nlinarith only [K]⟩
    obtain ⟨m,M⟩ := hn
    have mo : Odd m := by
      by_contra H;obtain ⟨k,K⟩ := Nat.not_odd_iff_even.mp H;apply nd;exact ⟨k,by rw [M,J,K];ring⟩
    obtain ⟨k,K⟩ := mo;exact ⟨⟨j,J⟩,k,by rw [show d/2=j by omega,M,K]⟩
  · rintro ⟨⟨j,J⟩,k,h⟩;have dj : j=d/2 := by omega
    have eq : (u^j).val^2=1 := by
      rw [← Units.val_pow_eq_pow_val,← pow_mul];apply (unit _).mp;rw [show j*2=d by omega]
    have minus := (sq_eq_one_iff.mp eq).resolve_left (fun T ↦ (Nat.not_dvd_of_pos_of_lt
        (by omega : 0<j) (by omega : j<d)) ((unit _).mpr T))
    rw [h,← dj,pow_mul,Units.val_pow_eq_pow_val,minus];exact (show Odd (2*k+1) from ⟨k,
        rfl⟩).neg_one_pow
private lemma progression {p a k : ℕ} [hp : Fact p.Prime] (P : Odd p) (U : a.Coprime p)
    (K : 0 < k) (n : ℕ) :
    let d := orderOf (ZMod.unitOfCoprime a U)
    let h := d/2
    let c := multiplicity p (1+a^h);let L := h*p^(k-c)
    p^k∣1+a^n ↔ Even d ∧ ∃ j : ℕ, n=L*(2*j+1) := by
  intro d h c L; have D := half P U; have hd : 0<d := orderOf_pos _
  by_cases ev : Even d
  · have jpos : 0<h := by obtain ⟨i,I⟩ := ev;dsimp only [h];omega
    have dh : p∣1+a^h := (D h).mpr ⟨ev,0,by simp [h,d]⟩
    have add (b : ℕ) (o : Odd b) : p^k∣1+a^(h*b) ↔ p^(k-c)∣b := by
      have nz := o.pos.ne';have L := Nat.multiplicity_pow_add_pow (x:=a^h) (y:=1) P
          (by simpa [add_comm] using dh) (fun H ↦ hp.out.coprime_iff_not_dvd.mp
          U.symm (hp.out.dvd_of_dvd_pow H)) o
      simp only [one_pow,add_comm _ 1] at L; rw [← pow_mul] at L
      rw [multiplicity_dvd_iff_le (by omega : 1+a^(h*b)≠0),L,multiplicity_dvd_iff_le nz]
      dsimp [c];omega
    have oddp : Odd (p^(k-c)) := P.pow
    constructor
    · intro T;have pn := (dvd_pow_self p K.ne').trans T;obtain ⟨_,j,N⟩ := (D n).mp pn
      have F : p^(k-c)∣2*j+1 := (add _ ⟨j,rfl⟩).mp (N ▸ T);obtain ⟨z,Z⟩ := F
      have o : Odd z := ((Nat.odd_mul.mp (Z ▸ (show Odd (2*j+1) from ⟨j,rfl⟩)))).2
      obtain ⟨b,B⟩ := o;exact ⟨ev,b,by rw [N,Z,B]; dsimp only [d,h,L];ring⟩
    · rintro ⟨_,j,J⟩;have E : n=h*(p^(k-c)*(2*j+1)) := by rw [J];dsimp [L];ring
      rw [E];apply (add _ (oddp.mul (show Odd (2*j+1) from ⟨j,rfl⟩))).mpr; exact dvd_mul_right ..
  · exact iff_of_false (fun T ↦ ev ((D n).mp ((dvd_pow_self p K.ne').trans T)).1) (fun T ↦ ev T.1)
private lemma offset (L n : ℕ) (P : 0 < L) : (∃ j : ℕ,n = L * (2 * j + 1)) ↔ n%(2 * L) = L := by
  constructor
  · rintro ⟨j,rfl⟩;rw [show L*(2*j+1)=j*(2*L)+L by ring,Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  · intro E;refine ⟨n/(2*L),?_⟩;have H := Nat.div_add_mod' n (2*L);rw [E] at H;linear_combination -H
private lemma twoOdd {a n : ℕ} (A : Odd a)
    (N : Odd n) : multiplicity 2 (a^n+1)=multiplicity 2 (a+1) := by
  obtain ⟨j,J⟩ := N;let f : ℕ → ℤ := fun t ↦ (a:ℤ)^(2*t+1)+1
  have step (t : ℕ) : f (t+1)=(a:ℤ)^2*f t+(1-(a:ℤ))*(a+1) := by
    dsimp only [f];rw [show 2*(t+1)+1=2+(2*t+1) by omega,pow_add];ring
  have F (t : ℕ) : ∃ z : ℤ, f t=((a:ℤ)+1)*z ∧ Odd z := by
    induction t with
    | zero => exact ⟨1,by simp [f],by decide⟩
    | succ t ih =>
      obtain ⟨z,Z,T⟩ := ih;refine ⟨a^2*z+1-a,by rw [step,Z];ring,?_⟩;have oa : Odd (a:ℤ) :=
          by exact_mod_cast A
      exact ((oa.pow.mul T).add_even (by obtain ⟨b,B⟩ := oa;exact ⟨-b,
          by omega⟩ : Even (1-(a:ℤ)))) |> (by simpa [add_sub_assoc] using ·)
  obtain ⟨z,Z,⟨u,U⟩⟩ := F j;have E : ((a^n+1:ℕ):ℤ)=((a+1:ℕ):ℤ)*z := by rw [J];push_cast;exact Z
  have T := congrArg (padicValInt 2) E;rw [padicValInt.mul (by positivity) (by omega),
      padicValInt.eq_zero_of_not_dvd (by omega : ¬(2:ℤ)∣z),add_zero,padicValInt.of_nat,
      padicValInt.of_nat] at T;exact T
private lemma shiftOffset (L n : ℕ) (P : 0 < L) : (∃ j : ℕ,n + 1 = L * (2 * j + 1)) ↔ n%(2 * L) =
    L - 1 := by
  constructor
  · rintro ⟨j,J⟩
    have E : n=j*(2*L)+(L-1) := by have := Nat.sub_add_cancel P; nlinarith only [J,this]
    rw [E,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  · intro e;obtain ⟨j,J⟩ : ∃ j,n=j*(2*L)+(L-1) := ⟨n/(2*L),by simpa [e] using
      (Nat.div_add_mod' n (2*L)).symm⟩;refine ⟨j,?_⟩;rw [J]
    have T := Nat.sub_add_cancel P
    nlinarith only [T]
private lemma evenCase (a n : ℕ) (A : Odd a) (N : Even n) : ¬4∣1+a^n := by
  obtain ⟨j,J⟩ := N;obtain ⟨t,T⟩ := A
  have Z : (a^2:ℕ) ≡ 1 [MOD 4] := by
    apply (Nat.modEq_iff_dvd).mpr;push_cast;rw [T];push_cast;refine ⟨-((t:ℤ)^2+t),?_⟩;ring
  have E := Nat.ModEq.pow j Z;rw [one_pow,← pow_mul,
      show 2*j=n by omega] at E;change a^n%4=1 at E;omega
private lemma limits (a p k : ℕ) (_A : 2 ≤ a) [hp : Fact p.Prime] (K : 0 < k) :
    let f (n : ℕ) := p^k∣1+a^(n+1)
    let ρ : ℝ := if D : p∣a then 0 else if p=2 then
      (if k=1 then 1 else if k≤multiplicity 2 (a+1) then 1/2 else 0)
      else let d := orderOf (ZMod.unitOfCoprime a ((hp.out.coprime_iff_not_dvd.mpr D).symm))
           if Even d then 1/((d:ℝ)*p^(k-multiplicity p (1+a^(d/2)))) else 0
    Tendsto (fun n : ℕ ↦ (count f n:ℝ)/n) atTop (𝓝 ρ) := by
  intro f ρ;have zero (H : ∀ n,¬f n) : Tendsto (fun n : ℕ ↦ (count f n:ℝ)/n) atTop (𝓝 0) :=
      by simp [count,H]
  by_cases D : p∣a
  · have ρ0 : ρ=0 := by simp [ρ,D]
    rw [ρ0];apply zero;intro n h;have pn := (dvd_pow_self p K.ne').trans h;have H := dvd_pow D
        (by omega : n+1≠0);exact hp.out.not_dvd_one ((Nat.dvd_add_left H).mp pn)
  have U := (hp.out.coprime_iff_not_dvd.mpr D).symm
  by_cases eq : p=2
  · subst p;have A' : Odd a := Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using D)
    by_cases k1 : k=1
    · subst k
      have T (n : ℕ) : f n := by
        change 2^1∣1+a^(n+1);rw [pow_one];obtain ⟨j,J⟩ := (A'.pow : Odd (a^(n+1)));omega
      have C (n : ℕ) : count f n=n := by simp [count,T]
      simp only [C]; have R : ρ=1 := by simp [ρ,D]
      rw [R];apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn;simp [Nat.ne_of_gt hn]
    have odd (n : ℕ) (N : Odd (n+1)) : f n ↔ k≤multiplicity 2 (a+1) := by
      change 2^k∣1+a^(n+1) ↔ _;rw [add_comm,multiplicity_dvd_iff_le (by omega : a^(n+1)+1≠0),
          twoOdd A' N]
    have even (n : ℕ) (N : Even (n+1)) : ¬f n := fun h ↦ evenCase a _ A' N ((pow_dvd_pow 2
        (by omega : 2≤k)).trans h)
    by_cases v : k≤multiplicity 2 (a+1)
    · have E : f=(fun n : ℕ ↦ n%2=0) := by
        funext n;apply propext;rcases Nat.even_or_odd (n+1) with h|h
        · exact iff_of_false (even n h) (by obtain ⟨k,K⟩ := h;omega)
        · exact iff_of_true ((odd n h).mpr v) (by obtain ⟨k,K⟩ := h;omega)
      have C (n : ℕ) : count f n=count (fun j ↦ j%2=0) n := by
        unfold count;congr 1;apply filter_congr;intro j _;rw [congrFun E j]
      simp only [C];convert density 2 0 (by decide) (by decide) using 1; simp [ρ,D,k1,v]
    · have R : ρ=0 := by simp [ρ,D,k1,v]
      rw [R];apply zero;intro n;rcases Nat.even_or_odd (n+1) with h|h
      · exact even n h
      · exact (odd n h).not.mpr v
  · let d := orderOf (ZMod.unitOfCoprime a U)
    let L := d/2*p^(k-multiplicity p (1+a^(d/2)));have P := hp.out.odd_of_ne_two eq
    by_cases ev : Even d
    · have hd : 0<d := orderOf_pos _; have h2 : 0<d/2 := by obtain ⟨j,J⟩ := ev;omega
      have lp : 0<L := Nat.mul_pos h2 (pow_pos hp.out.pos _)
      have C (n : ℕ) : count f n=count (fun j ↦ j%(2*L)=L-1) n := by
        unfold count;congr 1;apply filter_congr;intro j _
        have t := progression P U K (j+1)
        change (p^k∣1+a^(j+1) ↔ Even d ∧ ∃ b : ℕ,j+1=L*(2*b+1)) at t
        change p^k∣1+a^(j+1) ↔ _;rw [t,and_iff_right ev];exact shiftOffset L j lp
      have H : d=2*(d/2) := by obtain ⟨j,J⟩ := ev;omega
      have val : ρ=1/((d:ℝ)*p^(k-multiplicity p (1+a^(d/2)))) := by
        dsimp only [ρ];rw [dite_eq_right D,
            ite_eq_right eq];change (if Even d then _ else 0)=_;rw [ite_eq_left ev]
      simp only [C,val];convert density (2*L) (L-1) (by omega) (by omega) using 1
      congr 2;dsimp only [L];push_cast;have E := congrArg (Nat.cast : ℕ → ℝ) H;push_cast at E
      linear_combination (p:ℝ)^(k-multiplicity p (1+a^(d/2)))*E
    · have R : ρ=0 := by
        dsimp only [ρ];rw [dite_eq_right D,ite_eq_right eq];change (if Even d then _ else 0)=0
        exact ite_eq_right ev
      rw [R];apply zero;intro n h;exact ev ((progression P U K (n+1)).mp h).1

/-- **All place limits and denominator densities of reciprocal power sequences.**
For $a\ge2$, $1/(1+a^n)$ converges to zero over the reals and to one at precisely the
primes dividing $a$; at all other primes it is not Cauchy. For integers $k\ge 1$ and odd
primes $q$ not dividing $a$, the density of $q^k\mid1+a^n$ is zero for odd multiplicative
order $d$; for even $d$ it
is $1/(dq^{\max(0,k-v_q(1+a^{d/2}))})$. The dyadic case separates by parity.

Source: K. Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
Example 6.2, p. 21.

Source: K. Conrad, [*Ostrowski’s theorem for ℚ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskiQ.pdf),
Theorem 1, pp. 1–3. The all-place classification and denominator densities are derived here. -/
public theorem all_place_limits_and_denominator_densities_for_reciprocal_power_sequences
    (a : ℕ) (A : 2 ≤ a) : Tendsto (fun n : ℕ ↦ (1 + (a : ℝ) ^ n)⁻¹) atTop (𝓝 0) ∧
    ∀ (p : ℕ) [hp : Fact p.Prime],
      (p∣a → Tendsto (fun n : ℕ ↦ (1+(a:ℚ_[p])^n)⁻¹) atTop (𝓝 1) ∧
        ∀ n : ℕ, 0<n → ((1+(a:ℚ_[p])^n)⁻¹-1).valuation=n*multiplicity p a) ∧
      (¬p∣a → ¬CauchySeq (fun n : ℕ ↦ (1+(a:ℚ_[p])^n)⁻¹)) ∧
      ∀ k : ℕ, 0<k → Tendsto (fun n : ℕ ↦ (((range n).filter (fun j ↦
          p^k∣1+a^(j+1))).card:ℝ)/n) atTop
        (𝓝 (if D : p∣a then 0 else if p=2 then
          (if k=1 then 1 else if k≤multiplicity 2 (a+1) then 1/2 else 0)
        else let d := orderOf (ZMod.unitOfCoprime a ((hp.out.coprime_iff_not_dvd.mpr D).symm))
             if Even d then 1/((d:ℝ)*p^(k-multiplicity p (1+a^(d/2)))) else 0)) := by
  refine ⟨realLim a A,?_⟩;intro p hp
  exact ⟨(localLim p a A).1,(localLim p a A).2,fun k K ↦ limits a p k A K⟩

end MetaMathlibExt
