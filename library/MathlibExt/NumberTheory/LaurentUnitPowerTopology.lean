/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LaurentSeries.PowExpChar
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

namespace MetaMathlibExt
open HahnSeries LaurentSeries Polynomial Finset Filter Topology
open scoped PowerSeries LaurentSeries
noncomputable section
variable (k : Type*) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "K" => LaurentSeries k
local notation "U" => (LaurentSeries k)ˣ
private abbrev powers := (powMonoidHom (α:=U) p).range

private lemma power_test (u : U) : u ∈ powers k p ↔ ∀ n : ℤ, ¬(p:ℤ) ∣ n → (u:K).coeff n=0 := by
  constructor
  · rintro ⟨v,rfl⟩ n hn
    change ((v:K)^p).coeff n=0; rw [LaurentSeries.coeff_pow_expChar,ite_eq_right hn]
  · intro support
    let root (n : ℤ) := (frobeniusEquiv k p).symm ((u:K).coeff (p*n))
    have bd : BddBelow (Function.support root) := by
      refine ⟨min (u:K).order 0, ?_⟩
      intro n hn; change root n≠0 at hn
      have nz : (u:K).coeff (p*n)≠0 := fun e ↦ hn (by simp [root,e])
      have le := HahnSeries.order_le_of_coeff_ne_zero nz
      have pp : 1 ≤ (p:ℤ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
      by_cases z : 0 ≤ n
      · exact (min_le_right ..).trans z
      · exact (min_le_left ..).trans (le.trans (by nlinarith))
    let f : K := HahnSeries.ofSuppBddBelow root bd
    have eq : f^p=(u:K) := by
      ext n; rw [LaurentSeries.coeff_pow_expChar]; split_ifs with hn
      · obtain ⟨d,rfl⟩ := hn
        rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
        exact (frobeniusEquiv k p).apply_symm_apply _
      · exact (support n hn).symm
    have fn : f≠0 := fun h ↦
      u.ne_zero (eq.symm.trans (by rw [h, zero_pow (Fact.out : p.Prime).ne_zero]))
    exact ⟨Units.mk0 f fn,Units.ext eq⟩

private def polyIn : k[X] →+* K :=
  (HahnSeries.ofPowerSeries ℤ k).comp (Polynomial.coeToPowerSeries.ringHom)

omit [Finite k] in
private lemma poly_coeff (f : k[X]) (n : ℕ) : (polyIn k f).coeff n=f.coeff n := by
  change ((f : k⟦X⟧) : K).coeff n=_
  rw [LaurentSeries.coeff_coe_powerSeries,Polynomial.coeff_coe]

omit [Finite k] in
private lemma unit_ne_zero (j : ℕ) (hj : 0 < j) : polyIn k (1-X^j)≠0 := by
  intro eq
  have e := congrArg (fun f : K ↦ f.coeff 0) eq
  change (polyIn k (1-X^j)).coeff ((0:ℕ):ℤ)=0 at e
  rw [poly_coeff] at e; simp [Polynomial.coeff_X_pow,Ne.symm hj.ne'] at e

private abbrev degrees := {n : ℕ // 0<n ∧ ¬p ∣ n}
private def conradUnit (j : degrees p) : U := Units.mk0 _ (unit_ne_zero k j.val j.2.1)

omit [Finite k] [Fact p.Prime] [CharP k p] in
private lemma first_coeff (s : Finset (degrees p)) (e : degrees p → ℕ)
    (m : degrees p) (hm : m ∈ s) (least : ∀ j ∈ s, m ≤ j) :
    (∏ j ∈ s, ((1:k[X])-X^j.val) ^ e j).coeff m.val = -(e m : k) := by
  classical
  let J : Ideal k[X] := Ideal.span {X^(m.val+1)}
  let r := Ideal.Quotient.mk J
  let t := r X
  have vanish (j : ℕ) (h : m.val<j) : t^j=0 := by
    change (r X)^j=0; rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    exact pow_dvd_pow X h
  have sq : t^m.val*t^m.val=0 := by rw [←pow_add,vanish _ (by have := m.2.1; omega)]
  have bin (n : ℕ) : (1-t^m.val)^n=1-n*t^m.val := by
    induction n with
    | zero => simp
    | succ n IH => rw [pow_succ,IH,Nat.cast_succ]; linear_combination (n : k[X] ⧸ J)*sq
  let f := ∏ j ∈ s, ((1:k[X])-X^j.val) ^ e j
  have eq : r f = r (1-Polynomial.C (e m:k)*X^m.val) := by
    change r (∏ j ∈ s, _) = _
    simp only [map_prod,map_pow,map_one,map_sub,map_mul]
    change (∏ j ∈ s, (1-t^j.val)^e j) = 1 - (r (Polynomial.C (e m:k))) * t^m.val
    have other (j) (hj : j ∈ s) (ne : j ≠ m) : (1-t^j.val)^e j = 1 := by
      have lt : m.val < j.val := lt_of_le_of_ne (least j hj) (fun h ↦ ne (Subtype.ext h.symm))
      rw [vanish j.val lt]; simp
    rw [Finset.prod_eq_single_of_mem m hm other,bin]
    simp
  have dvd : (X:k[X])^(m.val+1) ∣ f-(1-Polynomial.C (e m:k)*X^m.val) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have h := Polynomial.X_pow_dvd_iff.mp dvd m.val (by omega)
  simpa [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_one,m.2.1.ne',f] using
    sub_eq_zero.mp h
private abbrev QPow := U ⧸ powers k p
private abbrev VPower := Additive (QPow k p)
private abbrev πpower := QuotientGroup.mk' (powers k p)
private instance conradLaurentQuotientModule : Module (ZMod p) (VPower k p) :=
  AddCommGroup.zmodModule (G:=VPower k p) (n:=p) (by
    intro x; change Additive.ofMul (Additive.toMul x ^ p)=0
    obtain ⟨a,ha⟩ := (QuotientGroup.mk'_surjective (powers k p)) x.toMul
    rw [←ha,←map_pow]; apply congrArg Additive.ofMul
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩)

private def vector (j : degrees p) : VPower k p := Additive.ofMul (πpower k p (conradUnit k p j))

private lemma independent : LinearIndependent (ZMod p) (vector k p) := by
  classical
  apply (linearIndependent_iff' (R:=ZMod p) (v:=vector k p)).mpr
  intro s c zero i hi
  by_contra nc
  let S := s.filter (fun j ↦ c j ≠ 0)
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,nc⟩⟩
  let m := S.min' hS
  have hm : m ∈ S := S.min'_mem hS
  have deg := first_coeff k p S (fun j ↦ (c j).val) m hm (fun j hj ↦ S.min'_le j hj)
  have trunc : (∑ j ∈ S, c j • vector k p j)=0 := by
    rw [←zero]; apply Finset.sum_subset (Finset.filter_subset ..)
    intro j hj no; have : c j=0 := by simpa [S,hj] using no
    rw [this,zero_smul]
  let w : U := ∏ j ∈ S, conradUnit k p j ^ (c j).val
  have mem : w ∈ powers k p := by
    apply (QuotientGroup.eq_one_iff _).mp
    change πpower k p w=1
    apply Additive.ofMul.injective
    change Additive.ofMul (πpower k p (∏ j ∈ S, conradUnit k p j ^ (c j).val))=0
    simp only [map_prod,map_pow,ofMul_prod,ofMul_pow]
    change (∑ j ∈ S, (c j).val • vector k p j)=0
    convert trunc using 1
    apply Finset.sum_congr rfl; intro j _
    rw [←Nat.cast_smul_eq_nsmul (ZMod p) (c j).val (vector k p j), ZMod.natCast_zmod_val]
  have z := (power_test k p w).1 mem (m.val:ℤ) (by exact_mod_cast m.2.2)
  let f := ∏ j ∈ S, ((1:k[X])-X^j.val) ^ (c j).val
  have eq : (w:K)=polyIn k f := by simp [w,f,conradUnit,map_prod,map_pow]
  rw [eq,poly_coeff,deg,neg_eq_zero] at z
  have div := (CharP.cast_eq_zero_iff k p (c m).val).mp z
  have zz := Nat.eq_zero_of_dvd_of_lt div (ZMod.val_lt _)
  exact (Finset.mem_filter.mp hm).2 ((ZMod.val_eq_zero _).mp zz)

omit [Finite k] [CharP k p] in
private lemma test_converges :
    ∃ s : ℕ → degrees p, Tendsto (fun j ↦ conradUnit k p (s j)) atTop (𝓝 1) := by
  let s (n : ℕ) : degrees p := ⟨p*n+1,by omega,by
    simpa [Nat.dvd_add_right (dvd_mul_right p n)] using (Fact.out : p.Prime).not_dvd_one⟩
  refine ⟨s, Units.isEmbedding_val₀.tendsto_nhds_iff.mpr ?_⟩
  let x := polyIn k X
  have polyX : x = ((PowerSeries.X : k⟦X⟧) : K) := by simp [x,polyIn]
  have hx : Valued.v x = WithZero.exp (-1:ℤ) := by
    rw [polyX]; simpa using LaurentSeries.valuation_X_pow k 1
  have tt := Valued.tendsto_zero_pow_of_le_exp_neg_one hx.le
  have exp_t : Tendsto (fun n : ℕ ↦ p*n+1) atTop atTop := by
    apply tendsto_atTop_mono (fun n ↦ show n ≤ p*n+1 by
      have := Nat.mul_le_mul_right n (Fact.out : p.Prime).one_le; omega) tendsto_id
  have h := (tendsto_const_nhds (x:= (1:K))).sub (tt.comp exp_t)
  simpa [conradUnit,Function.comp_def,s,x] using h

/-- **In $k((t))^\times$ the subgroup of $p$th powers is closed but not open.**
Let $k$ be a finite field of characteristic $p>0$. The units $1-t^n$ with positive $n$ prime to the
characteristic have independent classes modulo $p$th powers. Some character to $\mathbb{Z}/p$
sending them all to $1$ has a nonopen kernel of index $p$.

Source: Brian Conrad, *Some examples of extension fields*, Math 248A, §1, p. 2,
<https://math.stanford.edu/~conrad/248APage/handouts/weirdfield.pdf#page=2>. The topology and
finite-index conclusion are posed as an exercise in Homework 9, Exercise 4(ii), p. 1,
<https://math.stanford.edu/~conrad/248APage/homework/hmwk9.pdf#page=1>. The independence and
character are derived from the lowest nonzero coefficient and the Laurent Frobenius formula. -/
public theorem laurent_unit_power_topology :
    let H := (powMonoidHom (α:=U) p).range
    (∀ u : U, u ∈ H ↔ ∀ n : ℤ, ¬(p:ℤ) ∣ n → (u:K).coeff n=0) ∧
    IsClosed (H : Set U) ∧ ¬ IsOpen (H : Set U) ∧
    (∀ (S : Finset {n : ℕ // 0<n ∧ ¬p ∣ n}) (c : {n : ℕ // 0<n ∧ ¬p ∣ n} → ZMod p)
      (u : U), (u:K) = ∏ j ∈ S, (1-((PowerSeries.X : k⟦X⟧) : K)^j.val)^(c j).val →
        u∈H → ∀ j ∈ S, c j=0) ∧
    ∃ χ : U →* Multiplicative (ZMod p), H ≤ χ.ker ∧ χ.ker.index=p ∧
      ¬IsOpen (χ.ker : Set U) ∧ ∀ (n : ℕ) (_ : 0<n) (_ : ¬p ∣ n),
        ∀ u : U, (u:K) = 1-((PowerSeries.X : k⟦X⟧) : K)^n → χ u=Multiplicative.ofAdd 1 := by
  classical
  intro H
  let lin := (independent k p).linearIndepOn_id
  let B := Module.Basis.extend lin
  let φ : VPower k p →ₗ[ZMod p] ZMod p := B.constr (ZMod p) (fun _ ↦ 1)
  let χ := φ.toAddMonoidHom.toMultiplicativeRight.comp (πpower k p)
  have one (j) : χ (conradUnit k p j)=Multiplicative.ofAdd 1 := by
    change φ (vector k p j)=1
    have mem := Module.Basis.subset_extend lin (Set.mem_range_self j)
    have e : B ⟨vector k p j,mem⟩ = vector k p j := Module.Basis.extend_apply_self ..
    rw [←e]; exact B.constr_basis ..
  have sub : H ≤ χ.ker := by
    intro u hu; change φ (Additive.ofMul (πpower k p u))=0
    rw [show πpower k p u=1 from (QuotientGroup.eq_one_iff _).mpr hu]; exact map_zero φ
  obtain ⟨s,lim⟩ := test_converges k p
  have omitU (j) : conradUnit k p (s j) ∉ χ.ker := by
    intro h; change χ _=1 at h; rw [one] at h; exact (one_ne_zero : (1:ZMod p)≠0) h
  have nopen (T : Subgroup U) (hT : T ≤ χ.ker) : ¬IsOpen (T : Set U) := by
    intro op; obtain ⟨j,hj⟩ := (lim.eventually_mem (op.mem_nhds T.one_mem)).exists
    exact omitU j (hT hj)
  have onto : Function.Surjective χ := by
    intro a; refine ⟨conradUnit k p (s 0) ^ a.toAdd.val, ?_⟩
    rw [map_pow,one]; apply Multiplicative.toAdd.injective
    change (a.toAdd.val : ℕ) • (1:ZMod p)=a.toAdd; simp
  refine ⟨power_test k p,?_,nopen H sub,?_,χ,sub,?_,nopen _ le_rfl,?_⟩
  · let uniform : UniformSpace k := ⊥
    have ds : DiscreteTopology k := ⟨rfl⟩
    have eq : (H : Set U) = ⋂ n : ℤ, ⋂ (_ : ¬(p:ℤ)∣n), {u : U | (u:K).coeff n=0} := by
      ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact power_test k p u
    rw [eq]; exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ isClosed_eq
      ((LaurentSeries.uniformContinuous_coeff n).continuous.comp Units.continuous_val)
      continuous_const
  · intro S c u hu mem
    apply (linearIndependent_iff'.mp (independent k p)) S c
    have pr : u=∏ j ∈ S, conradUnit k p j^(c j).val := by
      apply Units.ext; simpa [conradUnit,polyIn] using hu
    have z : πpower k p u=1 := (QuotientGroup.eq_one_iff _).mpr mem
    rw [pr,map_prod] at z
    have az := congrArg Additive.ofMul z
    simp only [map_pow,ofMul_prod,ofMul_pow] at az
    change (∑ j ∈ S, (c j).val • vector k p j) = 0 at az
    convert az using 1; apply Finset.sum_congr rfl; intro j _
    rw [←Nat.cast_smul_eq_nsmul (ZMod p) (c j).val (vector k p j), ZMod.natCast_zmod_val]
  · rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr onto,Nat.card_congr Subgroup.topEquiv.toEquiv]
    exact Nat.card_zmod _
  · intro n hn hp u hu; let j : degrees p := ⟨n,hn,hp⟩
    have eq : u=conradUnit k p j := Units.ext (by simpa [conradUnit,polyIn,j] using hu)
    rw [eq,one]

end
end MetaMathlibExt
