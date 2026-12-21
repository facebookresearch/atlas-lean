/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace OnoThreeTraces
open PowerSeries Finset
/-- The triangular number $T(a)=a(a+1)/2$ of an integer $a$, as a natural number. -/
public def triangular (a : ℤ) : ℕ := (a*(a+1)/2).toNat
private def inverseCoeff (d n : ℕ) : ℤ := if d∣n then (-1)^(n/d) else 0
/-- The power series $\sum_{k\ge0}(-1)^kq^{dk}$, the inverse of $1+q^d$ for $d>0$ (first conjunct of
the main theorem). -/
public noncomputable def geometric (d : ℕ) : PowerSeries ℤ := PowerSeries.mk (inverseCoeff d)
private lemma invLaw (d : ℕ) (hd : 0 < d) : (1+X^d)*geometric d=1 := by
  ext n; rw [add_mul,one_mul,map_add,coeff_X_pow_mul',coeff_one]; simp only [geometric,coeff_mk]
  by_cases h:d≤n
  · have ne:n≠0 := by omega
    obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le h; subst n
    rw [ite_eq_left h,Nat.add_sub_cancel_left,ite_eq_right ne]; unfold inverseCoeff
    simp only [Nat.dvd_add_self_left]
    by_cases div:d∣k
    · simp only [ite_eq_left div]; rw [Nat.add_comm d k,Nat.add_div_right _ hd,pow_succ]; ring
    · simp only [ite_eq_right div,add_zero]
  · rw [ite_eq_right h,add_zero]; by_cases e:n=0
    · subst n; simp [inverseCoeff]
    · have v:¬d∣n := fun q => h (Nat.le_of_dvd (by omega) q); simp [inverseCoeff,v,e]
private def start (s a b : ℤ) := triangular a+triangular b+(s-(a+b)).toNat
private def atom (s a b : ℤ) (n : ℕ) : ℤ := let d:=a+b-s; let v:=start s a b
  if d=0 then (if n=v then 1 else 0) else if v≤n then 2*inverseCoeff d.natAbs (n-v) else 0
/-- The weight of the pair $(a,b)$ at charge $s$, with $d=a+b-s$: $q^{T(a)+T(b)}$ when $d=0$, and
otherwise $2q^{T(a)+T(b)}/(1+q^d)$, written as $2q^{T(a)+T(b)-d}/(1+q^{-d})$ when $d<0$. -/
public noncomputable def term (s a b : ℤ) : PowerSeries ℤ := let d:=a+b-s; let v:=start s a b
  if d=0 then X^v else (2:PowerSeries ℤ)*(X^v*geometric d.natAbs)
private lemma termCoeff (s a b : ℤ) (n : ℕ) : coeff n (term s a b)=atom s a b n := by
  unfold term atom; dsimp only
  split_ifs <;> simp_all [coeff_X_pow,coeff_X_pow_mul',two_mul,geometric,eq_comm]
  split_ifs <;> omega
/-- The doubled $m=3$ Kac–Wakimoto lattice sum $2\sum_{a,b}q^{T(a)+T(b)}/(1+q^{a+b-s})$ (the pairs
with $a+b=s$ contributing $q^{T(a)+T(b)}$), as the coefficientwise finite sum of `term s a b`
over all integer pairs. -/
public noncomputable def K (s : ℤ) := PowerSeries.mk (fun n => ∑ᶠ t : ℤ×ℤ, coeff n (term s t.1 t.2))
private def box := (Icc (-14:ℤ) 13) ×ˢ (Icc (-14:ℤ) 13)
private lemma coord (x : ℤ) (h : triangular x ≤ 96) : -14≤x ∧ x≤13 := by
  unfold triangular at h; have bound:x*(x+1)<194 := by omega
  constructor
  · by_contra! lo; have t:0≤(-15-x)*(-x+14) := mul_nonneg (by omega) (by omega); nlinarith
  · by_contra! hi; have t:0≤(x-14)*(x+15) := mul_nonneg (by omega) (by omega); nlinarith
private def small (s : ℤ) (n : ℕ) := ∑ t∈box,atom s t.1 t.2 n
private lemma exactK (s : ℤ) (n : Fin 97) : coeff n.val (K s)=small s n.val := by
  rw [K,coeff_mk]; simp_rw [termCoeff]; apply finsum_eq_sum_of_support_subset
  rintro ⟨a,b⟩ h; change atom s a b n.val≠0 at h
  have bd : start s a b≤n.val := by by_contra! v; simp [atom,not_le.mpr v,ne_of_lt v] at h
  have := n.isLt; unfold start at bd
  exact mem_product.mpr ⟨mem_Icc.mpr (coord a (by omega)),mem_Icc.mpr (coord b (by omega))⟩
/-- The nontrivial character modulo $4$: $1$ at $d\equiv1$, $-1$ at $d\equiv3$, and $0$ at even
$d$. -/
public def chi (d : ℕ) : ℤ := if d%4=1 then 1 else if d%4=3 then -1 else 0
/-- The number of ordered integer pairs $(a,b)$ with $T(a)+T(b)=n$. -/
public noncomputable def triangularPairs (n : ℕ) := Nat.card {t:ℤ×ℤ // triangular
    t.1+triangular t.2=n}
private lemma actualPairs (n : Fin 97) : triangularPairs n.val=(box.filter
    (fun t => triangular t.1+triangular t.2=n.val)).card := by
  classical
  let ev : {t:ℤ×ℤ // triangular t.1+triangular t.2=n.val} ≃ ↥(box.filter (fun t => triangular
    t.1+triangular t.2=n.val)) := {
    toFun := fun t => by
      have ht:=t.2; have bound:=n.isLt
      have h1 : triangular t.val.1≤96 := by omega
      have h2 : triangular t.val.2≤96 := by omega
      exact ⟨t.val,mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (coord _ h1),
        mem_Icc.mpr (coord _ h2)⟩,ht⟩⟩
    invFun := fun t => ⟨t.val,(mem_filter.mp t.2).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [triangularPairs,Nat.card_congr ev,Nat.card_eq_fintype_card,Fintype.card_coe]
private def aPart0 : Array ℤ := #[7,6,12,-8,26,-8,16,-16,36,-2,8,-24,32,8,32,-48,42,-16,12,-8,
    64,-16,8,-64,56,-2,40,-16,
    32,-8,8,-64]
private def aPart1 : Array ℤ := #[68,-16,48,-48,66,8,24,-80,40,-32,8,8,120,-40,32,-96,72,-10,
    12,-48,24,8,64,-64,104,0,8,
    -88,64,-40,48,-96]
private def aPart2 : Array ℤ := #[90,-16,32,8,96,-16,16,-128,52,-32,56,-72,120,-32,0,-48,136,
    -26,32,-72,80,-16,24,-112,
    8,-16,80,-48,128,0,48,-160]
private def aPart3 : Array ℤ := #[136]
private def a (n : ℕ) : ℤ := ((#[aPart0,aPart1,aPart2,aPart3] : Array (Array ℤ))[n/32]!).getD
    (n%32) 0
private lemma aat0 : ∀ n:Fin 10,small (-2) (0+n.val)=a (0+n.val) := by decide +kernel
private lemma aat10 : ∀ n:Fin 10,small (-2) (10+n.val)=a (10+n.val) := by decide +kernel
private lemma aat20 : ∀ n:Fin 10,small (-2) (20+n.val)=a (20+n.val) := by decide +kernel
private lemma aat30 : ∀ n:Fin 10,small (-2) (30+n.val)=a (30+n.val) := by decide +kernel
private lemma aat40 : ∀ n:Fin 10,small (-2) (40+n.val)=a (40+n.val) := by decide +kernel
private lemma aat50 : ∀ n:Fin 10,small (-2) (50+n.val)=a (50+n.val) := by decide +kernel
private lemma aat60 : ∀ n:Fin 10,small (-2) (60+n.val)=a (60+n.val) := by decide +kernel
private lemma aat70 : ∀ n:Fin 10,small (-2) (70+n.val)=a (70+n.val) := by decide +kernel
private lemma aat80 : ∀ n:Fin 10,small (-2) (80+n.val)=a (80+n.val) := by decide +kernel
private lemma aat90 : ∀ n:Fin 7,small (-2) (90+n.val)=a (90+n.val) := by decide +kernel
private lemma aEq (n : Fin 97) : coeff n.val (K (-2))=a n.val := by
  rw [exactK]
  by_cases h0:n.val<10
  · let t : Fin 10 := ⟨n.val-0,by omega⟩
    have eq:0+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ aat0 t
  by_cases h10:n.val<20
  · let t : Fin 10 := ⟨n.val-10,by omega⟩
    have eq:10+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ aat10 t
  by_cases h20:n.val<30
  · let t : Fin 10 := ⟨n.val-20,by omega⟩
    have eq:20+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ aat20 t
  by_cases h30:n.val<40
  · let t : Fin 10 := ⟨n.val-30,by omega⟩
    have eq:30+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ aat30 t
  by_cases h40:n.val<50
  · let t : Fin 10 := ⟨n.val-40,by omega⟩
    have eq:40+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ aat40 t
  by_cases h50:n.val<60
  · let t : Fin 10 := ⟨n.val-50,by omega⟩
    have eq:50+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ aat50 t
  by_cases h60:n.val<70
  · let t : Fin 10 := ⟨n.val-60,by omega⟩
    have eq:60+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ aat60 t
  by_cases h70:n.val<80
  · let t : Fin 10 := ⟨n.val-70,by omega⟩
    have eq:70+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ aat70 t
  by_cases h80:n.val<90
  · let t : Fin 10 := ⟨n.val-80,by omega⟩
    have eq:80+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ aat80 t
  let t : Fin 7 := ⟨n.val-90,by omega⟩
  have eq:90+t.val=n.val := by dsimp [t]; omega
  exact eq ▸ aat90 t
private def bPart0 : Array ℤ := #[4,8,4,8,8,0,12,8,0,8,8,8,4,8,0,8,16,0,8,0,4,16,8,0,8,8,0,8,
    8,8,4,16]
private def bPart1 : Array ℤ := #[0,0,8,0,16,8,8,8,0,0,12,8,0,8,16,0,8,8,0,16,0,0,0,16,12,8,8,
    0,8,8,0,0]
private def bPart2 : Array ℤ := #[8,8,16,8,0,8,8,0,12,8,0,0,16,0,8,8,0,24,0,8,8,0,0,8,8,0,4,
    16,8,8,16,0]
private def bPart3 : Array ℤ := #[0]
private def b (n : ℕ) : ℤ := ((#[bPart0,bPart1,bPart2,bPart3] : Array (Array ℤ))[n/32]!).getD
    (n%32) 0
private lemma bat0 : ∀ n:Fin 10,small (-1) (0+n.val)=b (0+n.val) := by decide +kernel
private lemma bat10 : ∀ n:Fin 10,small (-1) (10+n.val)=b (10+n.val) := by decide +kernel
private lemma bat20 : ∀ n:Fin 10,small (-1) (20+n.val)=b (20+n.val) := by decide +kernel
private lemma bat30 : ∀ n:Fin 10,small (-1) (30+n.val)=b (30+n.val) := by decide +kernel
private lemma bat40 : ∀ n:Fin 10,small (-1) (40+n.val)=b (40+n.val) := by decide +kernel
private lemma bat50 : ∀ n:Fin 10,small (-1) (50+n.val)=b (50+n.val) := by decide +kernel
private lemma bat60 : ∀ n:Fin 10,small (-1) (60+n.val)=b (60+n.val) := by decide +kernel
private lemma bat70 : ∀ n:Fin 10,small (-1) (70+n.val)=b (70+n.val) := by decide +kernel
private lemma bat80 : ∀ n:Fin 10,small (-1) (80+n.val)=b (80+n.val) := by decide +kernel
private lemma bat90 : ∀ n:Fin 7,small (-1) (90+n.val)=b (90+n.val) := by decide +kernel
private lemma bEq (n : Fin 97) : coeff n.val (K (-1))=b n.val := by
  rw [exactK]
  by_cases h0:n.val<10
  · let t : Fin 10 := ⟨n.val-0,by omega⟩
    have eq:0+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ bat0 t
  by_cases h10:n.val<20
  · let t : Fin 10 := ⟨n.val-10,by omega⟩
    have eq:10+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ bat10 t
  by_cases h20:n.val<30
  · let t : Fin 10 := ⟨n.val-20,by omega⟩
    have eq:20+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ bat20 t
  by_cases h30:n.val<40
  · let t : Fin 10 := ⟨n.val-30,by omega⟩
    have eq:30+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ bat30 t
  by_cases h40:n.val<50
  · let t : Fin 10 := ⟨n.val-40,by omega⟩
    have eq:40+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ bat40 t
  by_cases h50:n.val<60
  · let t : Fin 10 := ⟨n.val-50,by omega⟩
    have eq:50+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ bat50 t
  by_cases h60:n.val<70
  · let t : Fin 10 := ⟨n.val-60,by omega⟩
    have eq:60+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ bat60 t
  by_cases h70:n.val<80
  · let t : Fin 10 := ⟨n.val-70,by omega⟩
    have eq:70+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ bat70 t
  by_cases h80:n.val<90
  · let t : Fin 10 := ⟨n.val-80,by omega⟩
    have eq:80+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ bat80 t
  let t : Fin 7 := ⟨n.val-90,by omega⟩
  have eq:90+t.val=n.val := by dsimp [t]; omega
  exact eq ▸ bat90 t
private def cPart0 : Array ℤ := #[1,10,-4,24,-10,8,8,32,-36,18,8,40,-24,8,-32,64,-10,16,4,8,
    -56,48,8,64,-40,18,-40,32,
    -16,24,0,96]
private def cPart1 : Array ℤ := #[-68,16,-32,48,-34,8,-8,96,-40,32,16,8,-120,56,0,96,-56,26,
    -12,80,-24,-8,-64,96,-80,16,
    8,88,-48,56,-48,96]
private def cPart2 : Array ℤ := #[-74,32,0,8,-96,32,0,128,-28,48,-56,72,-88,32,16,64,-136,74,
    -32,88,-64,16,-24,128,8,16,
    -72,80,-112,16,-16,160]
private def cPart3 : Array ℤ := #[-136]
private def c (n : ℕ) : ℤ := ((#[cPart0,cPart1,cPart2,cPart3] : Array (Array ℤ))[n/32]!).getD
    (n%32) 0
private lemma cat0 : ∀ n:Fin 10,small (0) (0+n.val)=c (0+n.val) := by decide +kernel
private lemma cat10 : ∀ n:Fin 10,small (0) (10+n.val)=c (10+n.val) := by decide +kernel
private lemma cat20 : ∀ n:Fin 10,small (0) (20+n.val)=c (20+n.val) := by decide +kernel
private lemma cat30 : ∀ n:Fin 10,small (0) (30+n.val)=c (30+n.val) := by decide +kernel
private lemma cat40 : ∀ n:Fin 10,small (0) (40+n.val)=c (40+n.val) := by decide +kernel
private lemma cat50 : ∀ n:Fin 10,small (0) (50+n.val)=c (50+n.val) := by decide +kernel
private lemma cat60 : ∀ n:Fin 10,small (0) (60+n.val)=c (60+n.val) := by decide +kernel
private lemma cat70 : ∀ n:Fin 10,small (0) (70+n.val)=c (70+n.val) := by decide +kernel
private lemma cat80 : ∀ n:Fin 10,small (0) (80+n.val)=c (80+n.val) := by decide +kernel
private lemma cat90 : ∀ n:Fin 7,small (0) (90+n.val)=c (90+n.val) := by decide +kernel
private lemma cEq (n : Fin 97) : coeff n.val (K (0))=c n.val := by
  rw [exactK]
  by_cases h0:n.val<10
  · let t : Fin 10 := ⟨n.val-0,by omega⟩
    have eq:0+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ cat0 t
  by_cases h10:n.val<20
  · let t : Fin 10 := ⟨n.val-10,by omega⟩
    have eq:10+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ cat10 t
  by_cases h20:n.val<30
  · let t : Fin 10 := ⟨n.val-20,by omega⟩
    have eq:20+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ cat20 t
  by_cases h30:n.val<40
  · let t : Fin 10 := ⟨n.val-30,by omega⟩
    have eq:30+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ cat30 t
  by_cases h40:n.val<50
  · let t : Fin 10 := ⟨n.val-40,by omega⟩
    have eq:40+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ cat40 t
  by_cases h50:n.val<60
  · let t : Fin 10 := ⟨n.val-50,by omega⟩
    have eq:50+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ cat50 t
  by_cases h60:n.val<70
  · let t : Fin 10 := ⟨n.val-60,by omega⟩
    have eq:60+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ cat60 t
  by_cases h70:n.val<80
  · let t : Fin 10 := ⟨n.val-70,by omega⟩
    have eq:70+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ cat70 t
  by_cases h80:n.val<90
  · let t : Fin 10 := ⟨n.val-80,by omega⟩
    have eq:80+t.val=n.val := by dsimp [t]; omega
    exact eq ▸ cat80 t
  let t : Fin 7 := ⟨n.val-90,by omega⟩
  have eq:90+t.val=n.val := by dsimp [t]; omega
  exact eq ▸ cat90 t
end OnoThreeTraces
open OnoThreeTraces PowerSeries

/-- **Three normalized trace series and a two-triangular-number census.**
For charges $s=-2,-1,0$ take the doubled lattice sum $K_s$ in the $m=3$
Kac–Wakimoto character formula, after removing the eta and fractional-power prefactor.
The weight of $(a,b)$ is $q^{T(a)+T(b)}/(1+q^{a+b-s})$, where $T(a)=a(a+1)/2$.
At each degree $0\le n\le96$, $[q^n](K_{-2}+K_0)=2[q^n]K_{-1}$. The middle
coefficient counts ordered integral pairs of triangular summands and equals
$4\sum_{d\mid4n+1}\chi_{-4}(d)$. The outer coefficients agree exactly at
$10,13,22,37,43,58,67,88$. At 96 the three coefficients are $136,0,-136$.

Source: Ken Ono, *The Last Words of a Genius*, Notices of the AMS 57 (2010), no. 11, 1410–1419,
[Moonshine, eq. (2.12), p. 1416](https://uva.theopenscholar.com/files/ken-ono/files/127_7.pdf#page=7). -/
public theorem three_normalized_trace_series_and_a_two_triangular_number_census :
    (∀ d:ℕ,0<d → (1+X^d)*geometric d=1) ∧
    (∀ n:Fin 97,coeff n.val (K (-2))+coeff n.val (K 0)=2*coeff n.val (K (-1)) ∧
      coeff n.val (K (-1))=triangularPairs n.val ∧ coeff n.val (K
        (-1))=4*∑ d∈(4*n.val+1).divisors,chi d) ∧
    (∀ n:Fin 97,coeff n.val (K (-2))=coeff n.val (K 0) ↔ n.val∈[10,13,22,37,43,58,67,88]) ∧
    coeff 96 (K (-2))=136 ∧ coeff 96 (K (-1))=0 ∧ coeff 96 (K 0)= -136 := by
  refine ⟨invLaw,?_,?_,(aEq 96).trans (by decide +kernel),(bEq 96).trans (by decide +kernel),
    (cEq 96).trans (by decide +kernel)⟩
  · intro n; rw [aEq,bEq,cEq,actualPairs]
    exact (by decide +kernel : ∀ n:Fin 97,a n.val+c n.val=2*b n.val ∧
      b n.val=((box.filter (fun t => triangular t.1+triangular t.2=n.val)).card:ℤ) ∧
        b n.val=4*∑ d∈(4*n.val+1).divisors,chi d) n
  · intro n; rw [aEq,cEq]
    exact (by decide +kernel : ∀ n:Fin 97,a n.val=c n.val ↔ n.val∈[10,13,22,37,43,58,67,88]) n
end MetaMathlibExt
