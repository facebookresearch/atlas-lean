/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Offset estimation from a two-way exchange with unequal geometric delays.**
After subtracting known transmission times, a forward reading is the integer clock offset
plus its delay, and a reverse reading is minus the offset plus its delay. The delays are
independent on $i=0,1,\dots$ with masses $(1-r)r^i$ and $(1-s)s^i$, where $0<r,s<1$.
Given total delay $k$, put $h=r/s$. A translation-equivariant estimate subtracts a real
correction from the forward reading. The unique optimal
correction under conditional squared loss is $k/2$ for $h=1$, and otherwise it is
$h/(1-h)-(k+1)h^{k+1}/(1-h^{k+1})$. Every other correction adds exactly its squared
distance from the optimum to the conditional risk.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.4, p. 175 (geometric trial counts).
Proved here: the conditional offset correction and its exact quadratic risk gap.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem round_trip_lattice_offset (r s : ℝ) (hr : r ∈ Set.Ioo 0 1)
    (hs : s ∈ Set.Ioo 0 1) (k : ℕ) :
    let J := fun i : ℕ => (1-r)*r^i*((1-s)*s^(k-i))
    let Z := ∑ i ∈ range (k+1),J i
    let h := r/s
    let d := if h=1 then (k:ℝ)/2 else h/(1-h)-(k+1:ℝ)*h^(k+1)/(1-h^(k+1))
    let R := fun a : ℝ => (∑ i ∈ range (k+1),J i*((i:ℝ)-a)^2)/Z
    0<Z ∧ (∑ i ∈ range (k+1),J i*i)/Z=d ∧ ∀ a : ℝ,
      R a=R d+(a-d)^2 ∧ (R a≤R d ↔ a=d) := by
  intro J Z h d R
  let S := fun j => ∑ i ∈ range (j+1),h^i
  let T := fun j => ∑ i ∈ range (j+1),h^i*(i:ℝ)
  let c := (1-r)*(1-s)*s^k
  have hp : 0<h := div_pos hr.1 hs.1
  have cp : 0<c := mul_pos (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hs.2)) (pow_pos hs.1 _)
  have same i (hi : i≤k) : J i=c*h^i := by
    dsimp only [J,c,h]; rw [div_pow,show s^k=s^(k-i)*s^i by rw [←pow_add,Nat.sub_add_cancel hi]]
    field_simp [hs.1.ne']
  have z : Z=c*S k := by
    dsimp only [Z,S]; rw [mul_sum]
    exact sum_congr rfl fun i hi => same i (mem_range_succ_iff.mp hi)
  have sumt : (∑ i ∈ range (k+1),J i*i)=c*T k := by
    dsimp only [T]; rw [mul_sum]; apply sum_congr rfl; intro i hi
    rw [same i (mem_range_succ_iff.mp hi)]; ring
  have sp : 0<S k := sum_pos (fun _ _ => pow_pos hp _) (by simp)
  have zp : 0<Z := z ▸ mul_pos cp sp
  have ids j : (1-h)*S j=1-h^(j+1) ∧ (1-h)*T j=h*S j-(j+1:ℝ)*h^(j+1) := by
    induction j with
    | zero => simp [S,T]
    | succ j ih =>
      have ss : S (j+1)=S j+h^(j+1) := sum_range_succ _ _
      have tt : T (j+1)=T j+h^(j+1)*(j+1:ℝ) := by simp [T,sum_range_succ]
      rw [ss,tt,pow_succ h (j+1)]; push_cast; constructor
      · linear_combination ih.1
      · linear_combination ih.2
  have mean : T k/S k=d := by
    by_cases e : h=1
    · have tm j : (∑ i ∈ range (j+1),(i:ℝ))=j*(j+1:ℝ)/2 := by
        induction j with
        | zero => simp
        | succ j ih => rw [sum_range_succ,ih]; push_cast; ring
      simp [T,S,d,e,tm]; field_simp
    · have nz : 1-h≠0 := sub_ne_zero.mpr (Ne.symm e)
      have nz' : 1-h^(k+1)≠0 := (ids k).1 ▸ mul_ne_zero nz sp.ne'
      dsimp only [d]; simp only [e,ite_false]; rw [←(ids k).1]; field_simp [sp.ne',nz]
      linear_combination (ids k).2
  have moment : (∑ i ∈ range (k+1),J i*i)=Z*d := by
    rw [sumt,z,←mean]; field_simp [sp.ne']
  refine ⟨zp,by rw [moment]; field_simp [zp.ne'],?_⟩; intro a
  have eq i : J i*((i:ℝ)-a)^2=J i*((i:ℝ)-d)^2+2*(d-a)*(J i*i)+(a^2-d^2)*J i := by ring
  have gap : R a=R d+(a-d)^2 := by
    dsimp only [R]; simp_rw [eq,sum_add_distrib,←mul_sum,moment]; change (_+_+(a^2-d^2)*Z)/Z=_
    field_simp [zp.ne']; ring
  exact ⟨gap,by rw [gap]; constructor <;> intro e <;> nlinarith [sq_nonneg (a-d)]⟩

end InformationTheory
