/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Frobenius difference and ratio on the completed unramified coefficient ring

We work with $k[[T]]$ and $\bar k[[T]]$, where $k$ is a finite field with $q=|k|$ elements.
Arithmetic Frobenius raises coefficients to the power $q$ and leaves the parameter fixed.
We do not identify $\bar k[[T]]$ with the valuation ring of a completed maximal unramified
extension.
The additive equation separates by coefficients. For the unit equation the constant
term is a nonzero root of a power equation; each subsequent coefficient solves a
monic polynomial determined by the preceding coefficients.
-/

namespace MathlibExt.NumberTheory
open Polynomial

private lemma solveCoeff {E : Type*} [Field E] [IsAlgClosed E] {q : ℕ} (hq : 1 < q) (c b : E) :
    ∃ x : E, x^q=c*x+b := by
  let f : E[X] := X^q-(C c*X+C b)
  have h : f.natDegree=q := by
    apply (natDegree_sub_eq_left_of_natDegree_lt ?_).trans (natDegree_X_pow q)
    rw [natDegree_X_pow]; apply lt_of_le_of_lt _ hq; compute_degree
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f (fun e ↦ by
    have z : f.natDegree=0 := natDegree_eq_of_degree_eq_some e
    omega)
  exact ⟨x,by simpa [f,Polynomial.IsRoot,sub_eq_zero] using hx⟩

private noncomputable def recCoeff {E : Type*} [Field E] [IsAlgClosed E] {q : ℕ} (hq : 1 < q)
    (u : PowerSeries E) (c : E) (n : ℕ) : E :=
  if n=0 then c else (solveCoeff hq (u.coeff 0)
    (∑ i : Fin n, recCoeff hq u c i.val * u.coeff (n-i.val))).choose
termination_by n

private lemma fixedCoeff (k E : Type*) [Field k] [Fintype k] [Field E] [Algebra k E] (x : E) :
    x^(Fintype.card k)=x ↔ ∃ a : k, algebraMap k E a=x := by
  classical
  let f : E[X] := X^(Fintype.card k)-X
  let T := Finset.univ.image (algebraMap k E)
  have sub : T⊆f.roots.toFinset := by
    rintro _ h; obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (X_pow_sub_X_ne_zero Fintype.one_lt_card)]
    simp [IsRoot,← map_pow,FiniteField.pow_card]
  have eq : T=f.roots.toFinset := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ (algebraMap k E).injective,Finset.card_univ]
    exact (Multiset.toFinset_card_le _).trans (f.card_roots'.trans_eq
      (natDegree_X_pow_sub_X Fintype.one_lt_card)))
  constructor
  · intro h; have mem : x∈f.roots.toFinset := by
      rw [Multiset.mem_toFinset,Polynomial.mem_roots (X_pow_sub_X_ne_zero Fintype.one_lt_card)]
      simpa [f,IsRoot,sub_eq_zero] using h
    rw [← eq] at mem; simpa [T] using mem
  · rintro ⟨a,rfl⟩; rw [← map_pow,FiniteField.pow_card]

/-- **Frobenius difference and ratio are surjective on unramified coefficient series.**
For a finite field $k$, embed $k[[T]]$ in $\bar k[[T]]$ by its coefficients. On the
latter ring let $s$ act by arithmetic Frobenius on the coefficients only. Every series
is $s(x)-x$ and every unit is $s(u)/u$. The respective kernels consist precisely of
the embedded series and the embedded units over $k$.

Source: Andrew V. Sutherland, MIT 18.786 *Number Theory II*, Spring 2018, Lecture 33,
Lemma 33.8, pp. 6–7, <https://math.mit.edu/classes/18.786/2018/LectureNotes33.pdf>.
Lemma 33.8 states these exact sequences for the valuation ring of the completed maximal
unramified extension of a nonarchimedean local field. This declaration states them for
$\bar k[[T]]$, with Frobenius acting on coefficients; it does not identify $\bar k[[T]]$
with that valuation ring. The coefficient recursion is derived here. -/
public theorem unramified_frobenius_difference_and_ratio (k : Type*) [Field k] [Fintype k] :
    let E := AlgebraicClosure k
    let j := PowerSeries.map (algebraMap k E)
    let s := PowerSeries.map (FiniteField.frobeniusAlgEquivOfAlgebraic k E).toRingHom
    let J := Units.map j.toMonoidHom; let S := Units.map s.toMonoidHom
    Function.Injective j ∧ Function.Injective J ∧
    Function.Surjective (fun x ↦ s x-x) ∧ (∀ x, s x-x=0 ↔ x∈Set.range j) ∧
    Function.Surjective (fun u ↦ S u/u) ∧ (∀ u, S u/u=1 ↔ u∈J.range) := by
  classical
  intro E j s J S
  let q := Fintype.card k; have hq : 1 < q := Fintype.one_lt_card
  have sc (x : PowerSeries E) n : (s x).coeff n=(x.coeff n)^q := rfl
  have jc (x : PowerSeries k) n : (j x).coeff n=algebraMap k E (x.coeff n) := rfl
  have inj : Function.Injective j := by
    intro x y h; ext n; exact (algebraMap k E).injective (congrArg (PowerSeries.coeff n) h)
  have fixed (x : PowerSeries E) : s x=x ↔ x∈Set.range j := by
    constructor
    · intro h; choose a ha using fun n ↦
        (fixedCoeff k E _).mp ((sc x n).symm.trans (congrArg (PowerSeries.coeff n) h))
      exact ⟨PowerSeries.mk a,by ext n; rw [jc,PowerSeries.coeff_mk,ha]⟩
    · rintro ⟨z,rfl⟩; ext n; rw [sc,jc,← map_pow,FiniteField.pow_card]
  refine ⟨inj,fun a b h ↦ Units.ext (inj (congrArg Units.val h)),?_,
    fun x ↦ (sub_eq_zero.trans (fixed x)),?_,?_⟩
  · intro y; choose a ha using fun n ↦ solveCoeff hq (1:E) (y.coeff n)
    exact ⟨PowerSeries.mk a,by ext n; rw [map_sub,sc,PowerSeries.coeff_mk,ha]; ring⟩
  · intro u
    have u0 := (u.isUnit.map (PowerSeries.constantCoeff : PowerSeries E →+* E)).ne_zero
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (u.val.coeff 0) (Nat.sub_pos_of_lt hq)
    have cn : c≠0 := fun e ↦ u0 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,← hc,e,zero_pow (by omega : q-1≠0)])
    let b := recCoeff hq u.val c; let x := PowerSeries.mk b
    have bz : b 0=c := by change recCoeff hq u.val c 0=c; rw [recCoeff,ite_eq_left_iff.mpr]; simp
    have unit : IsUnit x := PowerSeries.isUnit_iff_constantCoeff.mpr (by
      simpa [x,bz,← PowerSeries.coeff_zero_eq_constantCoeff_apply] using cn)
    refine ⟨unit.unit,div_eq_iff_eq_mul.mpr (Units.ext ?_)⟩
    change s (unit.unit.val)=u.val*unit.unit.val; rw [IsUnit.unit_spec,mul_comm]; ext n
    rw [sc,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]; simp only [x,PowerSeries.coeff_mk,Nat.sub_self]
    rcases n with _|n
    · rw [bz,show c^q=c^(q-1)*c from by rw [← pow_succ,Nat.sub_add_cancel hq.le],hc]
      simp [mul_comm]
    · have e := (solveCoeff hq (u.val.coeff 0)
        (∑ i : Fin (n+1), b i.val*u.val.coeff (n+1-i.val))).choose_spec
      have step : b (n+1)=(solveCoeff hq (u.val.coeff 0)
        (∑ i : Fin (n+1), b i.val*u.val.coeff (n+1-i.val))).choose := by
        unfold b; rw [recCoeff]; simp only [Nat.add_one_ne_zero,ite_false]
      rw [step,e]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ b i*u.val.coeff (n+1-i))]; ring
  · intro u; rw [div_eq_one]; constructor
    · intro h; obtain ⟨v,hv⟩ := (fixed u.val).mp (congrArg Units.val h)
      have hi : S (u⁻¹)=u⁻¹ := by rw [map_inv,h]
      obtain ⟨w,hw⟩ := (fixed (u⁻¹).val).mp (congrArg Units.val hi)
      refine ⟨⟨v,w,inj (by rw [map_mul,hv,hw,Units.mul_inv,map_one]),
        inj (by rw [map_mul,hv,hw,Units.inv_mul,map_one])⟩,Units.ext hv⟩
    · rintro ⟨v,rfl⟩; exact Units.ext ((fixed (j v.val)).mpr ⟨v.val,rfl⟩)

end MathlibExt.NumberTheory
