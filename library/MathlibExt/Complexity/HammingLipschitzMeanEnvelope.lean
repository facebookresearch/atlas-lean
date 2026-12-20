/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Hamming-Lipschitz observations determine an exact interval of possible cube means.**
Let `A` be a nonempty set of points of the cube and let `f` be real observations on `A` that are
1-Lipschitz for the Hamming distance: $|f(a)-f(b)|\le d(a,b)$ for $a,b\in A$. Put
$U(x)=\min_{a\in A}(f(a)+d(x,a))$ and $L(x)=\max_{a\in A}(f(a)-d(x,a))$. Then `U` and `L` are
1-Lipschitz extensions of `f` to the whole cube (functions agreeing with `f` on `A` and satisfying
$|h(x)-h(y)|\le d(x,y)$ everywhere), and the set of uniform means of such 1-Lipschitz extensions
is exactly the closed interval from the mean of `L` to the mean of `U`. Half the length of this
interval is at most the uniform mean of the Hamming distance to `A`, with equality when `f` is
zero on `A`; so zero observations on `A` attain the bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.53, pp. 65–66, uses the Hamming metric on the discrete cube.
The sharp interval of possible uniform means for Lipschitz data on a nonempty observed set, and
the worst-case radius equal to the average distance to the set, are proved here; they are not
claims of the exercise. -/
theorem hamming_lipschitz_mean_envelope {n : ℕ} (A : Finset (BoolCube n)) (ne : A.Nonempty)
    (f : BoolCube n → ℝ) (hf : ∀ a ∈ A, ∀ b ∈ A, |f a - f b| ≤ (hammingDist a b : ℝ)) :
    let d := fun x y : BoolCube n => (hammingDist x y:ℝ)
    let U := fun x => A.inf' ne (fun a => f a+d x a)
    let L := fun x => A.sup' ne (fun a => f a-d x a)
    let net := fun x => A.inf' ne (fun a => d x a)
    let ok := fun h : BoolCube n → ℝ => (∀ x y,|h x-h y|≤d x y) ∧ ∀ x∈A,h x=f x
    ok U ∧ ok L ∧ {s : ℝ | ∃ h,ok h ∧ (𝔼 x,h x)=s}=Set.Icc (𝔼 x,L x) (𝔼 x,U x) ∧
      ((𝔼 x,U x)-(𝔼 x,L x))/2 ≤ (𝔼 x,net x) ∧
      ((∀ a∈A,f a=0) → ((𝔼 x,U x)-(𝔼 x,L x))/2=(𝔼 x,net x)) := by
  classical
  intro d U L net ok
  have tri x y z : d x z ≤ d x y+d y z := by
    dsimp only [d]; exact_mod_cast hammingDist_triangle x y z
  have sym x y : d x y=d y x := by rw [show d x y=(hammingDist x y:ℝ) from rfl,hammingDist_comm]
  have diag x : d x x=0 := by simp [d]
  have vals x : (∀ a∈A,U x ≤ f a+d x a ∧ f a-d x a ≤ L x) ∧
      (∃ a∈A,U x=f a+d x a) ∧ (∃ a∈A,L x=f a-d x a) ∧ ∃ a∈A,net x=d x a := by
    exact ⟨fun a ha => ⟨inf'_le (fun a => f a+d x a) ha,le_sup' (fun a => f a-d x a) ha⟩,
      exists_mem_eq_inf' ne _,exists_mem_eq_sup' ne _,exists_mem_eq_inf' ne _⟩
  have osU x y : U x ≤ U y+d x y := by
    obtain ⟨a,ha,e⟩ := (vals y).2.1; rw [e]; linarith only [(vals x).1 a ha |>.1,tri x y a]
  have osL x y : L x ≤ L y+d x y := by
    obtain ⟨a,ha,e⟩ := (vals x).2.2.1; rw [e]
    linarith only [(vals y).1 a ha |>.2,tri y x a,sym x y]
  have lip (h : BoolCube n → ℝ) (os : ∀ x y,h x≤h y+d x y) x y : |h x-h y|≤d x y :=
    abs_le.mpr ⟨by linarith only [os y x,sym x y],by linarith only [os x y]⟩
  have upper : ok U := by
    refine ⟨lip U osU,?_⟩; intro x hx; obtain ⟨a,ha,e⟩ := (vals x).2.1
    have v := (abs_le.mp (hf x hx a ha)).2; change f x-f a≤d x a at v
    linarith only [v,e,(vals x).1 x hx |>.1,diag x]
  have lower : ok L := by
    refine ⟨lip L osL,?_⟩; intro x hx; obtain ⟨a,ha,e⟩ := (vals x).2.2.1
    have v := (abs_le.mp (hf x hx a ha)).1; change -d x a≤f x-f a at v
    linarith only [v,e,(vals x).1 x hx |>.2,diag x]
  have edge x : U x-L x ≤ 2*net x := by
    obtain ⟨a,ha,e⟩ := (vals x).2.2.2; linarith only [e,(vals x).1 a ha |>.1,(vals x).1 a ha |>.2]
  refine ⟨upper,lower,?_,?_,?_⟩
  · ext s; constructor
    · rintro ⟨h,hv,rfl⟩; constructor <;> apply expect_le_expect <;> intro x _
      · obtain ⟨a,ha,e⟩ := (vals x).2.2.1; rw [e,←hv.2 a ha]
        exact (by linarith only [(abs_le.mp (hv.1 x a)).1])
      · obtain ⟨a,ha,e⟩ := (vals x).2.1; rw [e,←hv.2 a ha]; linarith only [(abs_le.mp (hv.1 x a)).2]
    · rintro ⟨lo,hi⟩; let u := 𝔼 x,U x; let l := 𝔼 x,L x
      change l≤s at lo; change s≤u at hi; by_cases eq : u=l
      · exact ⟨L,lower,by change l=s; linarith⟩
      let t := (s-l)/(u-l)
      have pos : 0<u-l := sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) (Ne.symm eq))
      have t0 : 0≤t := div_nonneg (sub_nonneg.mpr lo) pos.le
      have t1 : t≤1 := (div_le_one pos).mpr (by linarith)
      refine ⟨fun x => t*U x+(1-t)*L x,⟨?_,?_⟩,?_⟩
      · apply lip; intro x y; nlinarith only [mul_le_mul_of_nonneg_left (osU x y) t0,
          mul_le_mul_of_nonneg_left (osL x y) (sub_nonneg.mpr t1)]
      · intro x hx; dsimp only; rw [upper.2 x hx,lower.2 x hx]; ring
      · rw [expect_add_distrib,←mul_expect,←mul_expect]; change t*u+(1-t)*l=s
        have e := div_mul_cancel₀ (s-l) pos.ne'; change t*(u-l)=_ at e; linarith only [e]
  · have h := expect_le_expect (s := univ) (fun x _ => edge x)
    rw [expect_sub_distrib,←mul_expect] at h; linarith
  · intro zero; have exactGap x : U x-L x=2*net x := by
      obtain ⟨a,ha,e⟩ := (vals x).2.1; obtain ⟨b,hb,v⟩ := (vals x).2.2.1
      obtain ⟨z,hz,w⟩ := (vals x).2.2.2
      have da : net x≤d x a := inf'_le _ ha; have db : net x≤d x b := inf'_le _ hb
      linarith only [e,v,w,zero a ha,zero b hb,zero z hz,da,db,
        (vals x).1 z hz |>.1,(vals x).1 z hz |>.2]
    have e := expect_congr (s := univ) rfl (fun x _ => exactGap x)
    rw [expect_sub_distrib,←mul_expect] at e; linarith

end BooleanCube
