/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

private def oddSet {m j : ℕ} (t : Fin j → Fin m) :=
  univ.filter (fun i => Odd (univ.filter (fun k => t k=i)).card)

private theorem compress {m j : ℕ} (t : Fin j → Fin m) (g : Fin m → ℝ) (one : ∀ i, g i * g i = 1) :
    (∏ k,g (t k))=∏ i∈oddSet t,g i := by
  rw [←prod_fiberwise' univ t g]; dsimp only [oddSet]; rw [prod_filter]; apply prod_congr rfl
  intro i _; rw [prod_const]; let r := (univ.filter (fun k => t k=i)).card
  change g i^r=if Odd r then g i else 1
  by_cases h : Odd r
  · rw [ite_eq_left h]; obtain ⟨a,ha⟩ := h; rw [ha,pow_succ,pow_mul]; simp [pow_two,one i]
  · rw [ite_eq_right h]; obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp h
    rw [ha,←two_mul,pow_mul]; simp [pow_two,one i]

/-- **The least order with unequal moments is the shortest dependency size, if one exists.**
Form one positively weighted sum of specified Walsh characters of uniform independent
bits. Compare its scalar moments with those for the same weights on independent fair
signs. Every moment of the parity score is at least its independent counterpart. All
moments through order $d$ agree if and only if no nonempty group of at most $d$ of the
listed characters has identically unit product. Repeated and constant characters are
allowed; positivity of every weight prevents an actual dependency being hidden.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.37(a), p. 277, asks for an even-moment expansion of a
homogeneous Walsh score. The identification of the first discrepant power of a positively
weighted score is proved here. -/
theorem parity_score_moment_horizon {n m : ℕ} (A : Fin m → Finset (Fin n)) (w : Fin m → ℝ)
    (pos : ∀ i, 0 < w i) (d : ℕ) :
    let M := fun j : ℕ => 𝔼 x : BoolCube n,(∑ i,w i*cubeChi n (A i) x)^j
    let I := fun j : ℕ => 𝔼 x : BoolCube m,(∑ i,w i*cubeVal (x i))^j
    (∀ j,I j≤M j) ∧ ((∀ j≤d,M j=I j) ↔ ∀ S : Finset (Fin m), S.Nonempty → S.card≤d →
      ∃ x : BoolCube n, (∏ i∈S,cubeChi n (A i) x)≠1) := by
  classical
  intro M I
  let g := fun (S : Finset (Fin m)) (x : BoolCube n) => ∏ i∈S,cubeChi n (A i) x
  let dep := fun S => ∀ x,g S x=1
  have avg S : (𝔼 x,g S x)=if dep S then 1 else 0 := by
    split_ifs with h
    · have z : ∀ x,g S x=1 := h
      simp only [z,expect_const univ_nonempty]
    · obtain ⟨y,ne⟩ : ∃ y,g S y≠1 := not_forall.mp h
      have hom x : g S (cubeMul x y)=g S x*g S y := by
        simp only [g,cubeChi_cubeMul,prod_mul_distrib]
      have e := expect_comp_cubeMul (g S) y; simp_rw [hom,←expect_mul] at e
      have z : (𝔼 x,g S x)*(g S y-1)=0 := by linarith only [e]
      exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne)
  have independent S : (𝔼 x : BoolCube m, ∏ i∈S,cubeVal (x i))=if S=∅ then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card]; change (∑ x,cubeChi m S x)/_= _
    rw [sum_cubeChi_eq_ite,card_boolCube]; split_ifs <;> simp
  let W := fun {j : ℕ} (t : Fin j → Fin m) => ∏ k,w (t k)
  let price := fun {j : ℕ} (t : Fin j → Fin m) => if oddSet t≠∅ ∧ dep (oddSet t) then W t else 0
  have expand {h : ℕ} (G : Fin m → BoolCube h → ℝ) (hs : ∀ i x,G i x*G i x=1) j :
      (𝔼 x : BoolCube h,(∑ i,w i*G i x)^j)=
        ∑ t : Fin j → Fin m,W t*(𝔼 x : BoolCube h,∏ i∈oddSet t,G i x) := by
    simp_rw [Fintype.sum_pow,prod_mul_distrib,expect_sum_comm]; apply sum_congr rfl; intro t _
    rw [mul_expect]; apply expect_congr rfl; intro x _
    rw [compress t (fun i => G i x) (fun i => hs i x)]
  have diff j : M j-I j=∑ t : Fin j → Fin m,price t := by
    dsimp only [M,I]; rw [expand (fun i => cubeChi n (A i)) (fun i x => cubeChi_mul_self ..),
      expand (fun i x => cubeVal (x i)) (fun i x => cubeVal_mul_self _),←sum_sub_distrib]
    apply sum_congr rfl; intro t _; change W t*(𝔼 x,g (oddSet t) x)-_= _
    rw [avg,independent]; dsimp only [price]; by_cases e : oddSet t=∅
    · have h : dep ∅ := by simp [dep,g]
      simp [e,h]
    · by_cases h : dep (oddSet t) <;> simp [e,h]
  have pw {j} (t : Fin j → Fin m) : 0<W t := prod_pos (fun i _ => pos (t i))
  have nn {j} (t : Fin j → Fin m) : 0≤price t := by
    dsimp only [price]; split_ifs <;> first | exact (pw t).le | rfl
  have size {j} (t : Fin j → Fin m) : (oddSet t).card≤j := by
    have sub : oddSet t⊆univ.image t := by
      intro i hi; by_contra none; have empty : (univ.filter (fun k => t k=i))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro k hk
        exact none (mem_image.mpr ⟨_,mem_univ _,(mem_filter.mp hk).2⟩)
      have u := (mem_filter.mp hi).2; simp [empty] at u
    exact (card_le_card sub).trans (card_image_le.trans_eq (by simp))
  refine ⟨fun j => sub_nonneg.mp ((diff j).symm ▸ sum_nonneg (fun i _ => nn i)),⟨?_,?_⟩⟩
  · intro all S ns sm; by_contra! bad
    let e := S.orderIsoOfFin rfl
    let t := fun k : Fin S.card => (e k:Fin m)
    have identity : oddSet t=S := by
      ext i; by_cases hi : i∈S
      · obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
        have cell : univ.filter (fun l => t l=i)={k} := by
          ext l; simp only [mem_filter,mem_univ,true_and,mem_singleton]; constructor
          · intro same; apply e.injective; apply Subtype.ext; simpa [hk] using same
          · rintro rfl; exact congrArg Subtype.val hk
        simp [oddSet,cell,hi]
      · have none l : t l≠i := fun h => hi (h ▸ (e l).property); simp [oddSet,hi,none]
    have z := diff S.card; rw [all _ sm,sub_self] at z
    have eq := (sum_eq_zero_iff_of_nonneg (fun s _ => nn s)).mp z.symm t (mem_univ _)
    have h : dep S := bad
    change (if oddSet t≠∅ ∧ dep (oddSet t) then W t else 0)=0 at eq
    have yes : oddSet t≠∅ ∧ dep (oddSet t) := by rw [identity]; exact ⟨ns.ne_empty,h⟩
    rw [ite_eq_left yes] at eq
    exact (pw t).ne' eq
  · intro all j hj; apply sub_eq_zero.mp; rw [diff]; apply sum_eq_zero; intro t _
    dsimp only [price]; apply ite_eq_right; rintro ⟨ne,h⟩
    obtain ⟨x,nx⟩ := all (oddSet t) (nonempty_iff_ne_empty.mpr ne) ((size t).trans hj)
    exact nx (h x)

end BooleanCube
