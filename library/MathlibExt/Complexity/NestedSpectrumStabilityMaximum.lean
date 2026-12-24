/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A nested Walsh spectrum maximizes stability at fixed ordered influences.**
Write the nonincreasing desired influences as $p(1),\ldots,p(n)$ with $p(0)=1$ and
$p(n+1)=0$. At unit mean square the largest stability is
$1-(1-r)\sum_{i=0}^{n-1} r^i p(i+1)$ for $0<r<1$. A maximizing spectrum puts squared
mass $p(j)-p(j+1)$ on the first $j$ coordinates. Equality requires that every occupied
label be an initial segment of the given order.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, expresses stability by the level weights; Theorem
2.20, p. 48, expresses an influence through the labels containing a given coordinate.
Maximization at prescribed ordered coordinate influences, with a nested-spectrum construction
and equality criterion, is proved here. -/
theorem nested_spectrum_stability_maximum {n : ℕ} (p : ℕ → ℝ) (start : p 0 = 1)
    (last : p (n + 1) = 0) (decr : ∀ j ≤ n, p (j + 1) ≤ p j) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let P := fun j : ℕ => univ.filter fun i : Fin n => i.val < j
    let ok := fun f : BoolCube n → ℝ => (𝔼 x,f x^2)=1 ∧ ∀ i,boolInfluence f i=p (i.val+1)
    let best := 1-(1-r)*(∑ i : Fin n,r^i.val*p (i.val+1))
    IsGreatest {s : ℝ | ∃ f,ok f ∧ boolNoiseStab r f=s} best ∧
      ∀ f,ok f → (boolNoiseStab r f=best ↔ ∀ S,boolFourierCoeff n f S≠0 → S=P S.card) := by
  classical
  intro P ok best
  have size j (hj : j≤n) : (P j).card=j := by
    by_cases h : j<n
    · let i : Fin n := ⟨j,h⟩; have eq : P j=Iio i := by ext; simp [P,i,Fin.lt_def]
      rw [eq,Fin.card_Iio]
    · have e : j=n := by omega
      have q : P j=univ := eq_univ_of_forall (fun i => by simp [P,e]); rw [q]; simpa using e.symm
  let D := fun S : Finset (Fin n) => 1-r^S.card-(1-r)*(∑ i∈S,r^i.val)
  have geom j (hj : j≤n) : (∑ i∈P j,r^i.val)*(1-r)=1-r^j := by
    induction j with
    | zero => simp [P]
    | succ j ih =>
      let i : Fin n := ⟨j,hj⟩
      have eq : P (j+1)=insert i (P j) := by ext z; simp [P,i,Fin.ext_iff]; omega
      rw [eq,sum_insert (by simp [P,i]),add_mul,ih (by omega),pow_succ]; dsimp [i]; ring
  have slack (S : Finset (Fin n)) : 0≤D S ∧ (D S=0 ↔ S=P S.card) := by
    induction S using Finset.induction_on_max with
    | empty => simp [D,P]
    | insert i S small ih =>
      have sub : S⊆Iio i := fun j hj => mem_Iio.mpr (small j hj)
      have sz : S.card ≤ i.val := (card_le_card sub).trans_eq (Fin.card_Iio i)
      have miss : i∉S := fun h => (lt_irrefl i) (small i h)
      have powle : r^i.val ≤ r^S.card := (pow_right_strictAnti₀ hr.1 hr.2).antitone sz
      have recu : D (insert i S)=D S+(1-r)*(r^S.card-r^i.val) := by
        dsimp only [D]; rw [card_insert_of_notMem miss,sum_insert miss,pow_succ]; ring
      refine ⟨recu ▸ add_nonneg ih.1 (mul_nonneg (sub_nonneg.mpr hr.2.le)
        (sub_nonneg.mpr powle)),⟨?_,?_⟩⟩
      · intro z; have eq : S.card=i.val := by
          by_contra ne; have less := (pow_right_strictAnti₀ hr.1 hr.2) (lt_of_le_of_ne sz ne)
          linarith only [z,recu,ih.1,mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr less)]
        have same : S=Iio i := eq_of_subset_of_card_le sub (by simp [Fin.card_Iio,eq])
        rw [card_insert_of_notMem miss,eq,same]; ext j; simp [P]
      · intro pre; have g := geom (insert i S).card (by simpa using card_le_univ (insert i S))
        rw [←pre] at g; dsimp only [D]; linarith only [g]
  let W := fun S : Finset (Fin n) => if S=P S.card then p S.card-p (S.card+1) else 0
  let g := fun x => ∑ S,Real.sqrt (W S)*cubeChi n S x
  have cf S : boolFourierCoeff n g S^2=W S := by
    rw [show boolFourierCoeff n g S=Real.sqrt (W S) from boolFourierCoeff_sum_mul_cubeChi ..]
    apply Real.sq_sqrt; dsimp only [W]; split_ifs
    · exact sub_nonneg.mpr (decr _ (by simpa using card_le_univ S))
    · rfl
  have collapse (F : Finset (Fin n) → ℝ) : (∑ S,W S*F S)=∑ j∈range (n+1),(p j-p (j+1))*F (P j) := by
    let J := range (n+1); have sub : J.image P⊆univ := subset_univ _
    have outside S (_ : S∈univ) (ne : S∉J.image P) : W S*F S=0 := by
      have z : S≠P S.card := fun h => ne (mem_image.mpr ⟨_,
        mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ S)),h.symm⟩)
      simp [W,z]
    rw [←sum_subset sub outside]
    have co j (hj : j∈J) := size j (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [sum_image (fun j hj k hk eq => by simpa [co j hj,co k hk] using congrArg card eq)]
    apply sum_congr rfl; intro j hj; simp [W,size j (by have := mem_range.mp hj; omega)]
  have total m : (∑ j∈range m,(p j-p (j+1)))=p 0-p m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; ring
  have tail (i m : ℕ) : (∑ j∈range m,if i<j then p j-p (j+1) else 0)=
      if i<m then p (i+1)-p m else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih]; rcases lt_trichotomy i m with l|l|l <;>
        simp [l,show i<m+1 ↔ i≤m by omega] <;> grind
  have okg : ok g := by
    constructor
    · rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [cf]
      have v := collapse (fun _ => 1); simpa [total,start,last] using v
    · intro i; rw [boolInfluence_eq_sum_sq,sum_filter]; simp_rw [cf]
      have v := collapse (fun S => if i∈S then 1 else 0)
      simpa [mul_ite,P,tail,last,i.isLt] using v
  have compare f (h : ok f) : boolNoiseStab r f≤best ∧
      (boolNoiseStab r f=best ↔ ∀ S,boolFourierCoeff n f S≠0 → S=P S.card) := by
    let e := fun S => boolFourierCoeff n f S^2
    have mass : (∑ S,e S)=1 := (expect_sq_eq_sum_boolFourierCoeff_sq f).symm.trans h.1
    have inf i : (∑ S : Finset (Fin n),if i∈S then e S else 0)=p (i.val+1) := by
      simpa [e,←sum_filter,←boolInfluence_eq_sum_sq] using h.2 i
    have mix : (∑ S : Finset (Fin n),e S*(∑ i∈S,r^i.val))=∑ i : Fin n,r^i.val*p (i.val+1) := by
      simp_rw [mul_sum]
      have row S : (∑ i∈S,e S*r^i.val)=∑ i : Fin n,r^i.val*(if i∈S then e S else 0) := by
        simp [mul_ite,mul_comm]
      simp_rw [row]; rw [sum_comm]; simp_rw [←mul_sum,inf]
    have gap : (∑ S,e S*D S)=best-boolNoiseStab r f := by
      have row S : e S*D S=e S-r^S.card*e S-(1-r)*(e S*(∑ i∈S,r^i.val)) := by dsimp [D]; ring
      simp_rw [row,sum_sub_distrib,←mul_sum,mass,mix]; rw [boolNoiseStab_eq_sum]
      dsimp [e,best]; ring
    have pos S : 0≤e S*D S := mul_nonneg (sq_nonneg _) (slack S).1
    refine ⟨by linarith only [sum_nonneg (s := univ) (fun S _ => pos S),gap],⟨?_,?_⟩⟩
    · intro hit S ne; rw [hit,sub_self,sum_eq_zero_iff_of_nonneg fun S _ => pos S] at gap
      exact (slack S).2.mp ((mul_eq_zero.mp (gap S (mem_univ _))).resolve_left (pow_ne_zero 2 ne))
    · intro h
      have z : (∑ S,e S*D S)=0 := sum_eq_zero (fun S _ => by
        by_cases ne : boolFourierCoeff n f S=0
        · simp [e,ne]
        · rw [(slack S).2.mpr (h S ne),mul_zero])
      linarith only [gap,z]
  refine ⟨⟨⟨g,okg,(compare g okg).2.mpr ?_⟩,fun _ ⟨f,h,e⟩ => e ▸ (compare f h).1⟩,
    fun f h => (compare f h).2⟩
  intro S ne; by_contra h; apply (pow_ne_zero 2 ne)
  exact (cf S).trans (ite_eq_right h)

end BooleanCube
