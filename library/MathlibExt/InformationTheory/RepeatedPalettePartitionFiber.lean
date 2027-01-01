/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def ledger {A D : Type*} [Fintype A] (M : A → Finset D) :
    (A → ℝ) →ₗ[ℝ] (A → ℝ) := by
  classical
  exact { toFun := fun x i => ∑ j,if M j⊆M i then x j else 0
          map_add' := by intro x y; funext i; dsimp; rw [← Finset.sum_add_distrib]
                         apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
          map_smul' := by intro r x; funext i; dsimp; rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp }

private theorem ledger_inj {A D : Type*} [Fintype A] (M : A → Finset D)
    (inj : Function.Injective M) :
    Function.Injective (ledger M) := by
  classical
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']; intro x hx; by_contra ne
  obtain ⟨a,na⟩ : ∃ a,x a≠0 := by by_contra! e; exact ne (funext e)
  let S := Finset.univ.filter fun i => x i≠0
  obtain ⟨i,hi,least⟩ := Finset.exists_min_image S (fun j => (M j).card) ⟨a,by simp [S,na]⟩
  have val := congrFun hx i; change (∑ j,if M j⊆M i then x j else 0)=0 at val
  rw [Finset.sum_eq_single i] at val
  · exact (Finset.mem_filter.mp hi).2 (by simpa using val)
  · intro j _ diff; split_ifs with sub; swap; · rfl
    by_contra nz; have ord := least j (by simp [S,nz])
    have e := Finset.eq_of_subset_of_card_le sub ord
    exact diff (inj e)
  · simp

/-- **Which hidden equality patterns can a repeated-paint transcript identify?**

Let the sites $I$, the passes $K$, the colors $L$, the outputs $J$ and the catalogue $A$ be
finite. Each $a \in A$ has a mask $M_a$, a set of ordered pairs of sites, and distinct elements
of $A$ have distinct masks. Each output $j$ gives a color to every site on every pass. Its exact
agreement mask consists of the pairs of sites whose colors are equal on every pass, and it equals
the catalogue mask $M_{\kappa(j)}$ for a given $\kappa(j) \in A$. A mask $M_a$ is compatible
with output $j$ when every pair in $M_a$ has equal colors on every pass of $j$. Each output has a
weight $t_j > 0$, and every mask is compatible with some output. Let $Z_a$ be the total weight
of the outputs compatible with $M_a$. For a nonnegative $w : A \to \mathbb{R}$ with sum one,
output $j$ gets probability
$P_w(j) = \sum_a w_a t_j / Z_a$, the sum running over the $a$ with $M_a$ compatible with $j$. Fix
$p$ with positive entries summing to $1$. Then:

1. every $q$ with positive entries summing to $1$ and $P_q = P_p$ equals $p$ if and only if
   every catalogue mask is the exact agreement mask of some output;
2. if every assignment of colors to the sites on each pass is the coloring of some output, then a
   catalogue mask $M_a$ that consists of the pairs of sites with equal labels under a surjective
   labeling of the sites by $m$ values is the exact agreement mask of some output if and only if
   $m \le |L|^{|K|}$;
3. let $S_w(i) = \sum_{a : M_a \subseteq M_i} w_a / Z_a$. If no output $j$ has $\kappa(j) = h$,
   then some $q \ne p$ with positive entries summing to $1$ has $P_q = P_p$, and
   $S_q(i) = S_p(i)$ exactly for $i \ne h$.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §2.4, p. 29, for channels specified by conditional laws.
Proved here: the exact-mask criterion and the localized physical ambiguity after normalization.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem repeated_palette_partition_fiber {A I J K L : Type*} [Fintype A] [Fintype I]
    [Fintype J] [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq L]
    (M : A → Finset (I × I))
    (inj : Function.Injective M) (paint : J → K → I → L) (key : J → A)
    (exactMask : ∀ j, M (key j) = Finset.univ.filter fun z => ∀ k, paint j k z.1 = paint j k z.2)
    (t : J → ℝ) (pos : ∀ j, 0 < t j) (live : ∀ i, ∃ j, M i ⊆ M (key j))
    (p : A → ℝ) (positive : ∀ i, 0 < p i) (norm : ∑ i, p i = 1) :
    let fit := fun i j => ∀ z∈M i,∀ k,paint j k z.1=paint j k z.2
    let Z := fun i => ∑ j,if fit i j then t j else 0
    let sumAt := fun (w : A → ℝ) i => ∑ a,if M a⊆M i then w a/Z a else 0
    let obs := fun (w : A → ℝ) j => ∑ a,if fit a j then w a*t j/Z a else 0
    ((∀ q : A → ℝ,(∀ i,0 < q i) → (∑ i,q i)=1 → (∀ j,obs p j=obs q j) → p=q) ↔
      Function.Surjective key) ∧
    ((∀ table : K → I → L,∃ j,paint j=table) → ∀ a (m : ℕ) (lab : I → Fin m),
      Function.Surjective lab → M a=Finset.univ.filter (fun z => lab z.1=lab z.2) →
      ((∃ j,key j=a) ↔ m≤(Fintype.card L)^(Fintype.card K))) ∧
    (∀ h,(∀ j,key j≠h) → ∃ q : A → ℝ,(∀ i,0 < q i) ∧ (∑ i,q i)=1 ∧ p≠q ∧
      (∀ j,obs p j=obs q j) ∧ ∀ i,(sumAt p i=sumAt q i ↔ i≠h)) := by
  classical
  let fit := fun (i : A) (j : J) => ∀ z∈M i,∀ k,paint j k z.1=paint j k z.2
  let Z := fun i => ∑ j,if fit i j then t j else 0
  let S := fun (w : A → ℝ) i => ∑ a,if M a⊆M i then w a/Z a else 0
  let O := fun (w : A → ℝ) j => ∑ a,if fit a j then w a*t j/Z a else 0
  have iff' (i j) : fit i j ↔ M i⊆M (key j) := by rw [exactMask]; simp [fit,Finset.subset_iff]
  have zp (i) : 0 < Z i := by
    obtain ⟨j,h⟩ := live i; have f := (iff' i j).mpr h
    have nn (k : J) (_ : k∈Finset.univ) : 0≤(if fit i k then t k else 0) := by
      split_ifs <;> first | exact (pos _).le | rfl
    have ub := Finset.single_le_sum nn (Finset.mem_univ j)
    have lt : 0 < (if fit i j then t j else 0) := by simpa [f] using pos j
    exact lt.trans_le ub
  have rep (w j) : O w j=t j*S w (key j) := by
    dsimp [O,S]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    by_cases g : fit i j
    · simp [g,(iff' i j).mp g]; ring
    · simp [g,mt (iff' i j).mpr g]
  have localized (h) (absent : ∀ j,key j≠h) : ∃ q : A → ℝ,(∀ i,0 < q i) ∧ (∑ i,q i)=1 ∧
      p≠q ∧ (∀ j,O p j=O q j) ∧ ∀ i,(S p i=S q i ↔ i≠h) := by
    have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=ledger M) rfl).mp
      (ledger_inj M inj)
    obtain ⟨z,zeta⟩ := onto (fun i => if i=h then (1:ℝ) else 0)
    have change' (i) : (∑ a,if M a⊆M i then z a else 0)=if i=h then 1 else 0  := by
      rw [← congrFun zeta i]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> rfl
    let D := fun a => Z a*z a
    have total : ∑ a,D a=0 := by
      dsimp [D,Z]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      have e : (∑ a,(if fit a j then t j else 0)*z a)=t j*∑ a,if M a⊆M (key j) then z a else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; by_cases f : fit a j
        · simp [f,(iff' a j).mp f]
        · simp [f,mt (iff' a j).mpr f]
      rw [e,change']; simp [absent j]
    let m := 1+∑ i,|D i|/p i
    have nn (i : A) (_ : i∈Finset.univ) := div_nonneg (abs_nonneg (D i)) (positive i).le
    have mp : 0 < m := by have := Finset.sum_nonneg nn; dsimp [m]; linarith
    let q := fun i => p i+D i/m
    have qp (i) : 0 < q i := by
      have u := Finset.single_le_sum nn (Finset.mem_univ i)
      have ub : |D i|<m*p i := (div_lt_iff₀ (positive i)).mp (by dsimp [m]; linarith only [u])
      have lo : -p i < D i/m := (lt_div_iff₀ mp).mpr (by nlinarith only [ub,neg_abs_le (D i)])
      dsimp [q]; linarith only [lo]
    have diff (i) : S q i=S p i+(if i=h then 1 else 0)/m := by
      rw [← change',Finset.sum_div,← Finset.sum_add_distrib]; dsimp only [S,q,D]
      apply Finset.sum_congr rfl; intro a _; split_ifs <;> field_simp [(zp a).ne',mp.ne']; ring
    have nz : S q h≠S p h := by rw [diff]; simp [mp.ne']
    refine ⟨q,qp,by simp [q,Finset.sum_add_distrib,← Finset.sum_div,total,norm],?_,?_,?_⟩
    · intro e; exact nz (congrArg (fun w => S w h) e.symm)
    · intro j; rw [rep,rep,diff]; simp [absent j]
    · intro i; by_cases eq : i=h
      · subst i; simp [nz.symm]
      · simp [diff,eq]
  have resolution (full : ∀ table : K → I → L,∃ j,paint j=table) (a : A) (m : ℕ)
      (lab : I → Fin m) (onto : Function.Surjective lab)
      (mask : M a=Finset.univ.filter (fun z => lab z.1=lab z.2)) :
      (∃ j,key j=a) ↔ m≤(Fintype.card L)^(Fintype.card K) := by
    constructor
    · rintro ⟨j,hj⟩; let lift := Function.surjInv onto
      have rep (x : Fin m) : lab (lift x)=x := Function.rightInverse_surjInv onto x
      let word := fun x k => paint j k (lift x)
      have iso : Function.Injective word := by
        intro x y e
        have mem : (lift x,lift y)∈M (key j) := by
          rw [exactMask]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k => congrFun e k⟩
        rw [hj,mask] at mem; simpa only [rep] using (Finset.mem_filter.mp mem).2
      simpa using Fintype.card_le_of_injective word iso
    · intro le; obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m) (β:=K → L)
        (by simpa using le)
      obtain ⟨j,hj⟩ := full (fun k i => emb (lab i) k)
      refine ⟨j,inj ?_⟩; rw [exactMask,mask]; ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hj]
      exact ⟨fun h => emb.injective (funext h),fun e k => congrArg (fun v => emb v k) e⟩
  refine ⟨⟨?_,?_⟩,resolution,localized⟩
  · intro uniq h; by_contra! absent; obtain ⟨q,qp,sum,ne,eq,_⟩ := localized h absent
    exact ne (uniq q qp sum eq)
  · intro onto q _ _ eq; have h (i) : S p i=S q i := by
      obtain ⟨j,rfl⟩ := onto i; have e := eq j; change O p j=O q j at e; rw [rep,rep] at e
      exact mul_left_cancel₀ (pos j).ne' e
    have v := ledger_inj M inj (a₁:=fun i => p i/Z i) (a₂:=fun i => q i/Z i)
      (funext fun i => by simpa [ledger,S] using h i)
    funext i; exact (div_left_inj₀ (zp i).ne').mp (congrFun v i)

end InformationTheory
