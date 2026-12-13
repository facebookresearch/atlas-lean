/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

/-- **A redraw lottery can match successive draws at one prize count but not two.**
Compare drawing names successively in proportion to remaining weights with drawing a full
independent group and restarting it on any duplicate. Allow the redraw lottery to change
its weights. In the successive pair law for four named entries, two disjoint unequal-weight
pairs already rule out a redraw fit: dividing pair masses by their two name weights must
leave a product table. With one exceptional name of weight $t>0$ and $n$ names of weight
one, let $A_k$ be the reciprocal probability of avoiding that name in $k$ successive
prizes. For every $1\le k\le n$ exactly one positive redraw weight on that name matches
the inclusion chance; by symmetry this matches the entire unordered group law. The fitted
weight strictly increases with the number of prizes if $t>1$, strictly decreases if
$t<1$, and is always one otherwise. Thus recalibrating at any one depth systematically
misses every larger depth, not merely the next pair or triple.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite choices for the
redraw model. The cross-mechanism calibration and depth distinction are local. -/
theorem redraw_lottery_depth_alias (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (pt : 0 < t) :
    let A := fun k => ∏ j∈range k,((n:ℝ)-j+t)/((n:ℝ)-j)
    let avoid := fun (s : ℝ) (k : ℕ) => ((n:ℝ)-k+1)/((n:ℝ)-k+1+k*s)
    (∀ (p x : Fin 4 → ℝ),(∀ i,p i∈Ioo (0:ℝ) 1) →
      (∀ i j,i≠j → (p i*p j)*(1/(1-p i)+1/(1-p j))=x i*x j) →
      (p 0=p 1 ∨ p 2=p 3) ∧ (p 0=p 2 ∨ p 1=p 3) ∧ (p 0=p 3 ∨ p 1=p 2)) ∧
      ∃ R : ℕ → ℝ, (∀ k,1≤k → k≤n → 0<R k ∧ ∀ s>0,(avoid s k=1/A k ↔ s=R k)) ∧
        (1<t → StrictMonoOn R (Set.Icc 1 n)) ∧ (t<1 → StrictAntiOn R (Set.Icc 1 n)) ∧
        (t=1 → ∀ k∈Set.Icc 1 n,R k=1) ∧
        ((∃ s>0,avoid s 1=1/A 1 ∧ avoid s 2=1/A 2) ↔ t=1) := by
  classical
  intro A avoid
  constructor
  · intro p x bound fit
    let u := fun i => 1/(1-p i)
    have nz i : p i≠0 := (bound i).1.ne'
    have inj {i j} (same : u i=u j) : p i=p j := by
      dsimp only [u] at same; have hi := (sub_pos.mpr (bound i).2).ne'
      have hj := (sub_pos.mpr (bound j).2).ne'; field_simp [hi,hj] at same; linarith
    have corner (i j k l : Fin 4) (ik : i≠k) (jl : j≠l) (il : i≠l) (jk : j≠k) :
        p i=p j ∨ p k=p l := by
      have a := fit i k ik; have b := fit j l jl; have c := fit i l il; have d := fit j k jk
      change p i*p k*(u i+u k)=x i*x k at a
      change p j*p l*(u j+u l)=x j*x l at b
      change p i*p l*(u i+u l)=x i*x l at c
      change p j*p k*(u j+u k)=x j*x k at d
      have det : p i*p j*p k*p l*((u i-u j)*(u k-u l))=0 := by
        linear_combination (p j*p k*(u j+u k))*c+(x i*x l)*d-
          (p j*p l*(u j+u l))*a-(x i*x k)*b
      have z := (mul_eq_zero.mp det).resolve_left (by positivity [nz i,nz j,nz k,nz l])
      exact (mul_eq_zero.mp z).imp (fun e => inj (sub_eq_zero.mp e))
        (fun e => inj (sub_eq_zero.mp e))
    exact ⟨corner 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
      corner 0 2 1 3 (by decide) (by decide) (by decide) (by decide),
      corner 0 3 1 2 (by decide) (by decide) (by decide) (by decide)⟩
  · let S := fun k : ℕ => ((n:ℝ)-k+1)*(A k-1)
    let R := fun k : ℕ => S k/(k:ℝ)
    have next k : A (k+1)=A k*(((n:ℝ)-k+t)/((n:ℝ)-k)) := prod_range_succ _ _
    have den {k : ℕ} (h : k<n) : 0<(n:ℝ)-k := sub_pos.mpr (by exact_mod_cast h)
    have ap {k : ℕ} (h : k≤n) : 0<A k := by
      apply prod_pos; intro j hj; have e := den ((mem_range.mp hj).trans_le h)
      exact div_pos (add_pos e pt) e
    have grows {k : ℕ} (h : k<n) : A k<A (k+1) := by
      rw [next]; exact lt_mul_of_one_lt_right (ap h.le) ((one_lt_div (den h)).mpr (by linarith))
    have ag {i j : ℕ} (ij : i<j) (jn : j≤n) : A i<A j := by
      induction j,ij using Nat.le_induction with
      | base => exact grows (by omega)
      | succ m h ih => exact (ih (by omega)).trans (grows (by omega))
    have start : A 0=1 := by simp [A]
    have step k (h : k<n) : S (k+1)-S k=1+(t-1)*A k := by
      dsimp only [S]; rw [next,Nat.cast_add_one]; field_simp [(den h).ne']; ring
    let d := fun k => 1+(t-1)*A k
    have total k (le : k≤n) : S k=∑ j∈range k,d j := by
      induction k with
      | zero => simp [S,start]
      | succ k ih => rw [sum_range_succ,←ih (by omega)]; linarith only [step k (by omega)]
    have rstep {k : ℕ} (h : k<n) : (k+1:ℝ)*R (k+1)=k*R k+d k := by
      have old : (k:ℝ)*R k=S k := by
        by_cases z : k=0
        · simp [z,S,start]
        · dsimp only [R]; field_simp
      have new : (k+1:ℝ)*R (k+1)=S (k+1) := by
        dsimp only [R]; rw [Nat.cast_add_one]; field_simp
      rw [new,old]; dsimp only [d]; linarith only [step k h]
    have order {k : ℕ} (pk : 1≤k) (small : k<n) :
        (1<t → R k<R (k+1)) ∧ (t<1 → R (k+1)<R k) := by
      have cast : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
      have unfoldR : R k=(∑ j∈range k,d j)/(k:ℝ) := by rw [←total k small.le]
      have rel := rstep small
      constructor
      · intro hl; have lo : (∑ j∈range k,d j)<∑ _j∈range k,d k := by
                      apply sum_lt_sum_of_nonempty ⟨0,mem_range.mpr (by omega)⟩; intro j hj
                      dsimp only [d]; linarith only [mul_lt_mul_of_pos_left
                        (ag (mem_range.mp hj) small.le) (sub_pos.mpr hl)]
        simp only [sum_const,card_range,nsmul_eq_mul] at lo
        have before : R k<d k := by rw [unfoldR]; apply (div_lt_iff₀ cast).mpr; linarith only [lo]
        by_contra! le; nlinarith only [rel,before,mul_le_mul_of_nonneg_left le cast.le,le]
      · intro hl; have hi : (∑ _j∈range k,d k)<∑ j∈range k,d j := by
                      apply sum_lt_sum_of_nonempty ⟨0,mem_range.mpr (by omega)⟩; intro j hj
                      dsimp only [d]; linarith only [mul_lt_mul_of_neg_left
                        (ag (mem_range.mp hj) small.le) (sub_neg.mpr hl)]
        simp only [sum_const,card_range,nsmul_eq_mul] at hi
        have before : d k<R k := by rw [unfoldR]; apply (lt_div_iff₀ cast).mpr; linarith only [hi]
        by_contra! le; nlinarith only [rel,before,mul_le_mul_of_nonneg_left le cast.le,le]
    have monot {i j : ℕ} (pi : 1 ≤ i) (ij : i < j) (jn : j≤n) :
        (1<t → R i<R j) ∧ (t<1 → R j<R i) := by
      induction j,ij using Nat.le_induction with
      | base => exact order pi (by omega)
      | succ k hk ih =>
        have prev := ih (by omega); have now := order (k:=k) (by omega) (by omega)
        exact ⟨fun p => (prev.1 p).trans (now.1 p),fun p => (now.2 p).trans (prev.2 p)⟩
    have mono (p : 1<t) : StrictMonoOn R (Set.Icc 1 n) :=
      fun _ hi _ hj ij => (monot hi.1 ij hj.2).1 p
    have anti (p : t<1) : StrictAntiOn R (Set.Icc 1 n) :=
      fun _ hi _ hj ij => (monot hi.1 ij hj.2).2 p
    have flat (h : t=1) k (hk : k∈Set.Icc 1 n) : R k=1 := by
      have nz : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by have := hk.1; omega)
      dsimp only [R]; rw [total k hk.2]; simp [d,h,nz]
    have same k (pk : 1≤k) (hk : k≤n) : 0<R k ∧ ∀ s>0,(avoid s k=1/A k ↔ s=R k) := by
      have hden : 0<(n:ℝ)-k+1 := by
        have hh : (k:ℝ)≤n := by exact_mod_cast hk
        linarith only [hh]
      have pp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
      have above := ag (show 0<k by omega) hk; rw [start] at above
      refine ⟨div_pos (mul_pos hden (sub_pos.mpr above)) pp,?_⟩
      intro s ps; have q := ap hk; have sum := add_pos hden (mul_pos pp ps)
      dsimp only [avoid,R,S]; rw [div_eq_div_iff sum.ne' q.ne',eq_div_iff pp.ne']; constructor <;>
        intro h <;> linarith only [h]
    refine ⟨R,same,mono,anti,flat,?_⟩
    constructor
    · rintro ⟨s,ps,a,b⟩; have e := ((same 1 le_rfl (by omega)).2 s ps).mp a
      have f := ((same 2 (by decide) hn).2 s ps).mp b
      rcases lt_trichotomy t 1 with lt|eq|gt
      · have v := anti lt (show 1∈Set.Icc 1 n from ⟨le_rfl,by omega⟩)
          (show 2∈Set.Icc 1 n from ⟨by decide,hn⟩) (by decide); linarith only [e,f,v]
      · exact eq
      · have v := mono gt (show 1∈Set.Icc 1 n from ⟨le_rfl,by omega⟩)
          (show 2∈Set.Icc 1 n from ⟨by decide,hn⟩) (by decide); linarith only [e,f,v]
    · intro h; refine ⟨1,one_pos,((same 1 le_rfl (by omega)).2 1 one_pos).mpr ?_,
        ((same 2 (by decide) hn).2 1 one_pos).mpr ?_⟩ <;> symm <;>
        apply flat h <;> exact ⟨by decide,by omega⟩

end MathlibExt.Probability
