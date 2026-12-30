/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private lemma capture {I : Type*} [Fintype I] (d : I → ℝ) (T : Finset I)
    (zero : (∑ i, d i) = 0) (nn : ∀ i ∈ T, 0 ≤ d i)
    (ord : ∀ i ∈ T, ∀ j ∉ T, d j ≤ d i) :
    (T.card : ℝ)*(∑ i,max (d i) 0) ≤ ((Fintype.card I:ℝ)-1)*(∑ i∈T,d i) := by
  classical
  let E := univ.filter (fun i => 0≤d i)
  have sub : T⊆E := fun i hi => mem_filter.mpr ⟨mem_univ _,nn i hi⟩
  have total : (∑ i,max (d i) 0)=∑ i∈E,d i := by
    dsimp only [E]; rw [sum_filter]; apply sum_congr rfl; intro i _
    split_ifs with h; · exact max_eq_left h
    exact max_eq_right (le_of_not_ge h)
  by_cases z : ∀ i,0≤d i
  · have all := (sum_eq_zero_iff_of_nonneg (fun i _ => z i)).mp zero
    have ident i := all i (mem_univ i); simp [ident]
  · have less : E.card<Fintype.card I := by
      apply card_lt_card; refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,?_⟩
      intro e; apply z
      intro i; have m : i∈E := e ▸ mem_univ _; exact (mem_filter.mp m).2
    have plus : (E.card:ℝ)+1≤(Fintype.card I:ℝ) := by exact_mod_cast less
    have lim : (E.card:ℝ)≤(Fintype.card I:ℝ)-1 := by linarith only [plus]
    let g := ∑ i∈T,d i
    have ng : 0≤g := sum_nonneg nn
    have pt j (hj : j∈E\T) : (T.card:ℝ)*d j≤g := by
      simpa [g] using sum_le_sum (s := T) (fun i hi => ord _ hi _ (mem_sdiff.mp hj).2)
    have bound := sum_le_sum (s := E\T) pt
    rw [←mul_sum,sum_const,nsmul_eq_mul] at bound
    have sum := sum_sdiff (f := d) sub; have size := card_sdiff_add_card_eq_card sub
    have sizeR : ((E\T).card:ℝ)+T.card=E.card := by exact_mod_cast size
    rw [total,←sum]; change _≤_*g; nlinarith only [bound,mul_le_mul_of_nonneg_right lim ng,
      congrArg (fun y : ℝ => y*g) sizeR]

/-- **Variation controlled by the size excess of one fixed-rank rejection test.**
Under a finite null law take the $k$ heaviest atoms as a rejection set, allowing ties.
Assume both this set and its complement are nonempty. Relative to uniform ranks its
size excess $e$ is at most total variation $V$, the sum of the positive atom surpluses.
Conversely $\min(k,n-k)V\le(n-1)e$ for $n$ atoms. Thus for any one nontrivial rank
cutoff, zero maximal size excess is equivalent to a uniform null law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about sampling a uniform Hamming layer, a
path prefix, and bits at a shared random bias. The fixed-rank audit bounds for departure from
the uniform law are proved here. -/
theorem rank_cut_variation_bounds {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (total : (∑ i, p i) = 1) (T : Finset I) (nt : T.Nonempty) (nc : Tᶜ.Nonempty)
    (top : ∀ i ∈ T, ∀ j ∉ T, p j ≤ p i) :
    let n := (Fintype.card I : ℝ)
    let d := fun i => p i-1/n
    let V := ∑ i,max (d i) 0
    let e := ∑ i∈T,d i
    e≤V ∧ min (T.card:ℝ) (Tᶜ.card:ℝ)*V≤(n-1)*e ∧ (e=0 ↔ ∀ i,p i=1/n) := by
  classical
  intro n d V e
  obtain ⟨i0,hi0⟩ := nt
  have pos : 0<n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i0⟩)
  have zero : (∑ i,d i)=0 := by
    dsimp only [d]; rw [sum_sub_distrib,total]; simp [nsmul_eq_mul,n,pos.ne']
  have ordered i (hi : i∈T) j (hj : j∉T) : d j≤d i := sub_le_sub_right (top i hi j hj) _
  have nv : 0≤V := sum_nonneg (fun i _ => le_max_right _ _)
  have up : e≤V := (sum_le_sum (s := T) (fun i _ => le_max_left (d i) 0)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _))
  have b : min (T.card:ℝ) (Tᶜ.card:ℝ)*V≤(n-1)*e := by
    by_cases nn : ∀ i∈T,0≤d i
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) nv).trans (capture d T zero nn ordered)
    · push Not at nn; obtain ⟨i,hi,neg⟩ := nn
      have opp j (hj : j∈Tᶜ) : 0≤-d j :=
        neg_nonneg.mpr ((ordered _ hi _ (mem_compl.mp hj)).trans neg.le)
      have h := capture (fun j => -d j) Tᶜ (by rw [sum_neg_distrib,zero,neg_zero]) opp (by
        intro j hj k hk; apply neg_le_neg; exact ordered k (by simpa using hk) j (mem_compl.mp hj))
      have flip j : max (-d j) 0=max (d j) 0-d j := by
        rcases le_total 0 (d j) with l|l <;> simp [l]
      simp_rw [flip] at h; rw [sum_sub_distrib,zero,sub_zero,sum_neg_distrib] at h
      have s := sum_add_sum_compl T d; rw [zero] at s
      rw [show -(∑ j∈Tᶜ,d j)=e by dsimp [e]; linarith only [s]] at h
      exact (mul_le_mul_of_nonneg_right (min_le_right ..) nv).trans h
  refine ⟨up,b,⟨?_,?_⟩⟩
  · intro z; rw [z,mul_zero] at b
    have pk : 0<min (T.card:ℝ) (Tᶜ.card:ℝ) := lt_min (Nat.cast_pos.mpr (card_pos.mpr ⟨i0,hi0⟩))
      (Nat.cast_pos.mpr (card_pos.mpr nc))
    have v : V=0 := le_antisymm (nonpos_of_mul_nonpos_right b pk) nv
    have non i := (sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right (d j) 0)).mp v i (mem_univ _)
    have nd i : d i≤0 := (le_max_left (d i) 0).trans_eq (non i)
    intro i; apply sub_eq_zero.mp
    exact (sum_eq_zero_iff_of_nonpos (fun j _ => nd j)).mp zero i (mem_univ _)
  · intro h; simp [e,d,h]

end MathlibExt.Probability
