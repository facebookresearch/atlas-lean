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
open Finset Set
open scoped BigOperators

/-- **A bootstrap-majority improvement spectrum identifies an unseen bank despite unknown gain.**
A bank holds $2n+d$ iid Bernoulli($p$) bits, with $d=1$ or $2$ and $1/2<p<1$. Conditional
on the bank, each odd jury takes independent uniform draws with replacement from it, and
the readings average over both stages. An additive readout floor cancels in successive
improvements. Remove the known central-binomial and power-of-four factors from those
improvements. The resulting curve has $n$ interior folded modes. From five bank members on,
even an unknown positive gain cannot hide the bank size or parity or the original favorable
bias. This does not treat the empirical bias as a known, nonrandom voter reliability.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, gives odd majority. The inverse for votes
resampled from a hidden empirical bank is proved here. -/
theorem bootstrap_majority_bank_spectrum (n N d D : ℕ) (hn : 2 ≤ n) (hN : 2 ≤ N)
    (hd : d = 1 ∨ d = 2) (hD : D = 1 ∨ D = 2) (p P g G : ℝ)
    (hp : p ∈ Ioo (1 / 2 : ℝ) 1) (hP : P ∈ Ioo (1 / 2 : ℝ) 1) (pg : 0 < g) (pG : 0 < G) :
    let x := fun n d i : ℕ => ((d:ℝ)+2*i)/(2*n+d)
    let b := fun n d i => 1-(x n d i)^2
    let a := fun n d i (p : ℝ) => x n d i*((2*n+d).choose (n-i):ℝ)*
      (p*(1-p))^(n-i)*(p^(d+2*i)-(1-p)^(d+2*i))
    let F := fun n d p g (k : ℕ) => ∑ i∈range n,(g*a n d i p)*(b n d i)^(k+1)
    (∀ k<n+N,F n d p g k=F N D P G k) ↔ n=N ∧ d=D ∧ p=P ∧ g=G := by
  classical
  intro x b a F
  have shape n d i (pd : 0<d) (hi : i<n) : x n d i∈Ioo (0:ℝ) 1 := by
    have c : (i:ℝ)<n := by exact_mod_cast hi
    have l : (0:ℝ)<d := by exact_mod_cast pd
    exact ⟨div_pos (by positivity) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith only [c])⟩
  have pos n d i (pd : 0<d) (hi : i<n) : 0<b n d i := by
    have h := shape n d i pd hi; dsimp only [b]
    nlinarith only [mul_pos (sub_pos.mpr h.2) (add_pos h.1 zero_lt_one)]
  have dec n d i j (pd : 0<d) (lt : i<j) (hj : j<n) : b n d j<b n d i := by
    have d0 : (0:ℝ)<d := by exact_mod_cast pd
    have ij : (i:ℝ)<j := by exact_mod_cast lt
    have m : x n d i<x n d j :=
      (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith only [ij])
    dsimp only [b]
    linarith only [((sq_lt_sq₀ (shape n d i pd (lt.trans hj)).1.le
      (shape n d j pd hj).1.le).mpr m)]
  have coeff n d i z (hz : z∈Ioo (1/2:ℝ) 1) (pd : 0<d) (hi : i<n) : 0<a n d i z := by
    have ch : (0:ℝ)<(2*n+d).choose (n-i) := by exact_mod_cast Nat.choose_pos (by omega)
    have z0 : 0<z := by linarith only [hz.1]
    have dif := pow_lt_pow_left₀ (show 1-z<z by linarith only [hz.1])
      (sub_pos.mpr hz.2).le (show d+2*i≠0 by omega)
    exact mul_pos (mul_pos (mul_pos (shape _ _ _ pd hi).1 ch)
      (pow_pos (mul_pos z0 (sub_pos.mpr hz.2)) _)) (sub_pos.mpr dif)
  have pd : 0<d := by omega
  have pD : 0<D := by omega
  constructor
  · intro eq
    let S := (range n).image (b n d); let T := (range N).image (b N D)
    let mass := fun n d z g t => ∑ i∈range n,if b n d i=t then g*a n d i z*b n d i else 0
    have grouped (n d : ℕ) (z g : ℝ) k (U : Finset ℝ) (sub : (range n).image (b n d)⊆U) :
        (∑ t∈U,mass n d z g t*t^k)=F n d z g k := by
      dsimp only [mass,F]; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i hi
      rw [sum_eq_single_of_mem (b n d i) (sub (mem_image_of_mem _ hi))
        (fun t _ ne => by simp [Ne.symm ne])]; simp [pow_succ]; ring
    let f := fun t => mass n d p g t-mass N D P G t
    have moment k (hk : k<n+N) : ∑ t∈S∪T,f t*t^k=0 := by
      dsimp only [f]; simp_rw [sub_mul]; rw [sum_sub_distrib,grouped _ _ _ _ _ _ subset_union_left,
        grouped _ _ _ _ _ _ subset_union_right,eq k hk,sub_self]
    have iso (J : Finset ℝ) k (room : k+J.card<n+N) : ∑ t∈S∪T,f t*t^k*(∏ j∈J,(t-j))=0 := by
      induction J using Finset.induction_on generalizing k with
      | empty => simpa using moment k (by simpa using room)
      | insert z J nz ih =>
        rw [card_insert_of_notMem nz] at room
        simp_rw [prod_insert nz]; have id t : f t*t^k*((t-z)*∏ j∈J,(t-j))=
            f t*t^(k+1)*(∏ j∈J,(t-j))-z*(f t*t^k*(∏ j∈J,(t-j))) := by rw [pow_succ]; ring
        simp_rw [id]; rw [sum_sub_distrib,←mul_sum,ih _ (by omega),ih _ (by omega)]; ring
    have matchMass t (mem : t∈S∪T) : mass n d p g t=mass N D P G t := by
      let J := (S∪T).erase t; have cap : (S∪T).card≤n+N := (Finset.card_union_le S T).trans (by
        simpa [S,T] using Nat.add_le_add (card_image_le (f := b n d) (s := range n))
          (card_image_le (f := b N D) (s := range N)))
      have h := iso J 0 (by dsimp only [J]; rw [card_erase_of_mem mem]; omega)
      rw [sum_eq_single_of_mem t mem (fun j hj ne => by
        rw [prod_eq_zero (mem_erase.mpr ⟨ne,hj⟩) (sub_self j),mul_zero]),pow_zero,mul_one] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (prod_ne_zero_iff.mpr fun j hj =>
         sub_ne_zero.mpr (Ne.symm (mem_erase.mp hj).1)))
    have here n d z g t (h : 0<g) (hz : z∈Ioo (1/2:ℝ) 1) (hd : 0<d) :
        0<mass n d z g t ↔ t∈(range n).image (b n d) := by
      dsimp only [mass]; constructor
      · intro m; by_contra out
        have zero : (∑ i∈range n,if b n d i=t then g*a n d i z*b n d i else 0)=0 := by
          apply sum_eq_zero; intro i hi
          exact ite_eq_right (fun e => out (mem_image.mpr ⟨i,hi,e⟩))
        linarith only [m,zero]
      · rintro m; obtain ⟨i,hi,rfl⟩ := mem_image.mp m
        have pp j (hj : j∈range n) := mul_pos (mul_pos h (coeff n d j z hz hd (mem_range.mp hj)))
          (pos _ _ _ hd (mem_range.mp hj))
        apply sum_pos'
        · intro j hj; split_ifs <;> first | exact le_rfl | exact (pp j hj).le
        · exact ⟨i,hi,by simp [pp i hi]⟩
    have sets : S=T := by
      ext t; constructor
      · intro h; apply (here N D P G t pG hP pD).mp
        rw [←matchMass t (mem_union_left _ h)]; exact (here _ _ _ _ _ pg hp pd).mpr h
      · intro h; apply (here n d p g t pg hp pd).mp
        rw [matchMass t (mem_union_right _ h)]; exact (here _ _ _ _ _ pG hP pD).mpr h
    have inj n d (pd : 0<d) : Set.InjOn (b n d) (range n : Finset ℕ) := by
      intro i hi j hj e; rcases lt_trichotomy i j with l|rfl|l
      · exact (absurd e (dec _ _ _ _ pd l (mem_range.mp hj)).ne')
      · rfl
      · exact (absurd e (dec _ _ _ _ pd l (mem_range.mp hi)).ne)
    have count := congrArg Finset.card sets; dsimp only [S,T] at count
    rw [card_image_of_injOn (inj _ _ pd),
      card_image_of_injOn (inj _ _ pD),card_range,card_range] at count
    subst N
    have largest n d (hn : 0<n) (pd : 0<d) :
        IsGreatest (↑((range n).image (b n d)) : Set ℝ) (b n d 0) := by
      refine ⟨mem_image_of_mem _ (mem_range.mpr hn),?_⟩
      rintro _ m; obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      by_cases e : i=0
      · simp [e]
      · exact (dec _ _ _ _ pd (Nat.pos_of_ne_zero e) (mem_range.mp hi)).le
    have first := (show IsGreatest (↑T : Set ℝ) (b n d 0) from
      sets ▸ largest n d (by omega) pd).unique (largest n D (by omega) pD)
    have xeq : x n d 0=x n D 0 := by
      dsimp only [b] at first; nlinarith only [first,(shape n d 0 pd (by omega)).1,
        (shape n D 0 pD (by omega)).1,sq_nonneg (x n d 0-x n D 0)]
    have de : d=D := by
      have nn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
      have ratio : (d:ℝ)/(2*n+d)=(D:ℝ)/(2*n+D) := by simpa [x] using xeq
      have e := (div_eq_div_iff (by positivity) (by positivity)).mp ratio
      exact_mod_cast (mul_left_cancel₀ nn.ne' (show (n:ℝ)*d=n*D by linear_combination e/2))
    subst D
    have coeffEq i (hi : i<n) : g*a n d i p=G*a n d i P := by
      have mb := matchMass (b n d i) (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hi)))
      have single z g : mass n d z g (b n d i)=g*a n d i z*b n d i := by
        dsimp only [mass]; rw [sum_eq_single_of_mem i (mem_range.mpr hi) (fun j hj ne => by
          rw [ite_eq_right (fun e => ne (inj n d pd hj (mem_range.mpr hi) e))])]; simp
      rw [single,single] at mb; exact mul_right_cancel₀ (pos _ _ _ pd hi).ne' mb
    let W := fun i => x n d i*((2*n+d).choose (n-i):ℝ)
    have amp z (hz : z∈Ioo (1/2:ℝ) 1) :
        a n d 1 z*W 0*(z*(1-z))=a n d 0 z*W 1*(1-d*(z*(1-z))) := by
      have split : n=n-1+1 := by omega
      change W 1*_*(z^_-(1-z)^_)*W 0*(z*(1-z))=W 0*_*(z^_-(1-z)^_)*W 1*(1-d*(z*(1-z)))
      rcases hd with h|h <;> rw [h] <;> simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,
        Nat.mul_one,Nat.cast_ofNat] <;>
        rw [show (z*(1-z))^n=(z*(1-z))^(n-1)*(z*(1-z)) by rw [←pow_succ,←split]] <;> ring
    have wpos i (hi : i<n) : 0<W i := mul_pos (shape _ _ _ pd hi).1
      (by exact_mod_cast Nat.choose_pos (show n-i≤2*n+d by omega))
    have norm z (hz : z∈Ioo (1/2:ℝ) 1) : a n d 1 z*W 0/(a n d 0 z*W 1)=1/(z*(1-z))-d := by
      have pz : 0<z := by linarith only [hz.1]
      have pv := mul_pos pz (sub_pos.mpr hz.2)
      have wr := mul_pos (coeff n d 0 z hz pd (by omega)) (wpos 1 (by omega))
      rw [show 1/(z*(1-z))-(d:ℝ)=(1-d*(z*(1-z)))/(z*(1-z)) by
        field_simp [pz.ne',(sub_pos.mpr hz.2).ne']]
      apply (div_eq_div_iff wr.ne' pv.ne').mpr; linear_combination amp z hz
    have gains i (hi : i<n) : a n d i P=g/G*a n d i p := by
      field_simp; linear_combination -(coeffEq i hi)
    have sameRatio : 1/(p*(1-p))-d=1/(P*(1-P))-d := by
      rw [←norm p hp,←norm P hP,gains 1 (by omega),gains 0 (by omega)]; field_simp
    have prod : p*(1-p)=P*(1-P) := by simpa only [sub_left_inj,one_div,inv_inj] using sameRatio
    have peq : p=P := by nlinarith only [prod,hp.1,hP.1,sq_nonneg (p-P)]
    subst P
    exact ⟨rfl,rfl,rfl,mul_right_cancel₀ (coeff _ _ _ _ hp pd (by omega : 0<n)).ne'
      (coeffEq 0 (by omega))⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.Probability
