/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter
open scoped Topology BigOperators

private lemma distribute {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (f : A → Option J) (c : J → ℕ) (more : ∀ i, (univ.filter fun a => f a = some i).card ≤ c i)
    (cap : (∑ i, c i) ≤ Fintype.card A) : ∃ g : A → Option J,
      (∀ a i,f a=some i → g a=some i) ∧ ∀ i,(univ.filter fun a => g a=some i).card=c i := by
  classical
  let d := fun i => (univ.filter fun a => f a=some i).card
  let U := univ.filter (fun a => f a=none)
  have size : U.card+(∑ i,d i)=Fintype.card A := by
    have h := card_eq_sum_card_fiberwise (s := univ) (fun a (_ : a∈univ) => mem_univ (f a))
    rw [Fintype.sum_option] at h; simpa [U,d] using h.symm
  let n := fun i => c i-d i
  have nc : (∑ i,n i)≤U.card := by
    have e : (∑ i,n i)+(∑ i,d i)=∑ i,c i := by
      rw [←sum_add_distrib]; exact sum_congr rfl fun i _ => Nat.sub_add_cancel (more i)
    omega
  have fill (s : Finset J) (v : Finset A) (bound : (∑ i∈s,n i)≤v.card) : ∃ u : A → Option J,
      (∀ a i,u a=some i → a∈v ∧ i∈s) ∧ ∀ i∈s,(univ.filter fun a => u a=some i).card=n i := by
    induction s using Finset.induction generalizing v with
    | empty => exact ⟨fun _ => none,by simp,by simp⟩
    | @insert i s out ih =>
      rw [sum_insert out] at bound
      obtain ⟨b,bv,nb⟩ := exists_subset_card_eq (show n i≤v.card by omega)
      obtain ⟨u,supp,count⟩ := ih (v\b) (by rw [card_sdiff_of_subset bv,nb]; omega)
      let g := fun a => if a∈b then some i else u a
      refine ⟨g,?_,?_⟩
      · intro a j eq; dsimp only [g] at eq; split_ifs at eq with ab
        · cases eq; exact ⟨bv ab,mem_insert_self ..⟩
        · exact ⟨(mem_sdiff.mp (supp a j eq).1).1,mem_insert_of_mem (supp a j eq).2⟩
      · intro j jmem; rcases mem_insert.mp jmem with eq|js
        · subst j; have e : univ.filter (fun a => g a=some i)=b := by
            ext a; simp only [mem_filter,mem_univ,true_and,g]; by_cases ab : a∈b
            · simp [ab]
            · simp [ab,show u a≠some i from fun h => out (supp a i h).2]
          rw [e,nb]
        · have ne : i≠j := fun e => out (e ▸ js)
          rw [←count j js]; congr 1; ext a; simp only [mem_filter,mem_univ,true_and,g]
          by_cases ab : a∈b
          · simp [ab,ne,show u a≠some j from fun e => (mem_sdiff.mp (supp a j e).1).2 ab]
          · simp [ab]
  obtain ⟨u,supp,num⟩ := fill univ U nc
  let g := fun a => (f a).or (u a)
  refine ⟨g,fun a i e => by simp [g,e],?_⟩; intro i
  let old := univ.filter (fun a => f a=some i); let new := univ.filter (fun a => u a=some i)
  have dis : Disjoint old new := disjoint_left.mpr (fun a h j => by
    have z := (mem_filter.mp (supp a i (mem_filter.mp j).2).1).2
    have bad := (mem_filter.mp h).2; rw [z] at bad; cases bad)
  have split : univ.filter (fun a => g a=some i)=old∪new := by
    ext a; cases e : f a with
    | none => simp [old,new,g,e]
    | some j =>
      have ne : u a≠some i := fun v => by
        have z := (mem_filter.mp (supp a i v).1).2; simp [e] at z
      simp [old,new,g,e,ne]
  rw [split,card_union_of_disjoint dis,num i (mem_univ _)]
  change d i+(c i-d i)=c i; exact Nat.add_sub_of_le (more i)

/-- **A fair-bit prefix sampler attains every nonuniform target's dyadic floors at once.** For a
finite positive target law $p$, assign each length-$n$ binary word a label or an unresolved mark.
Adjoining a fresh bit at index zero never changes a resolved label, so bits are read from the last
index down. At every depth, exactly $\lfloor2^np_i\rfloor$ words have label $i$, and their
probabilities converge to $p_i$. No sampler that never overshoots the target masses can resolve more
words of any label at any depth. For any per-label integer lengths $k_i$ with $2^{-k_i}\le p_i$, the
sum of unresolved probabilities over any finite sequence of initial depths is at most
$2+\sum_i p_i k_i$. Thus one may use the ceilings of the individual binary surprisals.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 3.13, p. 73, uses bit-labelled branches of binary decision
trees. The fair-bit sampler for arbitrary finite target masses and its bit-cost bound are proved
here. -/
theorem nonuniform_prefix_sampling {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ)
    (pos : ∀ i, 0 < p i) (one : (∑ i, p i) = 1) :
    let W := fun n => Fin n → Bool
    let count := fun n (f : W n → Option J) i => (univ.filter fun x => f x=some i).card
    let target := fun n i => ⌊(2:ℝ)^n*p i⌋₊
    ∃ f : (n : ℕ) → W n → Option J,(∀ n x i,f n (Fin.tail x)=some i → f (n+1) x=some i) ∧
      (∀ n i,count n (f n) i=target n i) ∧
      (∀ i,Tendsto (fun n => (count n (f n) i:ℝ)/2^n) atTop (𝓝 (p i))) ∧
      (∀ n (g : W n → Option J),(∀ i,(count n g i:ℝ)/2^n≤p i) → ∀ i,count n g i≤count n (f n) i) ∧
      ∀ (K : J → ℕ),(∀ i,1/(2:ℝ)^(K i)≤p i) → ∀ L : ℕ,
        (∑ n∈range L,(1-(∑ i,(count n (f n) i:ℝ))/2^n))≤2+∑ i,p i*(K i:ℝ) := by
  classical
  intro W count target
  have power (n : ℕ) : (0:ℝ)<2^n := by positivity
  have lower n i : (target n i:ℝ)≤(2:ℝ)^n*p i := Nat.floor_le (mul_nonneg (power n).le (pos i).le)
  have upper n i : (2:ℝ)^n*p i<(target n i:ℝ)+1 := Nat.lt_floor_add_one _
  have cap n : (∑ i,target n i)≤Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin];
    have e := sum_le_sum (s := univ) (fun i _ => lower n i)
    rw [←mul_sum,one,mul_one] at e; exact_mod_cast e
  let Good := fun n => {f : W n → Option J // ∀ i,count n f i=target n i}
  obtain ⟨f₀,_,h₀⟩ := distribute (A := Fin 0 → Bool) (fun _ => none) (target 0) (by simp) (cap 0)
  have extend n (f : Good n) : ∃ g : Good (n+1),
      ∀ x i,f.val (Fin.tail x)=some i → g.val x=some i := by
    let old := fun x : Fin (n+1) → Bool => f.val (Fin.tail x)
    have countOld i : count (n+1) old i=2*count n f.val i := by
      have h := Finset.card_consEquiv_filter_piFinset
        (S := fun _ : Fin (n+1) => (univ : Finset Bool))
        (fun z => f.val z=some i)
      change count (n+1) old i=(univ : Finset Bool).card*count n f.val i at h
      simpa only [card_univ,Fintype.card_bool] using h
    have inc i : 2*target n i≤target (n+1) i := by
      apply Nat.le_floor; push_cast; rw [pow_succ]; nlinarith only [lower n i]
    obtain ⟨g,keep,done⟩ := distribute old (target (n+1))
      (fun i => (countOld i).trans_le (by rw [f.2 i]; exact inc i)) (cap (n+1))
    exact ⟨⟨g,done⟩,keep⟩
  let seq := Nat.rec (motive := Good) ⟨f₀,h₀⟩ (fun n f => Classical.choose (extend n f))
  let gap := fun n i => p i-(target n i:ℝ)/(2:ℝ)^n
  have nn n i : 0≤gap n i := sub_nonneg.mpr ((div_le_iff₀ (power n)).mpr
    (by linarith only [lower n i]))
  have small n i : gap n i≤1/(2:ℝ)^n := by
    dsimp only [gap]; apply (le_div_iff₀ (power n)).mpr; field_simp; linarith only [upper n i]
  refine ⟨fun n => (seq n).val,fun n => Classical.choose_spec (extend n (seq n)),
    fun n => (seq n).2,?_,?_,?_⟩
  · intro i; simp_rw [(seq _).2]
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹)
      (by norm_num : (2:ℝ)⁻¹<1)
    have e := squeeze_zero (fun n => nn n i) (fun n => small n i) (by simpa using lim)
    simpa [gap] using (tendsto_const_nhds (x := p i)).sub e
  · intro n g safe i; rw [(seq n).2]; apply Nat.le_floor
    nlinarith only [(div_le_iff₀ (power n)).mp (safe i)]
  · intro K h L; simp_rw [(seq _).2]
    have each i : (∑ n∈range L,gap n i)≤p i*(K i:ℝ)+2*p i := by
      have first n : gap n i≤p i := sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (power n).le)
      have geom d : (∑ n∈range d,1/(2:ℝ)^n)≤2 := by
        induction d with
        | zero => simp
        | succ d ih =>
          have exactSum d : (∑ n∈range d,1/(2:ℝ)^n)=2-2/(2:ℝ)^d := by
            induction d with | zero => norm_num | succ d ih => rw [sum_range_succ,ih,pow_succ]; ring
          rw [exactSum]; exact sub_le_self _ (by positivity)
      have part : (∑ n∈range (K i),gap n i)≤p i*K i := by
        simpa [mul_comm] using sum_le_sum (s := range (K i)) (fun n _ => first n)
      have inc := sum_le_sum_of_subset_of_nonneg (range_mono (show L≤K i+L by omega))
        (fun n _ _ => nn n i)
      rw [sum_range_add] at inc
      have tail := sum_le_sum (s := range L) (fun n _ => small (K i+n) i)
      simp_rw [pow_add,one_div,mul_inv_rev,←sum_mul] at tail
      have ub : (∑ n∈range L,((2:ℝ)^n)⁻¹)*((2:ℝ)^K i)⁻¹≤2*p i :=
        mul_le_mul (by simpa [one_div] using geom L) (by simpa [one_div] using h i)
          (by positivity) (by norm_num)
      linarith only [part,inc,tail,ub]
    have row n : 1-(∑ i,(target n i:ℝ))/(2:ℝ)^n=∑ i,gap n i := by
      dsimp only [gap]; rw [sum_sub_distrib,←sum_div,one]
    simp_rw [row]; rw [sum_comm]; have e := sum_le_sum (s := univ) (fun i _ => each i)
    rw [sum_add_distrib,←mul_sum,one,mul_one] at e; linarith only [e]

end MathlibExt.Probability
