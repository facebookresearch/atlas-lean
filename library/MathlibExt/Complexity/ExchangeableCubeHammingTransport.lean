/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators symmDiff

private lemma layerCuts (n : ℕ) (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    (∑ j∈range n,|(if j<a then (1:ℝ) else 0)-(if j<b then 1 else 0)|)=|(a:ℝ)-b| := by
  let t := fun (k j : ℕ) => if j<k then (1:ℝ) else 0
  have total k (bound : k≤n) : (∑ j∈range n,t k j)=k := by
    dsimp [t]; rw [←sum_filter]
    have same : (range n).filter (fun j => j<k)=range k := by ext; simp; omega
    simp [same]
  have mono k l (le : k≤l) j : t k j≤t l j := by dsimp [t]; split_ifs <;> norm_num; omega
  change (∑ j∈range n,|t a j-t b j|)=_; rcases le_total a b with le|le
  · simp_rw [abs_of_nonpos (sub_nonpos.mpr (mono a b le _)),neg_sub,sum_sub_distrib,
      total a ha,total b hb]
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast le)),neg_sub]
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (mono b a le _)),sum_sub_distrib,total a ha,total b hb]
    exact (abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))).symm

/-- **A common rank and ordering optimally transport exchangeable cube histograms.**
Take two nondecreasing lists of counts in $\{0,\dots,n\}$ of the same positive length.
In each histogram draw a uniform list index and the prefix of that length in a uniform
coordinate order. Sharing the index and order minimizes expected Hamming distance: its
cost is the sum of the absolute differences of the two count tails. In fact this lower
bound applies to every joint cube law with those count tails, even without exchangeability.
The finite-sum identities also allow empty lists, taking their averages as zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), pp. 239–240, compares uniform layer sampling to
prefixes of random coordinate orderings. The cumulative discrepancy formula is the classical
one-dimensional formula for the 1-Wasserstein distance (a quantile coupling, and the sum of
the absolute differences of the distribution functions), applied to the two count laws. The
lift of this coupling to the cube by a shared coordinate order, and its optimality for the
Hamming distance, are proved here. -/
theorem exchangeable_cube_hamming_transport (n m : ℕ) (a b : Fin m → Fin (n + 1))
    (ma : Monotone a) (mb : Monotone b) :
    let seg := fun (k : Fin (n+1)) (π : Equiv.Perm (Fin n)) =>
      (univ.filter fun i : Fin n => i.val<k.val).map π.toEmbedding
    let one := fun j k : ℕ => if j<k then (1:ℝ) else 0
    let A := fun j => 𝔼 i : Fin m,one j (a i).val; let B := fun j => 𝔼 i : Fin m,one j (b i).val
    let cost := ∑ j∈range n,|A j-B j|
    (𝔼 i : Fin m,𝔼 π : Equiv.Perm (Fin n),((seg (a i) π ∆ seg (b i) π).card:ℝ))=cost ∧
      ∀ P : (Finset (Fin n)) → (Finset (Fin n)) → ℝ,(∀ x y,0≤P x y) → (∀ j,j<n →
        (∑ x,∑ y,P x y*one j x.card)=A j ∧ (∑ x,∑ y,P x y*one j y.card)=B j) →
        cost≤∑ x,∑ y,P x y*(x ∆ y).card := by
  classical
  intro seg one A B cost
  have count k π : (seg k π).card=k.val := by
    dsimp only [seg]; rw [card_map]
    let e : Fin k.val ↪ Fin n := ⟨fun i => ⟨i.val,by omega⟩,
      fun i j eq => Fin.ext (congrArg (fun z : Fin n => z.val) eq)⟩
    have form : (univ.filter fun i : Fin n => i.val<k.val)=univ.map e := by
      ext j; simp only [mem_filter,mem_univ,true_and,mem_map]; constructor
      · intro h; exact ⟨⟨j.val,h⟩,Fin.ext rfl⟩
      · rintro ⟨i,rfl⟩; exact i.isLt
    rw [form,card_map,card_univ,Fintype.card_fin]
  have nested (k l : Fin (n+1)) π (le : k≤l) : seg k π⊆seg l π := by
    apply map_subset_map.mpr; intro i hi
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 le⟩
  have hdist (x y : (Finset (Fin n))) (h : x⊆y) : ((x ∆ y).card:ℝ)=(y.card:ℝ)-x.card := by
    have eq : x ∆ y=y\x := by ext i; simp [symmDiff]; grind
    rw [eq,←Nat.cast_sub (card_le_card h)]; exact_mod_cast card_sdiff_of_subset h
  have actual i π : ((seg (a i) π ∆ seg (b i) π).card:ℝ)=|(a i).val-( (b i).val:ℝ)| := by
    rcases le_total (a i) (b i) with le|le
    · rw [hdist _ _ (nested _ _ _ le),count,count,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast le)),neg_sub]
    · rw [symmDiff_comm,hdist _ _ (nested _ _ _ le),count,count,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))]
  have cut j : (𝔼 i : Fin m,|one j (a i).val-one j (b i).val|)=|A j-B j| := by
    have direction : (∀ i,one j (a i).val≤one j (b i).val) ∨
        ∀ i,one j (b i).val≤one j (a i).val := by
      by_cases all : ∀ i,one j (a i).val≤one j (b i).val
      · exact Or.inl all
      · right; obtain ⟨i,wrong⟩ := not_forall.mp all; intro l; by_contra no
        have conflict (r s : ℕ) (h : ¬one j r≤one j s) : j<r ∧ s≤j := by
          dsimp only [one] at h; split_ifs at h <;> norm_num at h; omega
        obtain ⟨ai,bi⟩ := conflict _ _ wrong
        obtain ⟨bl,al⟩ := conflict _ _ no
        rcases le_total i l with il|li
        · exact (not_lt_of_ge al) (ai.trans_le (ma il))
        · exact (not_lt_of_ge bi) (bl.trans_le (mb li))
    rcases direction with le|le
    · have av := expect_le_expect (s := univ) (fun i _ => le i)
      simp_rw [abs_of_nonpos (sub_nonpos.mpr (le _)),neg_sub,expect_sub_distrib]
      rw [abs_of_nonpos (sub_nonpos.mpr av),neg_sub]
    · have av := expect_le_expect (s := univ) (fun i _ => le i)
      simp_rw [abs_of_nonneg (sub_nonneg.mpr (le _)),expect_sub_distrib]
      rw [abs_of_nonneg (sub_nonneg.mpr av)]
  constructor
  · have layers i : |((a i).val:ℝ)-(b i).val|=∑ j∈range n,|one j (a i).val-one j (b i).val| :=
      (layerCuts n _ _ (Nat.le_of_lt_succ (a i).isLt) (Nat.le_of_lt_succ (b i).isLt)).symm
    simp_rw [actual,Fintype.expect_const,layers,expect_sum_comm]
    exact sum_congr rfl fun j _ => cut j
  · intro P nn law
    have gap (x y : (Finset (Fin n))) : |(x.card:ℝ)-y.card|≤(x ∆ y).card := by
      have lx : x\y⊆x ∆ y := by intro i hi; simp [symmDiff] at *; tauto
      have ly : y\x⊆x ∆ y := by intro i hi; simp [symmDiff] at *; tauto
      have p := (card_le_card_sdiff_add_card (s := x) (t := y)).trans
        (Nat.add_le_add_right (card_le_card lx) _)
      have q := (card_le_card_sdiff_add_card (s := y) (t := x)).trans
        (Nat.add_le_add_right (card_le_card ly) _)
      have lo : (y.card:ℝ)≤(x ∆ y).card+x.card := by exact_mod_cast q
      have hi : (x.card:ℝ)≤(x ∆ y).card+y.card := by exact_mod_cast p
      exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
    calc
      cost≤∑ j∈range n,∑ x,∑ y,P x y*|one j x.card-one j y.card| := by
        apply sum_le_sum; intro j hj; obtain ⟨p,q⟩ := law j (mem_range.mp hj)
        rw [←p,←q]; simp_rw [←sum_sub_distrib,←mul_sub]
        refine (abs_sum_le_sum_abs ..).trans ?_
        apply sum_le_sum; intro x _; refine (abs_sum_le_sum_abs ..).trans ?_
        simp [abs_mul,abs_of_nonneg (nn _ _)]
      _=∑ x,∑ y,P x y*|(x.card:ℝ)-y.card| := by
        rw [sum_comm]; apply sum_congr rfl; intro x _
        rw [sum_comm]; apply sum_congr rfl; intro y _; rw [←mul_sum]; congr 1
        exact layerCuts n _ _ (by simpa using x.card_le_univ) (by simpa using y.card_le_univ)
      _≤_ := sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (gap x y) (nn x y)

end BooleanCube
