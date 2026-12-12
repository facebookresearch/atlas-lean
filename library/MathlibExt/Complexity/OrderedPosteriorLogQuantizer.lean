/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Log-loss compression of binary posteriors has a global optimum with ordered bins.** Finitely
many cells have positive weights and event probabilities strictly between zero and one. Compress
those cells to at most $k+1$ messages, then report for each message a probability strictly between
zero and one. The weighted sum of the binary log losses attains its global minimum at a choice for
which the reported probability is a nondecreasing function of the cell's original probability. Equal
posteriors receive equal reports. Every occupied message of an optimal encoder and decoder reports
its weighted average posterior. Unused messages are permitted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49, p. 320, defines entropy for finite nonnegative
functions. The optimal ordered compression of binary forecasts under log loss is proved here. -/
theorem ordered_posterior_log_quantizer {I : Type*} [Fintype I] (k : ℕ) (w p : I → ℝ)
    (pw : ∀ i, 0 < w i) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    let loss := fun x y : ℝ => -x*log y-(1-x)*log (1-y)
    let R := fun (f : I → Fin (k+1)) (y : Fin (k+1) → ℝ) => ∑ i,w i*loss (p i) (y (f i))
    let good := fun y : Fin (k+1) → ℝ => ∀ j,y j∈Set.Ioo (0:ℝ) 1
    let M := fun (f : I → Fin (k+1)) j => ∑ i with f i=j,w i
    let A := fun (f : I → Fin (k+1)) j => ∑ i with f i=j,w i*p i
    let opt := fun f y => good y ∧ ∀ g z,good z → R f y≤R g z
    (∃ f y,opt f y ∧ ∀ i j,p i≤p j → y (f i)≤y (f j)) ∧
      ∀ f y,opt f y → ∀ j,0<M f j → y j=A f j/M f j := by
  classical
  intro loss R good M A opt
  have proper x y (px : x∈Set.Ioo (0:ℝ) 1) (py : y∈Set.Ioo (0:ℝ) 1) :
      loss x x≤loss x y ∧ (loss x x=loss x y ↔ x=y) := by
    have l := log_le_sub_one_of_pos (div_pos py.1 px.1)
    have u := log_le_sub_one_of_pos (div_pos (sub_pos.mpr py.2) (sub_pos.mpr px.2))
    rw [log_div py.1.ne' px.1.ne'] at l
    rw [log_div (sub_pos.mpr py.2).ne' (sub_pos.mpr px.2).ne'] at u
    have e : x*(y/x)=y := by field_simp [px.1.ne']
    have a : (1-x)*((1-y)/(1-x))=1-y := by field_simp [(sub_pos.mpr px.2).ne']
    dsimp only [loss]; refine ⟨?_,⟨?_,fun h => h ▸ rfl⟩⟩
    · nlinarith only [mul_le_mul_of_nonneg_left l px.1.le,
        mul_le_mul_of_nonneg_left u (sub_pos.mpr px.2).le,e,a]
    intro eq; by_contra ne
    have s := log_lt_sub_one_of_pos (div_pos py.1 px.1)
      (fun z => ne ((div_eq_one_iff_eq px.1.ne').mp z).symm)
    rw [log_div py.1.ne' px.1.ne'] at s; nlinarith only [mul_lt_mul_of_pos_left s px.1,
      mul_le_mul_of_nonneg_left u (sub_pos.mpr px.2).le,e,a,eq]
  let mean := fun f j => if 0<M f j then A f j/M f j else 1/2
  have posM f j : 0<M f j ↔ (univ.filter (fun i => f i=j)).Nonempty := by
    constructor
    · intro h; by_contra emp; dsimp only [M] at h
      rw [not_nonempty_iff_eq_empty.mp emp,sum_empty] at h; exact h.false
    · intro h; exact sum_pos (fun i _ => pw i) h
  have valid f : good (mean f) := by
    intro j; dsimp only [mean]; split_ifs with h
    · have members := (posM f j).mp h
      exact ⟨div_pos (sum_pos (fun i _ => mul_pos (pw i) (hp i).1) members) h,(div_lt_one h).mpr
        (sum_lt_sum_of_nonempty members (fun i _ => by
            nlinarith only [mul_pos (pw i) (sub_pos.mpr (hp i).2)]))⟩
    · constructor <;> norm_num
  have row (f : I → Fin (k+1)) (y : Fin (k+1) → ℝ) j :
      (∑ i with f i=j,w i*loss (p i) (y j))=M f j*loss (mean f j) (y j) := by
    by_cases h : 0<M f j
    · have id : M f j*mean f j=A f j := by simp [mean,h,mul_div_cancel₀ _ h.ne']
      have eq i : w i*loss (p i) (y j)= -(w i*p i)*log (y j)-(w i-w i*p i)*log (1-y j) := by
        dsimp [loss]; ring
      simp only [eq,sum_sub_distrib,←sum_mul,sum_neg_distrib]
      change -A f j*log (y j)-(M f j-A f j)*log (1-y j)=_
      dsimp only [loss]; linear_combination (log (y j)-log (1-y j))*id
    · have empty := not_nonempty_iff_eq_empty.mp (fun ne => h ((posM f j).mpr ne))
      dsimp only [M]; simp [empty]
  have split f y : R f y=∑ j,M f j*loss (mean f j) (y j) := by
    dsimp only [R]; rw [←sum_fiberwise_of_maps_to (fun i (_ : i∈univ) => mem_univ (f i))]
    apply sum_congr rfl; intro j _; rw [←row]; apply sum_congr rfl
    intro i h; rw [(mem_filter.mp h).2]
  have compare f y (gy : good y) : R f (mean f)≤R f y ∧
      (R f (mean f)=R f y → ∀ j,0<M f j → mean f j=y j) := by
    have le j := mul_le_mul_of_nonneg_left (proper _ _ (valid f j) (gy j)).1
      (sum_nonneg (s := univ.filter fun i => f i=j) (fun i _ => (pw i).le))
    simp only [split]; refine ⟨sum_le_sum (fun j _ => le j),?_⟩; intro e j pos
    have eq := (sum_eq_sum_iff_of_le (fun j _ => le j)).mp e j (mem_univ _)
    exact (proper _ _ (valid f j) (gy j)).2.mp (mul_left_cancel₀ pos.ne' eq)
  obtain ⟨f,_,minF⟩ := exists_min_image univ (fun f : I → Fin (k+1) => R f (mean f)) univ_nonempty
  let y := mean f
  have best : opt f y := ⟨valid f,fun g z h => (minF g (mem_univ _)).trans (compare g z h).1⟩
  have choice x : ∃ j : Fin (k+1),∀ l,loss x (y j)≤loss x (y l) := by
    obtain ⟨j,_,s⟩ := exists_min_image univ (fun j => loss x (y j)) univ_nonempty
    exact ⟨j,fun l => s l (mem_univ _)⟩
  choose bin chooseBin using choice; let g := fun i => bin (p i)
  have lb : R g y≤R f y := sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_left (chooseBin (p i) (f i)) (pw i).le)
  constructor
  · refine ⟨g,y,⟨valid f,fun h z v => lb.trans (best.2 h z v)⟩,?_⟩; intro i j le
    rcases le.lt_or_eq with lt|eq
    · by_contra! bad; have a := chooseBin (p i) (g j); have b := chooseBin (p j) (g i)
      have di := log_lt_log (valid f (g j)).1 bad
      have dj := log_lt_log (sub_pos.mpr (valid f (g i)).2) (sub_lt_sub_left bad 1)
      change loss (p i) (y (g i))≤_ at a; change loss (p j) (y (g j))≤_ at b
      dsimp only [loss] at a b
      nlinarith only [a,b,mul_pos (sub_pos.mpr lt)
        (show 0<log (y (g i))-log (y (g j))+log (1-y (g j))-log (1-y (g i)) by
          linarith only [di,dj])]
    · dsimp only [g]; rw [eq]
  · intro g z h j pos; have cmp := compare g z h.1
    have eq := cmp.2 (le_antisymm cmp.1 (h.2 g (mean g) (valid g))) j pos
    simpa [mean,pos] using eq.symm

end MathlibExt.Probability
