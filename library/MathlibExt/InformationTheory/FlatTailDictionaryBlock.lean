/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **An optimal escape dictionary leaves a contiguous block of source probabilities.**
Code the explicit symbols at their true masses. The omitted symbols form a nonempty tail:
they share an escape prefix and are coded uniformly within it. The ideal excess length in
nats is the tail’s divergence from its common mean mass. Among tails of fixed cardinality,
every minimizer contains all symbols whose probabilities lie strictly between any two of
its probabilities. In particular, with distinct masses an optimal tail is an interval in
sorted order; it need not be a suffix of the least likely symbols.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.10, p. 267 (mismatched compression).
Proved here: the optimal common tail mass and the contiguous-block condition.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem flat_tail_dictionary_block {I : Type*} (p : I → ℝ)
    (hp : ∀ i, 0 < p i) (S : Finset I) (nonempty : S.Nonempty) :
    let avg := fun T : Finset I => (∑ i ∈ T,p i)/(T.card:ℝ)
    let E := fun T : Finset I => ∑ i ∈ T,p i*log (p i/avg T)
    let d := fun x u : ℝ => x*log (x/u)-x+u
    (∑ i ∈ S,d (p i) (avg S))=E S ∧ (∀ u>0,E S≤∑ i ∈ S,d (p i) u) ∧
      ((∀ T : Finset I,T.card=S.card → E S≤E T) →
        (∀ i∈S,∀ j∉S,d (p i) (avg S)≤d (p j) (avg S)) ∧
        ∀ i∈S,∀ k∈S,∀ j,p i<p j → p j<p k → j∈S) := by
  classical
  intro avg E d
  have pos (T : Finset I) (hn : T.Nonempty) : 0<avg T := div_pos (sum_pos (fun i _ => hp i) hn)
    (by exact_mod_cast card_pos.mpr hn)
  have total (T : Finset I) (hn : T.Nonempty) : (∑ i ∈ T,p i)=T.card*avg T := by
    dsimp only [avg]; field_simp [show (T.card:ℝ)≠0 by exact_mod_cast (card_pos.mpr hn).ne']
  have nonneg (x u : ℝ) (hx : 0<x) (hu : 0<u) : 0≤d x u := by
    have l := log_le_sub_one_of_pos (div_pos hu hx); rw [log_div hu.ne' hx.ne'] at l
    have z := mul_le_mul_of_nonneg_right l hx.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne',one_mul] at z
    dsimp only [d]; rw [log_div hx.ne' hu.ne']; linarith only [z]
  have split (T : Finset I) (hn : T.Nonempty) (u : ℝ) (hu : 0<u) :
      (∑ i ∈ T,d (p i) u)=E T+T.card*d (avg T) u := by
    have ap := pos T hn
    have e i : d (p i) u=p i*log (p i/avg T)+p i*(log (avg T)-log u-1)+u := by
      dsimp only [d]; rw [log_div (hp i).ne' hu.ne',log_div (hp i).ne' ap.ne']; ring
    simp_rw [e,sum_add_distrib,←sum_mul]; rw [total T hn]; dsimp only [E,d]
    rw [log_div ap.ne' hu.ne']; simp; ring
  have fit (T : Finset I) (hn : T.Nonempty) u (hu : 0<u) : E T≤∑ i ∈ T,d (p i) u := by
    rw [split T hn u hu]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) T.card) (nonneg _ _ (pos T hn) hu)]
  have base : (∑ i ∈ S,d (p i) (avg S))=E S := by
    rw [split S nonempty _ (pos S nonempty)]; simp [d,(pos S nonempty).ne']
  refine ⟨base,fit S nonempty,?_⟩; intro best
  have cut i (hi : i∈S) j (hj : j∉S) : d (p i) (avg S)≤d (p j) (avg S) := by
    let T := insert j (S.erase i); have out : j∉S.erase i := fun h => hj (mem_of_mem_erase h)
    have sz : T.card=S.card := by
      dsimp only [T]; rw [card_insert_of_notMem out,card_erase_add_one hi]
    have ft := fit T (insert_nonempty ..) (avg S) (pos S nonempty)
    have opt := (best T sz).trans ft; rw [←base] at opt
    dsimp only [T] at opt; rw [sum_insert out] at opt
    have old := sum_erase_add (s:=S) (fun h => d (p h) (avg S)) hi; linarith only [old,opt]
  refine ⟨cut,?_⟩; intro i hi k hk j ij jk; by_contra miss
  have a := cut _ hi _ miss; have c := cut _ hk _ miss
  have chord := strictConvexOn_mul_log.secant_strict_mono_aux1 (hp i).le (hp k).le ij jk
  have shift x (hx : 0<x) : d x (avg S)=x*log x-x*log (avg S)-x+avg S := by
    dsimp only [d]; rw [log_div hx.ne' (pos S nonempty).ne']; ring
  rw [shift _ (hp i),shift _ (hp j)] at a; rw [shift _ (hp k),shift _ (hp j)] at c
  nlinarith only [mul_le_mul_of_nonneg_left a (sub_pos.mpr jk).le,
    mul_le_mul_of_nonneg_left c (sub_pos.mpr ij).le,chord]

end InformationTheory
