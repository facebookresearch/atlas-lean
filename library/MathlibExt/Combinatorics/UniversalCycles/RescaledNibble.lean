/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ExposureRestriction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational rescaling of the original weights between rounds
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Uniform spread tile system.** Each indexed tile has $k$ edges. Each rational weight is
nonnegative and at most $C/n$ as a real number, and the sum of weights of tiles containing any
two given distinct edges is at most $C/n$. Repeated indexed tiles contribute separately. No
positivity of the scale $n$ is required: real division gives $C/0=0$, forcing every indexed
weight to vanish when $n=0$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; spread parameters)][glockKuhnLoOsthus2023]. -/
@[expose] public def SpreadTiles {I E : Type*} [Fintype I] [DecidableEq E] (P : I → Finset E)
    (w : I → ℚ) (k n : ℕ) (C : ℝ) : Prop := (∀ i, (P i).card = k ∧ 0 ≤ w i ∧ (w i : ℝ) ≤ C/n) ∧
      ∀ e f : E, e ≠ f → (∑ i, if e ∈ P i ∧ f ∈ P i then (w i : ℝ) else 0) ≤ C/n

private theorem normalizer (η A γ ξ : ℝ) (hη : 0 < η) (ha : 0 < A) (hg : 0 < γ) (hx : 0 < ξ) :
    ∃ ρ : ℚ, 0 < ρ ∧ (ρ : ℝ) ≤ η / A ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ξ/2 ∧
      ∀ W : ℝ, |W - A| ≤ δ → |(ρ : ℝ)*W - η| ≤ γ := by
  have room : max 0 ((η - γ/2)/A) < η/A := max_lt (div_pos hη ha)
    ((div_lt_div_iff_of_pos_right ha).mpr (by linarith))
  obtain ⟨ρ,lo,hi⟩ := exists_rat_btwn room
  have rp : 0 < (ρ : ℝ) := (le_max_left ..).trans_lt lo
  have below := (div_lt_iff₀ ha).mp ((le_max_right ..).trans_lt lo)
  have above := (lt_div_iff₀ ha).mp hi
  let δ := min 1 (min (ξ/2) ((γ/2)/(ρ:ℝ)))
  have dp : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hx) (div_pos (half_pos hg) rp))
  refine ⟨ρ,by exact_mod_cast rp,hi.le,δ,dp,min_le_left ..,
    (min_le_right ..).trans (min_le_left ..),?_⟩
  intro W near
  have wiggle : δ * (ρ : ℝ) ≤ γ/2 := (le_div_iff₀ rp).mp ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨wl,wh⟩ := abs_le.mp near
  apply abs_le.mpr; constructor <;> nlinarith [mul_le_mul_of_nonneg_left wl rp.le,
    mul_le_mul_of_nonneg_left wh rp.le]

private theorem masked {m : ℕ} (L : Finset (Fin m)) (w : Fin m → ℚ) (ρ : ℚ) (F : Fin m → Prop)
    [DecidablePred F] :
    (∑ i, if F i then ((if i ∈ L then ρ * w i else 0 : ℚ) : ℝ) else 0) =
      (ρ : ℝ) * (∑ i ∈ L, if F i then (w i : ℝ) else 0) := by
  classical
  have eq : L = Finset.univ.filter (· ∈ L) := by simp
  conv_rhs => rw [eq,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; by_cases h : i ∈ L <;> by_cases f : F i <;> simp [h,f]

/-- **An iterable exposure from the original tile weights.** Fix $k>0$, $d\ge0$, $C,\eta,\xi>0$
and $0<A\le1$. There are $\delta,N>0$ such that for $n\ge N$ a size-$k$ tile system with
nonnegative rational weights and individual and distinct-pair weight bounds $C/n$ has the
following property. The available tiles and tests lie in $H$, $|T_j|\le n$, $|H|+2|J|\le3n^d$,
and the live weight of each host edge is within $\delta$ of $A$. There exists a Boolean outcome
whose isolated tiles are available and disjoint and avoid the untouched host $S\subseteq H$.
Surviving available tiles and untouched test parts lie in $S$. At each edge of $S$ the surviving
weight is within $\xi$ of $Ae^{-(k-1)\eta}$; each untouched test size is within $\xi n$ of
$|T_j|e^{-\eta}$ and its collision waste is at most $C_k\eta^2 n$, with $C_k=2k(k+1)((4k+1)/\log
2+1)$. The proof constructs a marking law by rescaling the weights; the conclusion selects an
outcome, not a law.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; rational rescaling and same-outcome restriction)][glockKuhnLoOsthus2023]. -/
public theorem rescaled_nibble_step (k d : ℕ) (hk : 0 < k) (η C A ξ : ℝ) (hη : 0 < η)
    (hc : 0 < C) (ha : 0 < A) (a1 : A ≤ 1) (hx : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    ∀ {m : ℕ} {E J : Type*} [DecidableEq E] [Fintype J] (P : Fin m → Finset E) (w : Fin m → ℚ),
      SpreadTiles P w k n C → ∀ (L : Finset (Fin m)) (H : Finset E) (T : J → Finset E),
      (∀ i ∈ L, P i ⊆ H) → (∀ j, T j ⊆ H) → (∀ j, (T j).card ≤ n) →
      H.card + 2 * Fintype.card J ≤ 3 * n ^ d →
      (∀ e ∈ H, |liveWeight P L (fun i ↦ (w i : ℝ)) e - A| ≤ δ) → ∃ b : Fin m → Bool,
      let K := isolatedTiles P b
      let D := survivingTiles P L b
      let S := untouchedPart P H b
      K ⊆ L ∧ (↑K : Set (Fin m)).PairwiseDisjoint P ∧ Disjoint S (K.biUnion P) ∧
      D ⊆ L ∧ (∀ i ∈ D, P i ⊆ S) ∧ S ⊆ H ∧ (∀ j, untouchedPart P (T j) b ⊆ S) ∧
      (∀ e ∈ S, |liveWeight P D (fun i ↦ (w i : ℝ)) e - A * Real.exp (-(((k-1 : ℕ) : ℝ)*η))| ≤ ξ) ∧
      ∀ j, |((untouchedPart P (T j) b).card : ℝ) - (T j).card * Real.exp (-η)| ≤ ξ*n ∧
        ((collisionWaste P (T j) b).card : ℝ) ≤ collisionCoefficient k * η^2 * n := by
  classical
  let C' := (1 + η/A) * C
  have bigger : C ≤ C' := by dsimp only [C']; nlinarith [mul_pos (div_pos hη ha) hc]
  obtain ⟨γ,gp,M,mp,run⟩ := uniform_tracked_exposure k d hk η C' (ξ/2) hη (hc.trans_le bigger)
    (half_pos hx)
  obtain ⟨ρ,rp,ru,δ,dp,d1,dx,track⟩ := normalizer η A γ ξ hη ha gp hx
  obtain ⟨N,upper⟩ := exists_nat_gt C'
  refine ⟨δ,dp,max M N + 1,Nat.succ_pos _,?_⟩
  intro n big m E J de fj P w spread L H T inH test short events near
  have npos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have rpos : 0 ≤ (ρ : ℝ) := by exact_mod_cast rp.le
  have rc : (ρ:ℝ) * (C/n) ≤ C'/n := by
    rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ npos.le
    exact mul_le_mul_of_nonneg_right (by linarith : (ρ:ℝ) ≤ 1 + η/A) hc.le
  have unit : C'/n ≤ 1 := (div_le_iff₀ npos).mpr (by
    rw [one_mul]; exact upper.le.trans (by exact_mod_cast (by omega : N ≤ n)))
  let p (i : Fin m) := if i ∈ L then ρ * w i else 0
  let v (i : Fin m) := (w i : ℝ)
  have atom (i) : (p i : ℝ) ≤ C'/n := by
    by_cases hi : i ∈ L
    · simpa only [p,ite_eq_left hi,Rat.cast_mul] using
        (mul_le_mul_of_nonneg_left (spread.1 i).2.2 rpos).trans rc
    · simp only [p,ite_eq_right hi,Rat.cast_zero]; positivity
  have valid (i) : 0 ≤ p i ∧ p i ≤ 1 := by
    refine ⟨?_,by exact_mod_cast (atom i).trans unit⟩
    dsimp only [p]; split_ifs; · exact mul_nonneg rp.le (spread.1 i).2.1
    · exact le_rfl
  have original (e f : E) (ne : e ≠ f) : (∑ i ∈ L, if e ∈ P i ∧ f ∈ P i then v i else 0) ≤ C/n :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) (fun i _ _ ↦ by
      split_ifs; · dsimp only [v]; exact_mod_cast (spread.1 i).2.1
      · exact le_rfl)).trans (spread.2 e f ne)
  have degree (e : E) : (∑ i, if e ∈ P i then (p i : ℝ) else 0) = (ρ:ℝ) * liveWeight P L v e := by
    rw [liveWeight,Finset.sum_filter]; exact masked L w ρ (fun i ↦ e ∈ P i)
  have load (e) (he : e ∈ H) : |(∑ i, if e ∈ P i then (p i : ℝ) else 0) - η| ≤ γ := by
    rw [degree]; exact track _ (near e he)
  have allE (e : E) : (∑ i, if e ∈ P i then (p i : ℝ) else 0) ≤ η + γ := by
    by_cases he : e ∈ H
    · linarith [(abs_le.mp (load e he)).2]
    · rw [degree]
      have none : (L.filter fun i ↦ e ∈ P i) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun i hi ↦ he (inH i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2))
      simp only [liveWeight,none,Finset.sum_empty,mul_zero]; linarith
  obtain ⟨b,pos,roots,stars⟩ := run n (by omega) P L H T inH test short events v
    (fun i _ ↦ by dsimp only [v]; exact_mod_cast (spread.1 i).2.1)
    (fun e he ↦ by have h := (abs_le.mp (near e he)).2; change liveWeight P L v e ≤ 2; linarith)
    p valid (fun i ↦ (spread.1 i).1.le) (fun i _ ↦ (spread.1 i).1) atom
    (fun e _ f ne ↦ (original e f ne.symm).trans (div_le_div_of_nonneg_right bigger npos.le))
    load allE (fun e f ne ↦ by
      rw [show (∑ i, if e ∈ P i ∧ f ∈ P i then (p i : ℝ) else 0) = _ from
        masked L w ρ (fun i ↦ e ∈ P i ∧ f ∈ P i)]
      exact (mul_le_mul_of_nonneg_left (original e f ne) rpos).trans rc)
  obtain ⟨ks,sep,dis,ds,inside,sub,tests⟩ := exposure_restriction P H L p b inH
    (fun i hi ↦ by simp [p,hi]) pos
  refine ⟨b,ks,sep,dis,ds,inside,sub,fun j ↦ tests _ (test j),fun e he ↦ ?_,
    fun j ↦ ⟨?_,(stars j).2⟩⟩
  · let α := Real.exp (-(((k-1 : ℕ) : ℝ)*η))
    have a0 : 0 ≤ α := (Real.exp_pos _).le
    have aU : α ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hη.le))
    apply (abs_sub_le _ (liveWeight P L v e * α) _).trans
    rw [← sub_mul,abs_mul,abs_of_nonneg a0]
    have le := mul_le_mul (near e (sub he)) aU a0 dp.le
    have first := roots e he; change |_ - liveWeight P L v e * α| ≤ ξ/2 at first
    dsimp only [v] at *; linarith only [first,le,dx]
  · exact (stars j).1.trans (mul_le_mul_of_nonneg_right (half_le_self hx.le) npos.le)

end MathlibExt.Combinatorics.UniversalCycles
