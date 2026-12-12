/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Calibrating an express lane from prefix costs and its terminal mean occupancy -/

@[expose] public section
namespace ExpressMean

/-- **The express readout records expected promoted count and trailing unpromoted length.**
Sites are promoted independently with the supplied position-specific probabilities.
Each promoted site adds one express step; after the last such site the search scans
the unpromoted suffix. The sum of the two entries is the search bill.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random steps.
The two-level search readout is local. Defined here. -/
def stats (p : Nat → ℚ) : Nat → ℚ × ℚ
  | 0 => (0,0)
  | k+1 => let s := stats p k; (s.1+p k,(1-p k)*(1+s.2))

/-- **The mean of a history statistic averages over both choices at every position.**
The most recent promotion bit is listed first. At each site both possible outcomes
are weighted independently of the preceding history.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies random computation
paths. The biased finite mean is local. Defined here. -/
def mean (p : Nat → ℚ) : Nat → (List Bool → ℚ) → ℚ
  | 0, f => f []
  | k+1, f => p k*mean p k (fun l => f (true::l))+(1-p k)*mean p k (fun l => f (false::l))

/-- **The readout is the mean promoted count and the mean length of the run since a promotion.**
The identities use actual finite promotion histories, including the all-failure case.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random computation
steps. The prefix cost calculation is local. Proved here. -/
theorem observable (p : Nat → ℚ) (n : Nat) :
    stats p n=(mean p n (fun l => (l.count true:ℚ)),
      mean p n (fun l => ((l.takeWhile (!·)).length:ℚ))) := by
  have shift (k : Nat) (f : List Bool → ℚ) (c : ℚ) :
      mean p k (fun l => f l+c)=mean p k f+c := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      dsimp only [mean]; rw [ih (fun l => f (true::l)),ih (fun l => f (false::l))]; ring
  have zero k : mean p k (fun _ => 0)=0 := by induction k with
    | zero => rfl
    | succ k ih => simp [mean,ih]
  induction n with
  | zero => simp [stats,mean]
  | succ n ih =>
    simp only [stats,ih,mean,Prod.mk.injEq]
    simp only [List.count_cons,List.takeWhile_cons,Nat.cast_add,
      Nat.cast_one,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
      List.length_nil,List.length_cons,Nat.cast_zero]
    constructor
    · simp [shift]; ring
    · rw [zero,shift]; ring

/-- **Prefix mean search costs and the terminal mean express size determine the lane law.**
Assume every promotion probability is strictly between zero and one on the observed
horizon. If two laws match the cost curve, any discrepancy at the first site orders
the two expected scan tails strictly in the opposite direction throughout the curve.
The endpoint occupancy then resolves this ambiguity. Without that extra observation,
even distinct one-site biases have identical mean search cost.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite random
choices. The identifiability and ambiguity are local. Proved here. -/
theorem identify (p q : Nat → ℚ) (n : Nat) (pp : ∀ j < n, 0 < p j ∧ p j < 1)
    (pq : ∀ j < n, 0 < q j ∧ q j < 1) :
    let bill := fun r k => (stats r k).1+(stats r k).2
    let same := ∀ k≤n,bill p k=bill q k
    ((same ∧ (stats p n).1=(stats q n).1) ↔ ∀ j<n,p j=q j) ∧
      (same → p 0<q 0 → ∀ k,0<k → k≤n → (stats q k).2<(stats p k).2) ∧ bill p 1=bill q 1 := by
  intro bill same
  have pos r (ok : ∀ j<n,0<r j ∧ r j<1) k (kn : k≤n) : 0≤(stats r k).2 := by
    induction k with
    | zero => rfl
    | succ k ih => change 0≤(1-r k)*(1+(stats r k).2); have h := ih (by omega)
                   exact mul_nonneg (sub_nonneg.mpr (ok k (by omega)).2.le) (by linarith)
  have strict r (ok : ∀ j<n,0<r j ∧ r j<1) k (kn : k+1≤n) : 0<(stats r (k+1)).2 :=
    mul_pos (sub_pos.mpr (ok k (by omega)).2) (by linarith [pos r ok k (by omega)])
  have step r k : bill r (k+1)-bill r k=1-r k*(stats r k).2 := by dsimp [bill,stats]; ring
  have push (r s : Nat → ℚ) (ra : ∀ j<n,0<r j ∧ r j<1) (sa : ∀ j<n,0<s j ∧ s j<1)
      (eq : ∀ k≤n,bill r k=bill s k) (start : r 0<s 0) k (pk : 0<k) (kn : k≤n) :
      (stats s k).2<(stats r k).2 := by
    cases k with
    | zero => omega
    | succ k => induction k with
      | zero => simpa [stats] using start
      | succ k ih =>
        have gap := ih (by omega) (by omega)
        have d := step r (k+1); rw [eq _ (by omega),eq _ (by omega),step] at d
        have x := strict r ra k (by omega); have y := strict s sa k (by omega)
        have prod : s (k+1)*(stats s (k+1)).2=r (k+1)*(stats r (k+1)).2 := by linarith
        have less : r (k+1)<s (k+1) := by
          by_contra! le; have v := mul_lt_mul_of_pos_left gap (ra (k+1) (by omega)).1
          have w := mul_le_mul_of_nonneg_right le y.le; linarith
        change (1-s (k+1))*(1+(stats s (k+1)).2)<(1-r (k+1))*(1+(stats r (k+1)).2)
        exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr (sa (k+1) (by omega)).2) |>.trans
          (mul_lt_mul_of_pos_right (by linarith) (by linarith))
  refine ⟨⟨?_,?_⟩,push p q pp pq,by simp [bill,stats]⟩
  · rintro ⟨b,occ⟩; by_cases nn : n=0; · subst n; simp
    have top : (stats p n).2=(stats q n).2 := by have e := b n le_rfl; dsimp [bill] at e; linarith
    have initial : p 0=q 0 := by
      rcases lt_trichotomy (p 0) (q 0) with l|e|r
      · exact ((push p q pp pq b l n (by omega) le_rfl).ne top.symm).elim
      · exact e
      · exact ((push q p pq pp (fun k h => (b k h).symm) r n (by omega) le_rfl).ne top).elim
    have equal k (kn : k<n) : p k=q k ∧ stats p k=stats q k := by
      induction k with
      | zero => exact ⟨initial,rfl⟩
      | succ k ih =>
        obtain ⟨rate,earlier⟩ := ih (by omega); have e : stats p (k+1)=stats q (k+1) := by
          simp only [stats,rate,earlier]
        have d := step p (k+1); rw [b _ (by omega),b _ (by omega),step,e] at d
        have h := strict q pq k (by omega); exact ⟨mul_right_cancel₀ h.ne' (by linarith),e⟩
    exact fun j h => (equal j h).1
  · intro eq; have states k (kn : k≤n) : stats p k=stats q k := by
      induction k with | zero => rfl | succ k ih => simp only [stats,ih (by omega),eq k (by omega)]
    exact ⟨fun k h => by dsimp [bill]; rw [states k h],congrArg Prod.fst (states _ le_rfl)⟩

end ExpressMean
