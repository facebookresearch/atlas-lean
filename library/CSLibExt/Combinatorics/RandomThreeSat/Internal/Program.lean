/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducing the propagation problem to inequalities between functions on counts
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Occupancy Board Census Filter Topology
open scoped BigOperators

variable {n : ℕ}

/-- Counts of an unexposed frame with no pending tokens. -/
def Frame.counts (F : Frame n) : Census n := (initial F).snap

-- The variables of a frame start unmarked.
private theorem Frame.counts_deg (F : Frame n) (v : Fin n) (b : Bool) :
    F.counts.d v b = count F.label (v,b) := by
  simp [Frame.counts, initial, snap, deg, Occupancy.count]

-- The score of an initial census is the corresponding degree statistic.
theorem Frame.counts_score (F : Frame n) (f : TestFn) : F.counts.score f = stat F.label f := by
  simp only [Census.score, Frame.counts_deg, stat]

-- A valid frame starts with proper live clauses.
private theorem Frame.Valid.proper {F : Frame n} (hv : F.Valid) : (initial F).Proper :=
  fun c _ => hv c

-- A valid frame starts with equal numbers of positions and tokens.
theorem Frame.Valid.balanced {F : Frame n} (hv : F.Valid) : F.counts.Balanced := hv.proper.balanced

-- A frame initially has no pending occurrence or retired position.
theorem Frame.quiet (F : Frame n) : F.counts.Quiet := by
  simp [Frame.counts,initial,snap,Quiet,waiting,pending,Board.dust]

-- The clause count at the beginning of an episode.
theorem Frame.initial_clauses (F : Frame n) (k : ℕ) : ((initial F).clauses k : ℝ) = F.num k := by
  classical
  simp only [initial,clauses,Frame.num,true_and, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rfl

-- On a clean board without pending tokens, closing preserves the census.
private theorem Board.close_snap {B : Board n} (hc : B.Clean) (hw : B.snap.waiting = 0) :
    (B.close hc).counts = B.snap := by
  have hcnt (k : ℕ) : (initial (B.close hc)).clauses k = B.clauses k := by
    exact Nat.cast_injective (R := ℝ) (((B.close hc).initial_clauses k).trans (close_counts hc k))
  have hq : (initial (B.close hc)).pending = B.pending := by
    funext b
    simp [pending,initial,free_of_zero hw]
  have hd : (initial (B.close hc)).deg = B.deg := by
    funext v b
    change (B.close hc).counts.d v b = B.deg v b
    rw [Frame.counts_deg]
    simp only [deg,free_of_zero hw,true_and]
    rfl
  have hdust : (initial (B.close hc)).dust = B.dust := by
    rw [clean_dust hc]; exact (B.close hc).quiet.2
  rw [Frame.counts,snap,snap,hcnt,hcnt,hq,hdust,hd]

private theorem choose_snap (F : Frame n) (v : Fin n) (b : Bool) :
    (Board.choose F v b).snap = F.counts.marked v b := by
  have hq (c : Bool) : (Board.choose F v b).pending c =
      count F.label (v,if c then b else !b) := by
    unfold pending Occupancy.count
    change (∑ t : F.T, if (if (F.label t).1 = v then some (decide ((F.label t).2 = b)) else none)
      = some c then (1 : ℕ) else 0) = _
    refine sum_congr rfl fun t _ => ?_
    rcases ht : F.label t with ⟨w,d⟩
    by_cases hw : w = v <;> cases d <;> cases b <;> cases c <;> simp [hw]
  have hd : (Board.choose F v b).deg = fun w c => if w = v then 0 else F.counts.d w c := by
    funext w c
    rw [Frame.counts_deg]
    by_cases h : w = v
    · subst w
      simp only [↓reduceIte]
      refine sum_eq_zero fun t _ => ?_
      by_cases he : F.label t = (v,c) <;> simp [Board.choose,he]
    · simp only [h,↓reduceIte,deg,Occupancy.count]
      refine sum_congr rfl fun t _ => ?_
      by_cases he : F.label t = (w,c) <;> simp [Board.choose,he,h]
  have hp : (Board.choose F v b).pending = (F.counts.marked v b).q := by
    funext c
    rw [hq]
    simp only [marked,Frame.counts_deg]
    simp [Frame.counts,snap,initial,pending]
  rw [snap,hd,hp]
  rfl

private theorem solo_snap (F : Frame n) (t : F.T) (c : Bool) :
    (chooseOne F t c).snap = F.counts.solo (F.label t).1 (F.label t).2 c := by
  classical
  have hq : (chooseOne F t c).pending = (F.counts.solo (F.label t).1 (F.label t).2 c).q := by
    funext b
    have he : (chooseOne F t c).pending b = if c = b then 1 else 0 := by
      change (∑ x : F.T, if (if x = t then some c else none) = some b then (1 : ℕ) else 0) = _
      rw [sum_eq_single t]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [he]
    simp [Census.solo,Frame.counts,snap,initial,pending]
  have hd : (chooseOne F t c).deg = F.counts.dec (F.label t).1 (F.label t).2 := by
    funext v b
    rw [dec,Frame.counts_deg]
    have he : count F.label (v,b) = (if (F.label t).1 = v ∧ (F.label t).2 = b then 1 else 0) +
        (chooseOne F t c).deg v b := by
      unfold Occupancy.count
      change _ = _ + ∑ x : F.T, if (if x = t then some c else none) = none ∧
        F.label x = (v,b) then (1 : ℕ) else 0
      rw [Fintype.sum_eq_add_sum_subtype_ne _ t]
      conv_rhs => rhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ t]
      simp only [Prod.ext_iff,↓reduceIte,reduceCtorEq,false_and,zero_add]
      apply congrArg (fun a : ℕ => (if (F.label t).1 = v ∧ (F.label t).2 = b then 1 else 0) + a)
      refine sum_congr rfl fun x _ => ?_
      simp [x.property]
    omega
  rw [snap,hq,hd]
  rfl

/-- Set one variable or assign a truth value to a single pure occurrence. -/
inductive Pick (x : Census n) : Census n → Prop where
  /-- Set a variable to an arbitrary Boolean value. -/
  | whole (v : Fin n) (b : Bool) : Pick x (x.marked v b)
  /-- Set the truth value of one pure token. -/
  | pure (v : Fin n) (b c : Bool) (h : 0 < x.d v b) (hp : x.d v (!b) = 0) :
      Pick x (x.solo v b c)

private theorem pick_board (F : Frame n) (hv : F.Valid) {x : Census n} (h : Pick F.counts x) :
    ∃ B : Board n, B.snap = x ∧ B.Proper ∧ B.Clean ∧ F.failure ≤ B.risk true := by
  cases h with
  | whole v b => exact ⟨Board.choose F v b,choose_snap _ _ _,fun c _ => hv c,
      fun _ => trivial,choose_bound _ _ _⟩
  | pure v b c ht hp =>
    obtain ⟨t,_,he⟩ := (deg_pos_iff (initial F) v b).mp ht
    change F.T at t
    change F.label t = (v,b) at he
    have h₀ : (initial F).Pure t := by
      apply (pure_iff (B := initial F) t).mpr
      change F.counts.d (F.label t).1 (!(F.label t).2) = 0
      rw [he]; exact hp
    exact ⟨chooseOne F t c,by rw [solo_snap,he],fun i _ => hv i,fun _ => trivial,
      chooseOne_bound _ _ _ h₀⟩

/-- An upper bound on all valid frames with given counts. -/
def Upper (f : Census n → ℝ) : Prop := ∀ F : Frame n, F.Valid → F.failure ≤ f F.counts

/-- At balanced quiet states below unit cost, allow idling or a priced free decision. -/
def Propagate (f g : Census n → ℝ) : Prop := ∀ x : Census n, x.Balanced → x.Quiet → f x < 1 →
  g x ≤ f x ∨ ∃ V : Price n, Comparison V ∧
    (∀ y : Census n, y.Balanced → y.Quiet → ∀ b, g y ≤ V b y) ∧
    ∃ y, Pick x y ∧ V true y ≤ f x

-- A backward count inequality transports any upper bound on failure.
private theorem Propagate.upper {f g : Census n → ℝ} (h : Propagate f g)
    (hg : Upper g) : Upper f := by
  intro F hv
  rcases le_or_gt 1 (f F.counts) with ht|ht
  · exact (F.failure_mem.2.trans ht)
  rcases h F.counts hv.balanced F.quiet ht with h₀|⟨V,hV,he,y,hy,hf⟩
  · exact (hg F hv).trans h₀
  obtain ⟨B,hB,hp,hc,hr⟩ := pick_board F hv hy
  refine hr.trans ((comparison hV ?_ B true hp (fun _ => hc)).trans (hB.symm ▸ hf))
  intro E a hclean hproper hw
  have h₀ := hg _ (hproper.close_valid hclean)
  rw [close_snap hclean hw] at h₀
  exact h₀.trans (he _ hproper.balanced ⟨hw,clean_dust hclean⟩ a)

-- Iterate single-step comparisons backwards from a terminal upper bound.
theorem propagate_many (T : ℕ) (f : ℕ → Census n → ℝ)
    (h : ∀ i < T, Propagate (f i) (f (i + 1))) (he : Upper (f T)) : Upper (f 0) := by
  suffices ∀ i : ℕ, i ≤ T → Upper (f (T-i)) from by simpa using this T le_rfl
  intro i hi
  induction i with
  | zero => simpa using he
  | succ i ih =>
    have hh := h (T-(i+1)) (by omega)
    rw [show T-(i+1)+1 = T-i by omega] at hh
    exact hh.upper (ih (by omega))

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
