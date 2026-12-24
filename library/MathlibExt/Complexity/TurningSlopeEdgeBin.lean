/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private def rightStep (s : ℤ) (f : ℝ) (p q : ℤ → ℝ) (i : ℤ) := (1-f)*p (i-s)+f*q (i-s)
private def leftStep (s : ℤ) (f : ℝ) (p q : ℤ → ℝ) (i : ℤ) := f*p (i+s)+(1-f)*q (i+s)
private theorem lastCell (s U : ℤ) (ps : 0 < s) (f : ℝ) (hf : f ∈ Ioo (0 : ℝ) 1)
    (p q : ℤ → ℝ) (nn : ∀ i, 0 ≤ p i ∧ 0 ≤ q i) (top : 0 < p U + q U)
    (tail : ∀ i > U, p i = 0 ∧ q i = 0) :
    0<rightStep s f p q (U+s) ∧ leftStep s f p q (U+s)=0 ∧
      ∀ i>U+s,rightStep s f p q i=0 ∧ leftStep s f p q i=0 := by
  dsimp only [rightStep,leftStep]; rw [add_sub_cancel_right]
  have t := tail (U+s+s) (by omega); rw [t.1,t.2,mul_zero,mul_zero,add_zero]
  have m := mul_nonneg (sub_nonneg.mpr hf.2.le) (nn U).1; have n := mul_nonneg hf.1.le (nn U).2
  refine ⟨?_,rfl,?_⟩
  · by_cases l : 0<p U
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hf.2) l) n
    · exact add_pos_of_nonneg_of_pos m (mul_pos hf.1 (by linarith only [top,not_lt.mp l]))
  · intro i hi; have a := tail (i-s) (by omega); have b := tail (i+s) (by omega)
    rw [a.1,a.2,b.1,b.2]; simp

/-- **An advancing edge bin calibrates a hidden turning slope on the integer lattice.**
An ensemble of paths has unknown nonnegative mass profiles for rightward and leftward
motion. Their common observed rightmost occupied site is $U$; no lower cutoff is needed.
At each tick independently reverse direction with a fixed unknown probability strictly
between zero and one, then move by a fixed unknown positive integer step $s$. Only the
combined profiles now and one tick later are read. Also read the single outermost bin two
ticks later, at $U+2s$ (the first advance already gives $s$). These readings recover the
step and turn chance. If the chance is not one half they also recover both original
profiles everywhere. At one half only their sum is identifiable. The regression shows two
interior turn chances can agree on both complete profiles before the final edge reading.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite choices. The
edge-bin and hidden slope-profile calibration is derived here. -/
theorem turning_slope_edge_bin (U s S : ℤ) (ps : 0 < s) (pS : 0 < S) (f F : ℝ)
    (hf : f ∈ Ioo (0 : ℝ) 1) (hF : F ∈ Ioo (0 : ℝ) 1) (p q P Q : ℤ → ℝ)
    (nn : ∀ i, 0 ≤ p i ∧ 0 ≤ q i ∧ 0 ≤ P i ∧ 0 ≤ Q i)
    (top : 0 < p U + q U ∧ 0 < P U + Q U)
    (endAt : ∀ i > U, p i = 0 ∧ q i = 0 ∧ P i = 0 ∧ Q i = 0) :
    let A := fun (s : ℤ) (f : ℝ) (p q : ℤ → ℝ) (i : ℤ) => (1-f)*p (i-s)+f*q (i-s)
    let B := fun (s : ℤ) (f : ℝ) (p q : ℤ → ℝ) (i : ℤ) => f*p (i+s)+(1-f)*q (i+s)
    let nxt := fun s f p q i => A s f p q i+B s f p q i
    let second := fun s f p q => nxt s f (A s f p q) (B s f p q)
    ((∀ i,p i+q i=P i+Q i) ∧ (∀ i,nxt s f p q i=nxt S F P Q i) ∧
      second s f p q (U+2*s)=second S F P Q (U+2*s)) ↔
      s=S ∧ f=F ∧ ((p=P ∧ q=Q) ∨ (f=1/2 ∧ ∀ i,p i+q i=P i+Q i)) := by
  intro A B nxt second
  have a := lastCell s U ps f hf p q (fun i => ⟨(nn i).1,(nn i).2.1⟩) top.1
    (fun i h => ⟨(endAt i h).1,(endAt i h).2.1⟩)
  have b := lastCell S U pS F hF P Q (fun i => (nn i).2.2) top.2 (fun i h => (endAt i h).2.2)
  change 0<A s f p q (U+s) ∧ B s f p q (U+s)=0 ∧ ∀ i>U+s,A s f p q i=0 ∧ B s f p q i=0 at a
  change 0<A S F P Q (U+S) ∧ B S F P Q (U+S)=0 ∧ ∀ i>U+S,A S F P Q i=0 ∧ B S F P Q i=0 at b
  constructor
  · rintro ⟨m,h,v⟩; have same : s=S := by
      rcases lt_trichotomy s S with lt|eq|lt
      · have z := a.2.2 (U+S) (by omega); have t := h (U+S); dsimp only [nxt] at t
        rw [z.1,z.2,b.2.1] at t; linarith only [t,b.1]
      · exact eq
      · have z := b.2.2 (U+s) (by omega); have t := h (U+s); dsimp only [nxt] at t
        rw [z.1,z.2,a.2.1] at t; linarith only [t,a.1]
    subst S; have edge := h (U+s); dsimp only [nxt] at edge
    rw [a.2.1,b.2.1,add_zero,add_zero] at edge
    have za := a.2.2 (U+2*s+s) (by omega); have zb := b.2.2 (U+2*s+s) (by omega)
    change (1-f)*A s f p q (U+2*s-s)+f*B s f p q (U+2*s-s)+
      (f*A s f p q (U+2*s+s)+(1-f)*B s f p q (U+2*s+s))=_ at v
    change _=(1-F)*A s F P Q (U+2*s-s)+F*B s F P Q (U+2*s-s)+
      (F*A s F P Q (U+2*s+s)+(1-F)*B s F P Q (U+2*s+s)) at v
    rw [show U+2*s-s=U+s by omega,za.1,za.2,zb.1,zb.2,a.2.1,b.2.1,←edge] at v
    have eq : f=F := by apply mul_right_cancel₀ a.1.ne'; linear_combination -v
    subst F; refine ⟨rfl,rfl,?_⟩; by_cases fair : f=1/2; · exact Or.inr ⟨fair,m⟩
    have recurs i : p i-P i=p (i+2*s)-P (i+2*s) := by
      have row := h (i+s); dsimp only [nxt,A,B] at row
      rw [add_sub_cancel_right,show i+s+s=i+2*s by omega] at row
      apply mul_left_cancel₀ (show 1-2*f≠0 by intro z; exact fair (by linarith only [z]))
      linear_combination row-f*(m i)-(1-f)*(m (i+2*s))
    have equal i : p i=P i := by
      have prog (n : ℕ) : ∀ j : ℤ, U<j+n*(2*s) → p j=P j := by
        induction n with
        | zero => intro j up; have t := endAt j (by simpa using up); rw [t.1,t.2.2.1]
        | succ n ih =>
          intro j up; have t := ih (j+2*s) (by push_cast at up; linarith only [up])
          linarith only [recurs j,t]
      let n := (U-i).toNat+1
      apply prog n; have z : (U-i).toNat ≥ U-i := by omega
      have one : (1:ℤ)≤2*s := by omega
      have v := mul_le_mul_of_nonneg_left one (show (0:ℤ)≤n by exact_mod_cast Nat.zero_le n)
      dsimp only [n] at v ⊢; omega
    exact Or.inl ⟨funext equal,funext fun i => by linarith only [m i,equal i]⟩
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,m⟩⟩
    · exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
    · have ax i : A s (1/2) p q i=A s (1/2) P Q i := by
        dsimp only [A]; linear_combination (m (i-s))/2
      have bx i : B s (1/2) p q i=B s (1/2) P Q i := by
        dsimp only [B]; linear_combination (m (i+s))/2
      refine ⟨m,fun i => by dsimp only [nxt]; rw [ax i,bx i],?_⟩
      dsimp only [second]
      rw [show A s (1/2) p q=A s (1/2) P Q from funext ax,
        show B s (1/2) p q=B s (1/2) P Q from funext bx]

end MathlibExt.Probability
