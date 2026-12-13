/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Calibrating directional passage clocks on a line -/

@[expose] public section
namespace PassClock

/-- **The two first-step passage equations share probabilities but not clock units.**
At site $i$ the walk steps right with probability $p_i$, left with $q_i$, and
otherwise stays. The upward and downward edge crossing means are reported in
separate units. Stepping the wrong way requires recrossing the preceding edge
before trying again. Each family charges its own positive amount per tick.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies randomized
transitions. The paired passage equations are local. Defined here. -/
def fit (n : Nat) (U V : Nat → ℚ) (a b : ℚ) (p q : Nat → ℚ) := 0<a ∧ 0<b ∧ ∀ i<n,
  0<p i ∧ 0<q i ∧ p i+q i≤1 ∧ p i*U (i+1)-q i*U i=a ∧ q i*V i-p i*V (i+1)=b

/-- **Two known nonholding sites identify both passage clocks and all interior step rates.**
The data `U` and `V` stand for upward and downward crossing means in unrelated unknown time
units. For positive data, give the exact region of scales at which the local equations `fit` have
a solution, and the rates on the measured segment. This concerns the local equations only: data
that satisfy them need not be the crossing means of a walk. If two distinct measured sites are
known to move on every tick, two fits agreeing on that fact must coincide in both scales and in
the rates of the measured sites. The two calibration constraints at such sites are
always independent for feasible positive data; no genericity test is needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies random choices. The
two-clock inverse is local. Proved here. -/
theorem calibrate (n : Nat) (U V : Nat → ℚ) (positive : ∀ i, 0 < U i ∧ 0 < V i) :
    let D := fun i => U (i+1)*V i-U i*V (i+1)
    let R := fun a b i => (a*V i+b*U i)/D i
    let L := fun a b i => (a*V (i+1)+b*U (i+1))/D i
    let K := fun i => V i+V (i+1)
    let H := fun i => U i+U (i+1)
    (∀ a b p q,fit n U V a b p q ↔ 0<a ∧ 0<b ∧ ∀ i<n,
      0<D i ∧ a*K i+b*H i≤D i ∧ p i=R a b i ∧ q i=L a b i) ∧
      ∀ a b p q A B P Q,fit n U V a b p q → fit n U V A B P Q →
        ∀ i j,i<j → j<n → p i+q i=1 → p j+q j=1 → P i+Q i=1 → P j+Q j=1 →
          a=A ∧ b=B ∧ ∀ t<n,p t=P t ∧ q t=Q t := by
  intro D R L K H
  have panel a b p q : fit n U V a b p q ↔ 0<a ∧ 0<b ∧ ∀ i<n,
      0<D i ∧ a*K i+b*H i≤D i ∧ p i=R a b i ∧ q i=L a b i := by
    constructor
    · rintro ⟨ap,bp,yes⟩; refine ⟨ap,bp,?_⟩; intro i h
      obtain ⟨pp,qp,sum,up,down⟩:=yes i h
      have er : p i*D i=a*V i+b*U i := by dsimp [D]; linear_combination V i*up+U i*down
      have el : q i*D i=a*V (i+1)+b*U (i+1) := by
        dsimp [D]; linear_combination V (i+1)*up+U (i+1)*down
      have pos : 0<D i := pos_of_mul_pos_right (er ▸ add_pos (mul_pos ap (positive i).2)
        (mul_pos bp (positive i).1)) pp.le
      refine ⟨pos,?_,(eq_div_iff pos.ne').2 er,(eq_div_iff pos.ne').2 el⟩
      dsimp [K,H]; nlinarith [mul_nonneg (sub_nonneg.mpr sum) pos.le]
    · rintro ⟨ap,bp,all⟩; refine ⟨ap,bp,?_⟩; intro i h; obtain ⟨dp,cap,r,l⟩:=all i h
      have er := (eq_div_iff dp.ne').1 r; have el := (eq_div_iff dp.ne').1 l
      dsimp [K,H] at cap; rw [r,l]; dsimp [R,L]
      refine ⟨div_pos (add_pos (mul_pos ap (positive _).2) (mul_pos bp (positive _).1)) dp,
        div_pos (add_pos (mul_pos ap (positive _).2) (mul_pos bp (positive _).1)) dp,?_,?_,?_⟩
      · rw [←add_div,div_le_one dp]; linarith only [cap]
      · field_simp [dp.ne']; dsimp [D]; ring
      · field_simp [dp.ne']; dsimp [D]; ring
  refine ⟨panel,?_⟩; intro a b p q A B P Q fw fv i j ij jn s₁ s₂ t₁ t₂
  have sw := (panel _ _ _ _).1 fw; have sv := (panel _ _ _ _).1 fv
  let ratio := fun k => U k/V k
  have step k (h : k<n) : ratio k<ratio (k+1) := by
    apply (div_lt_div_iff₀ (positive _).2 (positive _).2).2
    have d:=(sw.2.2 k h).1; dsimp [D] at d; linarith
  have inc k l (kl : k≤l) (ln : l≤n) : ratio k≤ratio l := by
    induction l with
    | zero =>
      have e : k=0 := by omega
      rw [e]
    | succ l ih => by_cases eq : k=l+1; · exact eq ▸ le_rfl
                   exact (ih (by omega) (by omega)).trans (step l (by omega)).le
  have between k (h : k<n) : ratio k<H k/K k ∧ H k/K k<ratio (k+1) := by
    have z:=(sw.2.2 k h).1; dsimp [D] at z; have kp : 0<K k := add_pos (positive _).2 (positive _).2
    constructor
    · apply (div_lt_div_iff₀ (positive _).2 kp).2; dsimp [K,H]; linarith only [z]
    · apply (div_lt_div_iff₀ kp (positive _).2).2; dsimp [K,H]; linarith only [z]
  have distinct := (between i (by omega)).2.trans_le (inc (i+1) j ij (by omega))
  have slope := distinct.trans (between j jn).1
  have det : H i*K j≠H j*K i := ((div_lt_div_iff₀ (add_pos (positive _).2 (positive _).2)
    (add_pos (positive _).2 (positive _).2)).1 slope).ne
  have full a b p q (fit : fit n U V a b p q) k (h : k<n) (one : p k+q k=1) : a*K k+b*H k=D k := by
    obtain ⟨dp,_,r,l⟩ := ((panel _ _ _ _).1 fit).2.2 k h
    have er := (eq_div_iff dp.ne').1 r; have el := (eq_div_iff dp.ne').1 l
    dsimp [K,H]; linear_combination -er-el+D k*one
  have ei := (full _ _ _ _ fw i (by omega) s₁).trans (full _ _ _ _ fv i (by omega) t₁).symm
  have ej := (full _ _ _ _ fw j jn s₂).trans (full _ _ _ _ fv j jn t₂).symm
  have z : (b-B)*(H i*K j-H j*K i)=0 := by linear_combination K j*ei-K i*ej
  have eb : b=B := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr det))
  subst B; have ea : a=A := mul_right_cancel₀ (add_pos (positive _).2 (positive _).2).ne'
    (by simpa only [add_left_inj] using ei)
  subst A; exact ⟨rfl,rfl,fun t h => ⟨((sw.2.2 t h).2.2.1.trans (sv.2.2 t h).2.2.1.symm),
    ((sw.2.2 t h).2.2.2.trans (sv.2.2 t h).2.2.2.symm)⟩⟩

end PassClock
