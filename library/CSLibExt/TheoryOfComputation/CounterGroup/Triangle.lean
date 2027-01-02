/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Commute.Hom
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-!
# Commuting families of conjugates

Two commuting operators related by the additive triangle identity on each of two elements
propagate commutation from three neighbouring pairs to the full lattice of translates.
-/

@[expose] public section

namespace CounterGroup

open MulAut Subgroup

variable {G : Type} [Group G] {x y t s : G}

/-- Conjugations by commuting elements commute: this is `Commute.map` for the homomorphism
`MulAut.conj`, evaluated at `x`. -/
theorem conj_move (h : Commute s t) (x : G) : conj s (conj t x) = conj t (conj s x) :=
  DFunLike.congr_fun (h.map conj).eq x

/-- Conjugation by an element that commutes with `x` fixes `x`: this is
`Commute.mul_inv_cancel`, stated for `MulAut.conj`. -/
theorem conj_fix (h : Commute s x) : conj s x = x := by
  exact h.mul_inv_cancel

/-- If `x` commutes with the conjugate of `y` by `t`, then `y` commutes with the conjugate of `x`
by `t⁻¹`: this is `Commute.map` for conjugation by `t⁻¹`, applied to the symmetric relation. -/
theorem commute_conj_flip (h : Commute x (conj t y)) : Commute y (conj t⁻¹ x) := by
  simpa only [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    using h.symm.map (conj t⁻¹)

def Triangle (t s x : G) : Prop := conj s x = x * conj t x

theorem Triangle.move (h : Triangle t s x) {g : G} (ht : Commute t g) (hs : Commute s g) :
    Triangle t s (conj g x) := by
  unfold Triangle
  rw [conj_move hs, conj_move ht, h, map_mul]

private theorem rectangle {a b c d : G} (h : Commute (a * b) (c * d)) (hac : Commute a c)
    (hbc : Commute b c) (hbd : Commute b d) : Commute a d := by
  have ha : Commute a (c*d) := by simpa using h.mul_left (hbc.mul_right hbd).inv_left
  simpa using hac.inv_right.mul_right ha

private theorem triangle_pos (ht : Commute s t) (hx : Triangle t s x) (hy : Triangle t s y)
    (h₀ : Commute x y) (h₁ : Commute x (conj t y)) (n : ℕ) :
    Commute x (conj (t ^ n) y) ∧ Commute x (conj (t ^ (n+1)) y) := by
  induction n with
  | zero => simpa using And.intro h₀ h₁
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have H := ih.2.map (conj s)
    rw [hx, (hy.move (Commute.refl t |>.pow_right _) (ht.pow_right _)), ← MulAut.mul_apply,
      ← map_mul, ← pow_succ'] at H
    apply rectangle H ih.2
    · simpa only [← MulAut.mul_apply, ← map_mul, ← pow_succ'] using ih.1.map (conj t)
    · simpa only [← MulAut.mul_apply, ← map_mul, ← pow_succ'] using ih.2.map (conj t)

private theorem triangle_line (ht : Commute s t) (hx : Triangle t s x) (hy : Triangle t s y)
    (h₀ : Commute x y) (h₁ : Commute x (conj t y)) (h₂ : Commute y (conj t x)) (n : ℤ) :
    Commute x (conj (t ^ n) y) := by
  cases n with
  | ofNat n => simpa using (triangle_pos ht hx hy h₀ h₁ n).1
  | negSucc n => simpa [zpow_negSucc] using commute_conj_flip (triangle_pos ht hy hx h₀.symm h₂ n).2

private theorem triangle_half (ht : Commute s t) (hy : Triangle t s y)
    (h : ∀ n : ℤ, Commute x (conj (t ^ n) y)) (m : ℕ) (n : ℤ) :
    Commute x (conj (s ^ m * t ^ n) y) := by
  induction m generalizing n with
  | zero => simpa using h n
  | succ m ih =>
    have hst := ht.pow_left m
    rw [pow_succ', mul_assoc, map_mul, MulAut.mul_apply,
      hy.move (hst.symm.mul_right ((Commute.refl t).zpow_right _))
        (((Commute.refl s).pow_right _).mul_right (ht.zpow_right _))]
    refine (ih n).mul_right ?_
    rw [← MulAut.mul_apply, ← map_mul, ← mul_assoc, hst.symm.eq, mul_assoc, ← zpow_one_add]
    exact ih _

theorem triangle_lattice (ht : Commute s t) (hx : Triangle t s x) (hy : Triangle t s y)
    (h₀ : Commute x y) (h₁ : Commute x (conj t y)) (h₂ : Commute y (conj t x)) (m n : ℤ) :
    Commute x (conj (s ^ m * t ^ n) y) := by
  cases m with
  | ofNat m => simpa using triangle_half ht hy (triangle_line ht hx hy h₀ h₁ h₂) m n
  | negSucc m =>
    have h := commute_conj_flip
      (triangle_half ht hx (triangle_line ht hy hx h₀.symm h₂ h₁) (m+1) (-n))
    rw [mul_inv_rev, zpow_neg, inv_inv, ((ht.pow_left _).zpow_right n).inv_left.symm.eq] at h
    simpa [zpow_negSucc] using h

def Abelian (U : Subgroup G) : Prop := ∀ a ∈ U, ∀ b ∈ U, Commute a b

def lines : List (G × G) → Set G
  | [] => ∅
  | (a,b) :: l => insert a (insert b (lines l))

def Compatible (t s x y : G) : Prop :=
  (Commute t x ∧ Commute s x) ∨ (Commute t y ∧ Commute s y) ∨
    (Triangle t s x ∧ Triangle t s y)

theorem Compatible.comm (h : Compatible t s x y) (ht : Commute s t)
    (h₀ : Commute x y) (h₁ : Commute x (conj t y)) (h₂ : Commute y (conj t x)) (m n : ℤ) :
    Commute x (conj (s^m * t^n) y) := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · have e := (b.zpow_left m).mul_left (a.zpow_left n)
    simpa only [conj_fix e] using h₀.map (conj (s^m*t^n))
  · rw [conj_fix ((b.zpow_left m).mul_left (a.zpow_left n))]; exact h₀
  · exact triangle_lattice ht a b h₀ h₁ h₂ m n

theorem Compatible.move {g : G} (h : Compatible t s x y) (ht : Commute t g) (hs : Commute s g) :
    Compatible t s x (conj g y) := by
  rcases h with a | ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl ⟨by simpa only [conj_fix ht.symm] using a.map (conj g),
      by simpa only [conj_fix hs.symm] using b.map (conj g)⟩)
  · exact Or.inr (Or.inr ⟨a,b.move ht hs⟩)

theorem split_line {l : List (G × G)} (hab : Abelian (closure (lines ((t,s)::l))))
    {g : G} (hg : g ∈ closure (lines ((t,s)::l))) :
    ∃ (m n : ℤ) (w : G), w ∈ closure (lines l) ∧ g = s^m * t^n * w := by
  have ht : t ∈ closure (lines ((t,s)::l)) := subset_closure (by simp [lines])
  have hs : s ∈ closure (lines ((t,s)::l)) := subset_closure (by simp [lines])
  have sub : closure (lines l) ≤ closure (lines ((t,s)::l)) :=
    closure_mono fun a ha => by simp [lines, ha]
  induction hg using closure_induction with
  | one => exact ⟨0,0,1,one_mem _,by simp⟩
  | mem a ha =>
    simp only [lines, Set.mem_insert_iff] at ha
    rcases ha with rfl | rfl | ha
    · exact ⟨0,1,1,one_mem _,by simp⟩
    · exact ⟨1,0,1,one_mem _,by simp⟩
    · exact ⟨0,0,a,subset_closure ha,by simp⟩
  | mul a b ha hb ih jh =>
    obtain ⟨m,n,v,hv,rfl⟩ := ih
    obtain ⟨i,j,w,hw,rfl⟩ := jh
    refine ⟨m+i,n+j,v*w,mul_mem hv hw,?_⟩
    have e := hab _ (sub hv) _ (mul_mem (zpow_mem hs i) (zpow_mem ht j))
    rw [mul_assoc _ v, ← mul_assoc v, e.eq, zpow_add, zpow_add]
    simp only [mul_assoc]
    rw [(hab _ (zpow_mem ht n) _ (zpow_mem hs i)).left_comm]
  | inv a ha ih =>
    obtain ⟨m,n,v,hv,rfl⟩ := ih
    refine ⟨-m,-n,v⁻¹,inv_mem hv,?_⟩
    rw [(hab _ (mul_mem (zpow_mem hs m) (zpow_mem ht n)) _ (sub hv)).eq, mul_inv_rev,
      (hab _ (zpow_mem hs m) _ (zpow_mem ht n)).eq, mul_inv_rev, zpow_neg, zpow_neg]

def Grid (l : List (G × G)) (x y : G) :=
  ∀ g ∈ closure (lines l), Commute x (conj g y)

theorem grid_cons {l : List (G × G)} (hab : Abelian (closure (lines ((t,s)::l))))
    (h : Compatible t s x y) (a : Grid l x y) (b : Grid l x (conj t y))
    (c : Grid l y (conj t x)) : Grid ((t,s)::l) x y := by
  intro g hg
  obtain ⟨m,n,w,hw,rfl⟩ := split_line hab hg
  have ht : t ∈ closure (lines ((t,s)::l)) := subset_closure (by simp [lines])
  have hs : s ∈ closure (lines ((t,s)::l)) := subset_closure (by simp [lines])
  have hw' : w ∈ closure (lines ((t,s)::l)) := closure_mono (by intro u hu; simp [lines, hu]) hw
  rw [map_mul, MulAut.mul_apply]
  apply (h.move (hab _ ht _ hw') (hab _ hs _ hw')).comm (hab _ hs _ ht) (a w hw)
  · rw [conj_move (hab _ ht _ hw')]; exact b w hw
  · have e := (c _ (inv_mem hw)).map (conj w)
    simpa only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, one_mul,
      mul_inv_cancel_left] using e

end CounterGroup
