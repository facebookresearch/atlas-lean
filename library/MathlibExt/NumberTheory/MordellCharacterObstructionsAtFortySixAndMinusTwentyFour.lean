/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Prime-divisor witnesses for two Mordell obstructions -/

namespace MetaMathlibExt
private lemma badFactor (C : ℕ → Prop) (one : C 1) (mul : ∀ a b, C a → C b → C (a * b))
    {n : ℕ} (N : n ≠ 0) (bad : ¬C n) : ∃ p, p.Prime ∧ p∣n ∧ ¬C p := by
  by_contra! h; apply bad; clear bad; revert N h
  induction n using Nat.recOnMul with
  | zero => simp
  | one => exact fun _ _ ↦ one
  | prime p P => exact fun _ H ↦ H p P dvd_rfl
  | mul a b A B =>
    intro h H; exact mul a b
      (A (left_ne_zero_of_mul h) (fun p P D ↦ H p P (dvd_mul_of_dvd_left D _)))
      (B (right_ne_zero_of_mul h) (fun p P D ↦ H p P (dvd_mul_of_dvd_right D _)))
private lemma factor8 (n : ℤ) (N : 0 < n) (H : (n : ZMod 8) = 5 ∨ (n : ZMod 8) = 7) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣n ∧ (p%8=5 ∨ p%8=7) ∧ ¬IsSquare (-2:ZMod p) := by
  let C (k : ℕ) := k%8=1 ∨ k%8=3
  have cs : n.natAbs%8=5 ∨ n.natAbs%8=7 := by
    rw [← Int.natAbs_of_nonneg N.le] at H; simp only [Int.cast_natCast] at H
    rcases H with h|h <;> have V := congrArg ZMod.val h <;> rw [ZMod.val_natCast] at V
    · exact Or.inl V
    · exact Or.inr V
  have B : ¬C n.natAbs := by dsimp [C]; omega
  obtain ⟨p,P,D,M⟩ := badFactor C (by decide) (by
    rintro a b (a1|a3) (b1|b3) <;> dsimp only [C] at * <;> rw [Nat.mul_mod] <;> simp_all)
    (by omega : n.natAbs≠0) B
  have odd : p≠2 := by rintro rfl; obtain ⟨k,E⟩ := D; omega
  let _ : Fact p.Prime := ⟨P⟩
  have op := P.eq_two_or_odd.resolve_left odd
  refine ⟨p,P,Int.natCast_dvd.mpr D,by dsimp [C] at M; omega,?_⟩
  have h : legendreSym p (-2) = -1 := by
    rw [legendreSym.at_neg_two odd,ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [op,show ¬(p%8=1 ∨ p%8=3) from M]
  simpa only [Int.cast_neg,Int.cast_ofNat] using (legendreSym.eq_neg_one_iff p).mp h
private lemma factor4 (n : ℤ) (N : 0 < n) (H : (n : ZMod 4) = 3) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣n ∧ p%4=3 ∧ ¬IsSquare (-1:ZMod p) := by
  rw [← Int.natAbs_of_nonneg N.le] at H; simp only [Int.cast_natCast] at H
  have V := congrArg ZMod.val H; rw [ZMod.val_natCast] at V; change _=3 at V
  obtain ⟨p,P,D,M⟩ := badFactor (fun a ↦ a%4=1) (by decide) (fun a b A B ↦ by
    rw [Nat.mul_mod,A,B]) (by omega : n.natAbs≠0) (by omega : n.natAbs%4≠1)
  have op := P.eq_two_or_odd.resolve_left (by rintro rfl; obtain ⟨k,E⟩ := D; omega)
  have m4 : p%4=3 := by omega
  let _ : Fact p.Prime := ⟨P⟩
  refine ⟨p,P,Int.natCast_dvd.mpr D,m4,?_⟩; rintro ⟨z,Z⟩
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (by simpa [pow_two] using Z.symm) m4
private lemma c46 (x : ℤ) (N : -4 < x) (H : (x : ZMod 8) = 3) :
    ∀ f∈({x+4,x^2-4*x+16}:Set ℤ), ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣f ∧
      (p%8=5 ∨ p%8=7) ∧ ¬IsSquare (-18:ZMod p) ∧
      ¬IsSquare ((x^3+46:ℤ):ZMod p) := by
  intro f mem
  have pos : 0<f := by
    rcases mem with rfl|mem
    · omega
    · obtain rfl := Set.mem_singleton_iff.mp mem; nlinarith [sq_nonneg (x-2)]
  have M : (f:ZMod 8)=5 ∨ (f:ZMod 8)=7 := by
    rcases mem with m|m
    · subst f; push_cast; rw [H]; decide
    · obtain rfl := Set.mem_singleton_iff.mp m; push_cast; rw [H]; decide
  obtain ⟨p,P,D,B,NS⟩ := factor8 f pos M; let _ : Fact p.Prime := ⟨P⟩
  have N3 : (3:ZMod p)≠0 := by
    change ((3:ℕ):ZMod p)≠0; rw [ne_eq,ZMod.natCast_eq_zero_iff]; intro d
    have := Nat.le_of_dvd (by decide : 0<3) d; omega
  have N18 : ¬IsSquare (-18:ZMod p) := by
    rintro ⟨a,A⟩; apply NS; use a/3; field_simp; linear_combination A
  have z : (f:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D
  have prod : ((x:ZMod p)+4)*((x:ZMod p)^2-4*x+16)=0 := by
    rcases mem with m|m
    · subst f; push_cast at z; rw [z,zero_mul]
    · obtain rfl := Set.mem_singleton_iff.mp m; push_cast at z; rw [z,mul_zero]
  have eq : ((x^3+46:ℤ):ZMod p)= -18 := by push_cast; linear_combination prod
  exact ⟨p,P,D,B,N18,eq ▸ N18⟩
private lemma odd24 (x : ℤ) (H : Odd x) : ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣x^2+2*x+4 ∧ p%4=3 ∧
    ¬IsSquare ((x^3-24:ℤ):ZMod p) := by
  have odd : (x:ZMod 4)=1 ∨ (x:ZMod 4)=3 := by
    obtain ⟨k,rfl⟩ := H; push_cast; exact (by decide : ∀ z : ZMod 4, 2*z+1=1 ∨ 2*z+1=3) _
  have C : ((x^2+2*x+4:ℤ):ZMod 4)=3 := by push_cast; rcases odd with h|h <;> rw [h] <;> decide
  obtain ⟨p,P,D,R,Z⟩ := factor4 _ (by nlinarith [sq_nonneg (x+1)]) C
  let _ : Fact p.Prime := ⟨P⟩; have ne : (4:ZMod p)≠0 := by
    change ((4:ℕ):ZMod p)≠0; rw [ne_eq,ZMod.natCast_eq_zero_iff]; intro d
    exact (show ∀ q : Fin 5, q.val%4=3 → ¬q.val∣4 by decide)
      ⟨p,by have := Nat.le_of_dvd (by decide : 0<4) d; omega⟩ R d
  have t := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D; push_cast at t
  refine ⟨p,P,D,R,?_⟩; rintro ⟨v,h⟩; apply Z; use v/4
  push_cast at h; field_simp; linear_combination h-(x-2:ZMod p)*t
private lemma even24 (z : ℤ) (H : (z : ZMod 8) = 3 ∨ (z : ZMod 8) = 5) : ∃ p : ℕ, p.Prime ∧
    (p:ℤ)∣z^2-z+1 ∧ (p%8=5 ∨ p%8=7) ∧ ¬∃ y : ZMod p, 2*y^2=(z:ZMod p)^3-3 := by
  have C : ((z^2-z+1:ℤ):ZMod 8)=5 ∨ ((z^2-z+1:ℤ):ZMod 8)=7 := by
    push_cast; rcases H with h|h <;> rw [h] <;> decide
  obtain ⟨p,P,D,R,N⟩ := factor8 _ (by nlinarith [sq_nonneg (2*z-1)]) C
  let _ : Fact p.Prime := ⟨P⟩
  have t := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D; push_cast at t
  have ne : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0; rw [ne_eq,ZMod.natCast_eq_zero_iff]; intro d
    have := Nat.le_of_dvd (by decide : 0<2) d; omega
  refine ⟨p,P,D,R,?_⟩; rintro ⟨v,V⟩; apply N; use v
  apply mul_left_cancel₀ ne; linear_combination -V-(z+1:ZMod p)*t

/-- **Two different quadratic characters obstruct the Mordell equations at 46 and minus 24.**
The equations $y^2=x^3+46$ and $y^2=x^3-24$ have no integer solutions. For $x>-4$ with
$x\equiv 3\pmod 8$, each of $x+4$ and $x^2-4x+16$ has an obstructing prime. At minus 24 an odd
abscissa encounters the character of $-1$, and the rescaled equation $2v^2=z^3-3$ for
$z\equiv 3$ or $5\pmod 8$ encounters that of $-2$.

Source: K. Conrad, [*Examples of Mordell’s equation*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf),
Theorems 2.7–2.8, pp. 4–5. The uniform prime witnesses for candidate abscissas are derived here. -/
public theorem
  the_two_quadratic_character_obstructions_at_mordell_constants_forty_six_and_minus_twenty_four :
    (∀ x : ℤ, -4<x → (x:ZMod 8)=3 → ∀ f∈({x+4,x^2-4*x+16}:Set ℤ), ∃ p : ℕ,
      p.Prime ∧ (p:ℤ)∣f ∧ (p%8=5 ∨ p%8=7) ∧ ¬IsSquare (-18:ZMod p) ∧
      ¬IsSquare ((x^3+46:ℤ):ZMod p)) ∧
    (∀ x : ℤ, Odd x → ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣x^2+2*x+4 ∧ p%4=3 ∧ ¬IsSquare ((x^3-24:ℤ):ZMod p)) ∧
    (∀ z : ℤ, ((z:ZMod 8)=3 ∨ (z:ZMod 8)=5) → ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣z^2-z+1 ∧
      (p%8=5 ∨ p%8=7) ∧ ¬∃ y : ZMod p, 2*y^2=(z:ZMod p)^3-3) ∧
    (∀ x y : ℤ, y^2≠x^3+46 ∧ y^2≠x^3-24) := by
  refine ⟨c46,odd24,even24,fun x y ↦ ⟨?_,?_⟩⟩
  · intro eq
    have pos : -4<x := by
      by_contra! H; have := pow_le_pow_left₀ (by norm_num : 0≤(4:ℤ)) (by omega : 4≤ -x) 3
      nlinarith [sq_nonneg y]
    have h := congrArg (Int.cast : ℤ → ZMod 8) eq; push_cast at h
    have M := (show ∀ x y : ZMod 8, y^2=x^3+46 → x=3 by decide) _ _ h
    obtain ⟨p,_,_,_,_,C⟩ := c46 x pos M (x+4) (by simp); apply C
    exact ⟨y,by rw [← eq,Int.cast_pow,pow_two]⟩
  · intro eq; rcases Int.even_or_odd x with h|h
    · obtain ⟨z,rfl⟩ := h
      have t := congrArg (Int.cast : ℤ → ZMod 16) eq; push_cast at t
      have D : (y:ZMod 16)=0 ∨ (y:ZMod 16)=4 ∨ (y:ZMod 16)=8 ∨ (y:ZMod 16)=12 :=
        (show ∀ z y : ZMod 16, y^2=(z+z)^3-24 → y=0 ∨ y=4 ∨ y=8 ∨ y=12 by decide) _ _ t
      have Y : (4:ℤ)∣y := by
        have V : (y:ZMod 4)=0 := by
          let f := ZMod.castHom (by decide : 4∣16) (ZMod 4)
          have h (a : ℤ) : f (a:ZMod 16)=(a:ZMod 4) := map_intCast ..
          rw [← h y]; rcases D with H|H|H|H <;> rw [H] <;> decide
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp V
      obtain ⟨v,rfl⟩ := Y; have reduced : 2*v^2=z^3-3 := by nlinarith only [eq]
      have q := congrArg (Int.cast : ℤ → ZMod 8) reduced; push_cast at q
      have Z := (show ∀ z v : ZMod 8, 2*v^2=z^3-3 → z=3 ∨ z=5 by decide) _ _ q
      obtain ⟨p,_,_,_,H⟩ := even24 z Z; apply H; refine ⟨v,?_⟩
      simpa only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat] using
        congrArg (Int.cast : ℤ → ZMod p) reduced
    · obtain ⟨p,_,_,_,C⟩ := odd24 x h; apply C; exact ⟨y,by rw [← eq,Int.cast_pow,pow_two]⟩

end MetaMathlibExt
