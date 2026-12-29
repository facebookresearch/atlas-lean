/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.PeriodicExpansion
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Polynomial PadicInt
public instance sevenRadicalPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev O := ℤ_[7]
private abbrev red (n : ℕ) := PadicInt.toZModPow (p := 7) n
private lemma small (a : O) : ‖a‖ < 1 ↔ red 1 a = 0 := by
  rw [PadicInt.norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← RingHom.mem_ker,
    PadicInt.ker_toZModPow,pow_one]
private lemma unit (a : O) (h : red 1 a ≠ 0) : IsUnit a := by
  by_contra bad; exact h ((small a).mp (PadicInt.not_isUnit_iff.mp bad))
private lemma root (d a : ℕ) (hd : ((a : ZMod 7) ^ d) = 2) (hn : (d : ZMod 7) * a ^ (d - 1) ≠ 0) :
    ∃ z : O, z ^ d = 2 ∧ red 1 z = a := by
  let F : O[X] := X^d-2
  have ev (x : O) : F.aeval x=x^d-2 := by simp [F,aeval_def]
  have ed : F.derivative.aeval (a:O)=(d:O)*(a:O)^(d-1) := by simp [F,aeval_def,derivative_X_pow]
  have sm : ‖F.aeval (a:O)‖<1 := (small _).mpr (by
    rw [ev,map_sub,map_pow,map_natCast,map_ofNat,hd,sub_self])
  have un : ‖F.derivative.aeval (a:O)‖=1 := PadicInt.isUnit_iff.mp (unit _ (by simpa [ed] using hn))
  obtain ⟨z,h,dist,_,_⟩ := hensels_lemma (F := F) (a := (a:O)) (by rw [un,one_pow]; exact sm)
  rw [un] at dist; have e := (small _).mp dist; rw [map_sub,map_natCast,sub_eq_zero] at e
  exact ⟨z,sub_eq_zero.mp ((ev z).symm.trans h),e⟩

private def sep (d : ℕ) (x y : O) : O := if d=2 then x+y else x^4+x^3*y+x^2*y^2+x*y^3+y^4
private lemma uniq (d : ℕ) (hd : d = 2 ∨ d = 5) (a b : O) (hr : red 1 a = red 1 b)
    (hb : red 1 b ^ d = 2) (n : ℕ) (he : red n a ^ d = red n b ^ d) : red n a = red n b := by
  have id : (a-b)*sep d a b=a^d-b^d := by rcases hd with rfl|rfl <;> simp [sep] <;> ring
  have u : IsUnit (sep d a b) := by
    apply unit; rcases hd with rfl|rfl
    · simp only [sep,ite_true,map_add,hr]; exact (by decide : ∀ x : ZMod 7, x^2=2 → x+x≠0) _ hb
    · simp only [sep,ite_eq_right (by decide : (5:ℕ)≠2),map_add,map_mul,map_pow,hr]
      exact (by decide : ∀ x : ZMod 7, x^5=2 → x^4+x^3*x+x^2*x^2+x*x^3+x^4≠0) _ hb
  have eq := congrArg (red n) id; rw [map_mul,map_sub,map_sub,map_pow,map_pow,he,sub_self] at eq
  exact sub_eq_zero.mp ((u.map (red n)).mul_left_cancel (by rw [mul_zero,mul_comm]; exact eq))

private lemma classify {a b c : O} (ha : a ^ 2 = 2) (hb : b ^ 2 = 2) (hc : c ^ 5 = 2)
    (ra : red 1 a = 3) (rb : red 1 b = 4) (rc : red 1 c = 4) (n : ℕ) (x : ZMod (7 ^ (n + 1))) :
    (x ^ 2 = 2 ↔ x = red (n + 1) a ∨ x = red (n + 1) b) ∧ (x ^ 5 = 2 ↔ x = red (n + 1) c) := by
  obtain ⟨z,rfl⟩ := ZMod.ringHom_surjective (red (n+1)) x
  have descend (d : ℕ) (e : red (n+1) z^d=2) : red 1 z^d=2 := by
    have H := congrArg (ZMod.castHom (pow_dvd_pow 7 (by omega : 1≤n+1)) (ZMod (7^1))) e
    simpa only [map_pow,map_ofNat,ZMod.castHom_apply,
      PadicInt.cast_toZModPow 1 (n+1) (by omega)] using H
  constructor
  · constructor
    · intro h; rcases (by decide : ∀ u : ZMod 7, u^2=2 → u=3 ∨ u=4) _ (descend 2 h) with t|t
      · left; apply uniq 2 (Or.inl rfl) z a (t.trans ra.symm) (by rw [ra]; decide)
        rw [h,← map_pow,ha,map_ofNat]
      · right; apply uniq 2 (Or.inl rfl) z b (t.trans rb.symm) (by rw [rb]; decide)
        rw [h,← map_pow,hb,map_ofNat]
    · rintro (e|e) <;> rw [e,← map_pow] <;> simp only [ha,hb,map_ofNat]
  · constructor
    · intro h; have t := (by decide : ∀ u : ZMod 7, u^5=2 → u=4) _ (descend 5 h)
      apply uniq 5 (Or.inr rfl) z c (t.trans rc.symm) (by rw [rc]; decide)
      rw [h,← map_pow,hc,map_ofNat]
    · intro e; rw [e,← map_pow,hc,map_ofNat]

private lemma digits (a : O) (n : ℕ) (h : red 10 a = n) (i : Fin 10) :
    PadicInt.padicDigit a i = (n % 7 ^ (i.val + 1) - n % 7 ^ i.val) / 7 ^ i.val := by
  have t (j : ℕ) (hj : j ≤ 10) : a.appr j = n % 7^j := by
    have r : red j a = (n:ZMod (7^j)) := by
      rw [← PadicInt.cast_toZModPow j 10 hj,h,ZMod.cast_natCast (pow_dvd_pow _ hj)]
    have e := congrArg ZMod.val r
    change ((a.appr j : ZMod (7^j))).val = _ at e
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (PadicInt.appr_lt a j)] using e
  rw [PadicInt.padicDigit,t _ (by omega),t _ (by omega)]
private lemma irrational {a : O} {d : ℕ} (hd : d = 2 ∨ d = 5) (h : a ^ d = 2) :
    ¬ IsEventuallyPeriodic (PadicInt.padicExpansion a) := by
  rw [PadicInt.isEventuallyPeriodic_padicExpansion_iff]; rintro ⟨r,hr⟩
  have er : r^d=2 := by
    apply (Rat.cast_injective (α := ℚ_[7])); push_cast; rw [← hr]
    exact (congrArg (algebraMap O ℚ_[7]) h : _ )
  have v := congrArg (padicValRat 2) er
  let twoValForRadical : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValRat.pow,show padicValRat 2 2=1 from padicValRat.self (by decide)] at v
  rcases hd with rfl|rfl <;> norm_num1 at v <;> omega

/-- **The square roots and fifth root of two in the seven-adic integers.**
There are two square-root branches and one fifth-root branch, and no other solutions at any
positive finite precision. From the units digit up, their first ten $7$-adic digits are
$3,1,2,6,1,2,1,2,4,6$ and $4,5,4,0,5,4,5,4,2,0$ for the square roots, and $4,6,1,3,6,4,3,5,4,6$ for
the fifth root. None of these expansions is eventually periodic.

Source: A. V. Sutherland, MIT 18.785, Fall 2016, Lecture 8, Example 8.18, p. 8,
<https://math.mit.edu/classes/18.785/2016fa/LectureNotes8.pdf#page=8>, lists the digits.
Completeness at every precision and nonperiodicity are derived here. -/
public theorem seven_adic_square_and_fifth_roots_of_two :
    ∃ a b c : ℤ_[7], a ^ 2 = 2 ∧ b ^ 2 = 2 ∧ c ^ 5 = 2 ∧
      (∀ i : Fin 10, padicDigit a i = ![3,1,2,6,1,2,1,2,4,6] i ∧
        padicDigit b i = ![4,5,4,0,5,4,5,4,2,0] i ∧ padicDigit c i = ![4,6,1,3,6,4,3,5,4,6] i) ∧
      (toZModPow 10 a = 266983762 ∧ toZModPow 10 b = 15491487 ∧ toZModPow 10 c = 269734266) ∧
      (∀ (n : ℕ) (x : ZMod (7 ^ (n + 1))),
        (x ^ 2 = 2 ↔ x = toZModPow (n + 1) a ∨ x = toZModPow (n + 1) b) ∧
        (x ^ 5 = 2 ↔ x = toZModPow (n + 1) c)) ∧
      ¬ IsEventuallyPeriodic (padicExpansion a) ∧ ¬ IsEventuallyPeriodic (padicExpansion b) ∧
        ¬ IsEventuallyPeriodic (padicExpansion c) := by
  obtain ⟨a,ha,ra⟩ := root 2 3 (by decide) (by decide)
  obtain ⟨b,hb,rb⟩ := root 2 4 (by decide) (by decide)
  obtain ⟨c,hc,rc⟩ := root 5 4 (by decide) (by decide)
  have A := uniq 2 (Or.inl rfl) a 266983762 (by rw [ra,map_ofNat]; decide)
    (by rw [map_ofNat]; decide) 10 (by rw [← map_pow,ha,map_ofNat,map_ofNat]; decide)
  have B := uniq 2 (Or.inl rfl) b 15491487 (by rw [rb,map_ofNat]; decide)
    (by rw [map_ofNat]; decide) 10 (by rw [← map_pow,hb,map_ofNat,map_ofNat]; decide)
  have C := uniq 5 (Or.inr rfl) c 269734266 (by rw [rc,map_ofNat]; decide)
    (by rw [map_ofNat]; decide) 10 (by rw [← map_pow,hc,map_ofNat,map_ofNat]; decide)
  simp only [map_ofNat] at A B C
  refine ⟨a,b,c,ha,hb,hc,?_,⟨A,B,C⟩,classify ha hb hc ra rb rc,
    irrational (Or.inl rfl) ha,irrational (Or.inl rfl) hb,irrational (Or.inr rfl) hc⟩
  intro i; rw [digits a 266983762 A,digits b 15491487 B,digits c 269734266 C]; decide +revert

end
end MetaMathlibExt
