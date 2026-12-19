/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Ratios of positive triangular numbers to positive squares

## References

* P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
  September 2026, §1, Exercise 30, pp. 12–13.
-/

namespace MetaMathlibExt

/-- **Triangular-over-square representations.**
For $q\in\mathbb Q$ this set consists of pairs $(T,S)$ of positive natural numbers with
$T=m(m+1)/2$ for some positive integer $m$, $S$ an integer square, and $T/S=q$.

Source: posed as an exercise in P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
§1, Exercise 30, pp. 12–13. -/
@[expose] public def triangularSquarePairs (q : ℚ) : Set (ℕ × ℕ) :=
  {v | ∃ m s : ℕ, 0 < m ∧ 0 < s ∧ 2*v.1=m*(m+1) ∧ v.2=s^2 ∧ (v.1:ℚ)/v.2=q}

private lemma necessary {q : ℚ} (h : (triangularSquarePairs q).Nonempty) :
    0 < q ∧ ¬IsSquare (2*q) := by
  obtain ⟨⟨T,S⟩,m,s,hm,hs,ht,rfl,he⟩ := h
  change 2*T=m*(m+1) at ht
  have hp : 0 < 2*T := ht ▸ Nat.mul_pos hm (Nat.succ_pos m)
  have hT := Nat.pos_of_mul_pos_left hp
  have heq : (T:ℚ) = q*(s:ℚ)^2 := by rw [← he]; push_cast; field_simp
  refine ⟨he ▸ div_pos (by positivity) (by positivity),?_⟩
  rintro ⟨r,hr⟩
  have hsq : IsSquare ((m*(m+1):ℕ):ℚ) := by
    refine ⟨r*s,?_⟩; have hh : 2*(T:ℚ)=(m:ℚ)*(m+1) := by exact_mod_cast ht
    push_cast; linear_combination -hh + 2*heq + (s:ℚ)^2*hr
  obtain ⟨v,hv⟩ := Rat.isSquare_natCast_iff.mp hsq
  by_cases hl : v ≤ m
  · nlinarith [Nat.mul_self_le_mul_self hl]
  · have hh : m+1 ≤ v := by omega
    nlinarith [Nat.mul_self_le_mul_self hh]

private lemma prescribed {q : ℚ} (hq : 0 < q) (hns : ¬IsSquare (2*q)) (k : ℕ) (hk : 0 < k) :
    ∃ v ∈ triangularSquarePairs q, k ∣ v.2 := by
  let a := q.num; let b := (q.den:ℤ); let D : ℤ := 8*a*b*k^2
  have ha : 0<a := Rat.num_pos.mpr hq
  have hb : 0<b := by dsimp [b]; exact_mod_cast q.den_pos
  have hD : 0 < D := by dsimp only [D]; positivity
  have hq' : q = (a:ℚ)/(b:ℚ) := q.num_div_den.symm
  have hb₀ : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hk₀ : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hnD : ¬IsSquare D := by
    rintro ⟨t,ht⟩; apply hns; refine ⟨(t:ℚ)/(2*b*k),?_⟩
    have ht' : 8*(a:ℚ)*b*(k:ℚ)^2=(t:ℚ)*t := by exact_mod_cast ht
    rw [hq']; field_simp; nlinarith
  obtain ⟨u,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hD hnD
  have he := u.prop; change u.x^2-(8*a*b*(k:ℤ)^2)*u.y^2=1 at he
  have hxodd : u.x % 2 = 1 := by
    have hh := congrArg (fun z : ℤ ↦ (z:ZMod 2)) he
    push_cast at hh; have hzero : (8:ZMod 2)=0 := by decide
    rw [hzero] at hh; simp only [zero_mul,sub_zero] at hh
    by_contra! H; have hx0 : (2:ℤ) ∣ u.x := by omega
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx0] at hh; norm_num at hh
  let m := u.x.toNat/2; let s := q.den*k*u.y.toNat
  have hm : 2*(m:ℤ)+1=u.x := by dsimp [m]; omega
  have hm0 : 0<m := by omega
  have hs0 : 0<s := Nat.mul_pos (Nat.mul_pos q.den_pos hk) (by omega)
  let T := m*(m+1)/2
  have hT : 2*T=m*(m+1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  refine ⟨(T,s^2),⟨m,s,hm0,hs0,hT,rfl,?_⟩,
    dvd_pow (dvd_mul_of_dvd_left (dvd_mul_left k q.den) _) (by decide : 2 ≠ 0)⟩
  change (T:ℚ)/((s^2:ℕ):ℚ)=q; rw [hq']; push_cast
  apply (div_eq_div_iff (by positivity) hb₀).mpr
  have hp : (T:ℤ)*b=a*s^2 := by
    dsimp only [s]; push_cast; rw [Int.toNat_of_nonneg (by omega : 0 ≤ u.y)]
    change (T:ℤ)*b=a*(b*k*u.y)^2
    have hm' : 2*(T:ℤ)=(m:ℤ)*(m+1) := by exact_mod_cast hT
    rw [← hm] at he
    have hA : 8*((T:ℤ)-a*b*k^2*u.y^2)=0 := by linear_combination he + 4*hm'
    have hB : (T:ℤ)=a*b*k^2*u.y^2 := by linarith
    rw [hB]; ring
  exact_mod_cast hp

/-- **Criterion for a rational triangular-over-square ratio.**
For a rational number $q$, a representation $q=T/S$ by a positive triangular number $T$
and a nonzero integer square $S$ exists exactly when $q>0$ and $2q$ is not a rational square.
This is also equivalent to the infinitude of the pairs $(T,S)$, and to the existence of such
a pair with $k\mid S$ for every positive integer $k$.

Source: posed as an exercise in P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf), §1,
Exercise 30, pp. 12–13. Triangular numbers are $m(m+1)/2$ with $m\ge1$, as in the source. The
printed condition (iv), that $2q$ is not a rational square, omits $q>0$, without which the
equivalence fails (e.g. at $q=-1$); the condition $q>0$ is derived here. -/
public theorem triangular_over_square_iff (q : ℚ) :
    let V := triangularSquarePairs q
    (V.Nonempty ↔ 0 < q ∧ ¬IsSquare (2*q)) ∧ (V.Infinite ↔ V.Nonempty) ∧
      ((∀ k : ℕ, 0 < k → ∃ v ∈ V, k ∣ v.2) ↔ V.Nonempty) := by
  dsimp only
  have H (h : (triangularSquarePairs q).Nonempty) := prescribed (necessary h).1 (necessary h).2
  refine ⟨⟨necessary,fun h ↦ ?_⟩,⟨Set.Infinite.nonempty,fun h ↦ ?_⟩,⟨fun h ↦ ?_,H⟩⟩
  · obtain ⟨v,hv,_⟩ := prescribed h.1 h.2 1 (by decide); exact ⟨v,hv⟩
  · intro hf; obtain ⟨B,hB⟩ := (hf.image Prod.snd).bddAbove
    obtain ⟨v,hv,hd⟩ := H h (B+1) (by omega)
    have h₁ := hB (Set.mem_image_of_mem Prod.snd hv)
    obtain ⟨m,s,_,hs,_,he,_⟩ := hv
    have h₂ := Nat.le_of_dvd (by rw [he]; positivity : 0 < v.2) hd; omega
  · obtain ⟨v,hv,_⟩ := h 1 (by decide); exact ⟨v,hv⟩

end MetaMathlibExt
