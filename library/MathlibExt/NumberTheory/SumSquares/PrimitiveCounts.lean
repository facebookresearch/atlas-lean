/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.PrimeFin
import MathlibExt.NumberTheory.QuadraticForms.SquareRootsOfDiscriminantCount
import MathlibExt.NumberTheory.ThueLemma
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Units

/-!
# Primitive two-square representation numbers

## References

* [OEIS A193138](https://oeis.org/A193138), Comments and Formula, W. Lang, 18 April 2013.
* F. Morain and J.-L. Nicolas, [*On Cornacchia’s algorithm for solving the Diophantine equation $u^2+dv^2=m$*](https://www.lix.polytechnique.fr/Labo/Francois.Morain/Articles/cornac.pdf), September 1990, §5, Lemma 5.1 and Theorem 5.2, pp. 7–8.
-/

namespace SumSquares

open Finset MetaMathlibExt AbsMoebiusKronecker

private abbrev Roots (n : ℕ) := {t : ZMod n // t ^ 2 = -1}
private abbrev Pos (n : ℕ) := {z : ℤ × ℤ // 0 < z.1 ∧ 0 < z.2 ∧
  z.1 ^ 2 + z.2 ^ 2 = n ∧ z.1.gcd z.2 = 1}
private abbrev Signed (n : ℕ) := {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = n ∧ z.1.gcd z.2 = 1}
private abbrev Sorted (n : ℕ) := {z : ℤ × ℤ // 0 < z.1 ∧ z.1 < z.2 ∧
  z.1 ^ 2 + z.2 ^ 2 = n ∧ z.1.gcd z.2 = 1}

private lemma roots_eq_nu (n : ℕ) [NeZero n] : (Nat.card (Roots n) : ℤ) = nu (-4) n := by
  have hfund : IsFundamentalDiscriminant (-4) := Or.inr ⟨-1, by decide, by simp, by decide⟩
  rw [← card_filter_sq_sub_dvd_eq_nu hfund (NeZero.ne n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]; congr 1
  refine Finset.card_nbij' (fun t : ZMod n ↦ 2 * t.val) (fun b : ℕ ↦ ((b / 2 : ℕ) : ZMod n))
    ?_ ?_ ?_ ?_
  · intro t ht; simp only [mem_coe, mem_filter, mem_univ, true_and, mem_range] at ht ⊢
    have hd : (n : ℤ) ∣ (t.val : ℤ) ^ 2 + 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      push_cast; rw [ZMod.natCast_zmod_val, ht]; ring)
    refine ⟨by have := t.val_lt; omega, ?_⟩
    obtain ⟨k,hk⟩ := hd; refine ⟨k, ?_⟩; push_cast; linear_combination 4 * hk
  · intro b hb; simp only [mem_coe, mem_filter, mem_range, mem_univ, true_and] at hb ⊢
    obtain ⟨k,hk⟩ := hb.2
    have hs : Even ((b : ℤ) ^ 2) := ⟨2 * n * k - 2, by linear_combination hk⟩
    have hpar := Int.even_iff.mp ((Int.even_pow' (by decide : 2 ≠ 0)).mp hs)
    have he : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) := by omega
    have hd : (n : ℤ) ∣ ((b / 2 : ℕ) : ℤ)^2 + 1 := by
      use k; rw [he] at hk; nlinarith
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
    simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one] at hh
    exact eq_neg_of_add_eq_zero_left hh
  · intro t _; simp
  · intro b hb; simp only [mem_coe, mem_filter, mem_range] at hb
    change 2 * ((b / 2 : ℕ) : ZMod n).val = b
    rw [ZMod.val_natCast_of_lt (by omega : b / 2 < n)]
    obtain ⟨k,hk⟩ := hb.2
    have H : Even ((b : ℤ) ^ 2) := ⟨2 * n * k - 2, by linear_combination hk⟩
    have := Int.even_iff.mp ((Int.even_pow' (by decide : 2 ≠ 0)).mp H)
    omega

private lemma kr_neg_four {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : kroneckerSym (-4) p =
    if p % 4 = 1 then 1 else -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  rw [kroneckerSym_prime _ _ hp, kroneckerAtPrime, ite_eq_right h2, dite_eq_left hp,
    show (-4 : ℤ) = -1 * 2^2 by decide, legendreSym.mul,
    legendreSym.sq_one' _ (by exact_mod_cast hn),
    mul_one, legendreSym.at_neg_one h2, ZMod.χ₄_nat_eq_if_mod_four,
    ite_eq_right (by have := Nat.odd_iff.mp (hp.odd_of_ne_two h2); omega)]

private lemma roots_formula (n : ℕ) [NeZero n] : Nat.card (Roots n) =
    if (∀ p ∈ n.primeFactors, p % 4 = 1 ∨ (p = 2 ∧ ¬4 ∣ n)) then
      2 ^ (n.primeFactors.filter (fun p ↦ p % 4 = 1)).card else 0 := by
  classical
  have H := (isMultiplicative_nu (D := -4) (by decide)).multiplicative_factorization _ (NeZero.ne n)
  rw [Nat.prod_factorization_eq_prod_primeFactors] at H
  have loc (p : ℕ) (hp : p ∈ n.primeFactors) : nu (-4) (p ^ n.factorization p) =
      if p % 4 = 1 ∨ (p = 2 ∧ ¬4 ∣ n) then (if p % 4 = 1 then 2 else 1) else 0 := by
    have hP := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    rw [nu_prime_pow (by decide) hP hk]
    by_cases h2 : p = 2
    · subst p
      have hz : kroneckerSym (-4) 2 = 0 := by rw [kroneckerSym_two]; decide
      have hh : 4 ∣ n ↔ 2 ≤ n.factorization 2 :=
        Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) (NeZero.ne n)
      by_cases h : 4 ∣ n
      · have hpos : 0 < n.factorization 2 - 1 := by omega
        simp [hz, h, hpos.ne']
      · simp [hz, h, show n.factorization 2 - 1 = 0 by omega]
    · rw [kr_neg_four hP h2]; by_cases h : p % 4 = 1 <;> simp [h,h2]
  rw [Finset.prod_congr rfl loc, Finset.prod_ite_zero, ← Finset.prod_filter, Finset.prod_const] at H
  have HH := (roots_eq_nu n).trans H
  split_ifs at HH ⊢ <;> exact_mod_cast HH


private lemma primitive_on_line {n t x y : ℤ} (hn : 0 < n) (h : x ^ 2 + y ^ 2 = n)
    (ht : n ∣ t ^ 2 + 1) (hc : x ≡ t * y [ZMOD n]) : x.gcd y = 1 := by
  obtain ⟨w,hw⟩ := ht
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hc
  have hx : x = t*y - n*k := by linarith
  have cert : w*y^2 - 2*t*y*k + n*k^2 = 1 := by
    apply mul_left_cancel₀ hn.ne'
    rw [hx] at h
    linear_combination h - y^2*hw
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ⟨k^2*x, w*y - 2*t*k + k^2*y, by linear_combination cert + k^2*h⟩

private lemma positive_at_root {n : ℕ} (hn : 1 < n) [NeZero n] (t : Roots n) :
    ∃ z : Pos n, (z.val.1 : ZMod n) = t.val * z.val.2 := by
  let T : ℤ := t.val.val
  have hT : (T : ZMod n) = t.val := by simp [T]
  have ht : (n : ℤ) ∣ T^2+1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
    push_cast; rw [hT,t.prop]; ring)
  have hunit : IsUnit (T : ZMod n) := isUnit_iff_exists_inv.mpr
    ⟨-t.val, by rw [hT]; linear_combination -t.prop⟩
  have hc := Int.isCoprime_iff_gcd_eq_one.mp ((ZMod.isUnit_intCast_iff_isCoprime ..).mp hunit).symm
  obtain ⟨x,y,hx,hx',hy,hy',hxy⟩ := thue_lemma_general T n (by exact_mod_cast hn) hc
  have bound (a : ℤ) (ha : (|a| : ℝ) < Real.sqrt n) : a^2 < (n : ℤ) := by
    have HH := mul_self_lt_mul_self (by positivity : 0 ≤ (|a| : ℝ)) ha
    have hR : (a : ℝ)^2 < n := by
      simpa only [← sq, Int.cast_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)] using HH
    exact_mod_cast hR
  have he : (x : ZMod n) = t.val * y := by
    have HH := (ZMod.intCast_eq_intCast_iff ..).mpr hxy
    simpa only [Int.cast_mul,hT] using HH
  have hd : (n : ℤ) ∣ x^2+y^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
    push_cast; rw [he,mul_pow,t.prop]; ring)
  have hn' : (0 : ℤ) < n := by omega
  have hnorm : x^2+y^2 = n := by
    obtain ⟨k,hk⟩ := hd
    have H₁ := bound x hx'; have H₂ := bound y hy'
    have H₃ : 0 < x^2+y^2 := by nlinarith [sq_abs x, sq_pos_of_pos hx, sq_nonneg y]
    have hpos : 0 < k := pos_of_mul_pos_right (hk ▸ H₃) hn'.le
    have hlt : k < 2 := by by_contra! H; nlinarith [mul_le_mul_of_nonneg_left H hn'.le]
    simpa [show k = 1 by omega] using hk
  have hg := primitive_on_line hn' hnorm ht hxy
  have hswap : -(y : ZMod n) = t.val*x := by rw [he, ← mul_assoc, ← sq, t.prop]; ring
  have hx₀ := abs_pos.mp hx
  have hy₀ := abs_pos.mp hy
  by_cases X : 0 < x <;> by_cases Y : 0 < y
  · exact ⟨⟨(x,y),X,Y,hnorm,hg⟩,he⟩
  · refine ⟨⟨(-y,x), by dsimp; omega, X, by dsimp; nlinarith, ?_⟩, by simpa using hswap⟩
    simpa [Int.gcd_def, Nat.gcd_comm] using hg
  · refine ⟨⟨(y,-x), Y, by dsimp; omega, by dsimp; nlinarith, ?_⟩, ?_⟩
    · simpa [Int.gcd_def, Nat.gcd_comm] using hg
    · push_cast; linear_combination -hswap
  · refine ⟨⟨(-x,-y), by dsimp; omega, by dsimp; omega, by dsimp; nlinarith, ?_⟩, ?_⟩
    · simpa [Int.gcd_def] using hg
    · push_cast; linear_combination -he

private lemma positive_card {n : ℕ} (hn : 1 < n) [NeZero n] :
    Nat.card (Pos n) = Nat.card (Roots n) := by
  classical
  have cop (z : Pos n) : IsCoprime z.val.2 (n : ℤ) := by
    obtain ⟨⟨x,y⟩,hx,hy,he,hg⟩ := z
    change IsCoprime y (n : ℤ)
    change x^2+y^2 = (n : ℤ) at he
    rw [← he, pow_two y]; apply IsCoprime.add_mul_right_right_iff.mpr
    exact ((Int.isCoprime_iff_gcd_eq_one.mpr hg).symm).pow_right
  let den (z : Pos n) := ZMod.unitOfIsCoprime z.val.2 (cop z)
  let ratio (z : Pos n) := (z.val.1 : ZMod n) * (↑(den z)⁻¹ : ZMod n)
  have spec (z : Pos n) : ratio z * z.val.2 = (z.val.1 : ZMod n) := by
    change (_ * ↑(den z)⁻¹) * (↑(den z) : ZMod n) = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hr (z : Pos n) : ratio z ^ 2 = -1 := by
    have H := congrArg (fun u : ℤ ↦ (u : ZMod n)) z.prop.2.2.1
    have he : (z.val.1 : ZMod n)^2 + (z.val.2 : ZMod n)^2 = 0 := by simpa using H
    apply ((den z)^2).isUnit.mul_right_cancel
    change (ratio z)^2 * (z.val.2 : ZMod n)^2 = -1 * (z.val.2 : ZMod n)^2
    rw [← mul_pow, spec]; linear_combination he
  let f (z : Pos n) : Roots n := ⟨ratio z, hr z⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨⟨a,b⟩,ha,hb,hab,hg⟩ ⟨⟨u,v⟩,hu,hv,huv,hg'⟩ h
    let z : Pos n := ⟨(a,b),ha,hb,hab,hg⟩
    let w : Pos n := ⟨(u,v),hu,hv,huv,hg'⟩
    have hrat : ratio z = ratio w := congrArg Subtype.val h
    have h₁ : ratio z*b = (a : ZMod n) := spec z
    have h₂ : ratio z*v = (u : ZMod n) := hrat ▸ spec w
    have hdet : (n : ℤ) ∣ a*v-b*u := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      push_cast; rw [← h₁, ← h₂]; ring)
    have hvv : |a*v-b*u| < (n : ℤ) := by
      apply abs_lt.mpr
      constructor <;> nlinarith [sq_nonneg (a-v), sq_nonneg (b-u), mul_pos ha hv, mul_pos hb hu,
        sq_pos_of_pos ha, sq_pos_of_pos hb, sq_pos_of_pos hu, sq_pos_of_pos hv]
    have det := Int.eq_zero_of_abs_lt_dvd hdet hvv
    change a^2+b^2 = (n : ℤ) at hab; change u^2+v^2 = (n : ℤ) at huv
    have H : a^2 = u^2 := by
      apply mul_right_cancel₀ (show (n : ℤ) ≠ 0 by omega)
      linear_combination u^2*hab - a^2*huv + (a*v+b*u)*det
    have ha' : a = u := (sq_eq_sq_iff_eq_or_eq_neg.mp H).resolve_right (by omega)
    subst u; have H' : b^2 = v^2 := by linarith
    exact Subtype.ext (Prod.ext rfl ((sq_eq_sq_iff_eq_or_eq_neg.mp H').resolve_right (by omega)))
  · intro t; obtain ⟨z,h⟩ := positive_at_root hn t
    refine ⟨z, Subtype.ext ?_⟩
    apply (den z).isUnit.mul_right_cancel
    exact (spec z).trans h


private def signedCoord (e : Bool) (x : ℤ) : ℤ := if e then x else -x

private lemma coord_abs (e : Bool) {x : ℤ} (hx : 0 < x) : |signedCoord e x| = x := by
  cases e <;> simp [signedCoord, abs_of_pos hx]

private lemma coord_sign (e : Bool) {x : ℤ} (hx : 0 < x) : decide (0 < signedCoord e x) = e := by
  cases e <;> simp [signedCoord,hx,hx.le]

private lemma signed_card {n : ℕ} (hn : 2 < n) : Nat.card (Signed n) = 4 * Nat.card (Pos n) := by
  classical
  let f : Bool × Bool × Pos n → Signed n := fun ⟨s,t,z⟩ ↦
    ⟨(signedCoord s z.val.1, signedCoord t z.val.2), by
      cases s <;> cases t <;> simpa [signedCoord, Int.gcd_def] using z.prop.2.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨s,t,z⟩ ⟨s',t',z'⟩ H
      have hx : signedCoord s z.val.1 = signedCoord s' z'.val.1 := congrArg (fun v ↦ v.val.1) H
      have hy : signedCoord t z.val.2 = signedCoord t' z'.val.2 := congrArg (fun v ↦ v.val.2) H
      have hs : s = s' := by
        simpa only [coord_sign _ z.prop.1, coord_sign _ z'.prop.1] using
          (congrArg (fun x : ℤ ↦ decide (0 < x)) hx)
      have ht : t = t' := by
        simpa only [coord_sign _ z.prop.2.1, coord_sign _ z'.prop.2.1] using
          (congrArg (fun x : ℤ ↦ decide (0 < x)) hy)
      have h₁ : z.val.1 = z'.val.1 := by
        simpa only [coord_abs _ z.prop.1, coord_abs _ z'.prop.1]
          using congrArg (fun x : ℤ ↦ |x|) hx
      have h₂ : z.val.2 = z'.val.2 := by
        simpa only [coord_abs _ z.prop.2.1,
          coord_abs _ z'.prop.2.1] using congrArg (fun x : ℤ ↦ |x|) hy
      exact Prod.ext hs (Prod.ext ht (Subtype.ext (Prod.ext h₁ h₂)))
    · rintro ⟨⟨x,y⟩,he,hg⟩
      change x^2+y^2 = (n : ℤ) at he; change x.gcd y = 1 at hg
      have nonzero (a b : ℤ) (he' : a^2+b^2 = n) (hg' : a.gcd b = 1) : a ≠ 0 := by
        rintro rfl; simp only [Int.gcd_zero_left] at hg'
        have hb : b = 1 ∨ b = -1 := by omega
        rcases hb with rfl | rfl <;> norm_num at he' <;> omega
      have hx := nonzero x y he hg
      have hy := nonzero y x (by rwa [add_comm]) (by rwa [Int.gcd_comm])
      let z : Pos n := ⟨(|x|,|y|), abs_pos.mpr hx, abs_pos.mpr hy,
        by simpa only [sq_abs] using he,
        by simpa only [← Int.natCast_natAbs, Int.gcd_def, Int.natAbs_natCast] using hg⟩
      refine ⟨(decide (0 < x), decide (0 < y), z), Subtype.ext (Prod.ext ?_ ?_)⟩
      · change signedCoord _ |x| = x
        by_cases h : 0 < x
        · simp [signedCoord, h, abs_of_pos h]
        · simp [signedCoord, h, abs_of_nonpos (le_of_not_gt h)]
      · change signedCoord _ |y| = y
        by_cases h : 0 < y
        · simp [signedCoord, h, abs_of_pos h]
        · simp [signedCoord, h, abs_of_nonpos (le_of_not_gt h)]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_prod]
  simp; omega

private lemma sorted_card {n : ℕ} (hn : 2 < n) : Nat.card (Pos n) = 2 * Nat.card (Sorted n) := by
  classical
  let f : Bool × Sorted n → Pos n := fun ⟨s,z⟩ ↦
    if s then ⟨z.val, z.prop.1, z.prop.1.trans z.prop.2.1, z.prop.2.2⟩
    else ⟨(z.val.2,z.val.1), z.prop.1.trans z.prop.2.1, z.prop.1,
      by rw [add_comm]; exact z.prop.2.2.1, by rw [Int.gcd_comm]; exact z.prop.2.2.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨s,z⟩ ⟨t,w⟩ H
      have hx := congrArg (fun z : Pos n ↦ z.val.1) H
      have hy := congrArg (fun z : Pos n ↦ z.val.2) H
      have hz := z.prop.2.1; have hw := w.prop.2.1
      cases s <;> cases t <;> simp only [f, Bool.false_eq_true, ite_false, ite_true] at hx hy ⊢
      all_goals first | exact Prod.ext rfl (Subtype.ext (Prod.ext hx hy))
                      | exact Prod.ext rfl (Subtype.ext (Prod.ext hy hx)) | omega
    · rintro ⟨⟨x,y⟩,hx,hy,he,hg⟩
      change x^2+y^2 = (n : ℤ) at he; change x.gcd y = 1 at hg
      have hnxy : x ≠ y := by
        rintro rfl; simp at hg
        have : x = 1 ∨ x = -1 := by omega
        rcases this with rfl | rfl <;> norm_num at he <;> omega
      rcases lt_or_gt_of_ne hnxy with hl | hl
      · exact ⟨(true, ⟨(x,y),hx,hl,he,hg⟩), rfl⟩
      · exact ⟨(false, ⟨(y,x),hy,hl,by rwa [add_comm],by rwa [Int.gcd_comm]⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- **Primitive representations as two squares.** For $n>2$ let $t$ be the number of distinct
prime divisors congruent to $1$ modulo $4$. If $4\nmid n$ and no prime congruent to $3$ modulo
$4$ divides $n$, there are $4\cdot2^t$ signed ordered, $2^t$ positive ordered, and $2^{t-1}$
positive unordered coprime representations. Otherwise all three counts vanish.

Source: [OEIS A193138](https://oeis.org/A193138), Comments and Formula, W. Lang, 18 April 2013,
for the counting conventions and prime-factor formula. -/
public theorem primitive_two_square_counts {n : ℕ} (hn : 2 < n) :
    let t := (n.primeFactors.filter (fun p ↦ p % 4 = 1)).card
    let good := ∀ p ∈ n.primeFactors, p % 4 = 1 ∨ (p = 2 ∧ ¬4 ∣ n)
    Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = n ∧ z.1.gcd z.2 = 1} =
        (if good then 4 * 2 ^ t else 0) ∧
      Nat.card {z : ℤ × ℤ // 0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = n ∧ z.1.gcd z.2 = 1} =
        (if good then 2 ^ t else 0) ∧
      Nat.card {z : ℤ × ℤ // 0 < z.1 ∧ z.1 < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = n ∧ z.1.gcd z.2 = 1} =
        if good then 2 ^ (t-1) else 0 := by
  have : NeZero n := ⟨by omega⟩
  have hp := (positive_card (n := n) (by omega)).trans (roots_formula n)
  have hs := signed_card hn; have hu := sorted_card hn
  dsimp only
  by_cases h : ∀ p ∈ n.primeFactors, p % 4 = 1 ∨ (p = 2 ∧ ¬4 ∣ n)
  · simp only [ite_eq_left h] at hp ⊢; refine ⟨hs.trans (congrArg (4 * ·) hp), hp, ?_⟩
    let t := (n.primeFactors.filter (fun p ↦ p % 4 = 1)).card
    change Nat.card (Pos n) = 2^t at hp
    change Nat.card (Sorted n) = 2^(t-1)
    cases ht : t with
    | zero => rw [ht, pow_zero] at hp; omega
    | succ k => rw [ht, pow_succ] at hp; simp; omega
  · simp only [ite_eq_right h] at hp ⊢; refine ⟨by simpa [hp] using hs, hp, ?_⟩
    change Nat.card (Sorted n) = 0
    omega

end SumSquares
