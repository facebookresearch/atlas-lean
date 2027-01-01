/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.NumberTheory.ArithmeticBilliardsRotatedRectangle
public import MathlibExt.NumberTheory.GobelBSequence
public import MathlibExt.NumberTheory.GobelHalfPrimeResidueWalk
public import MathlibExt.NumberTheory.OddMultiplePrimeHalfSets
public import MathlibExt.NumberTheory.GobelSequenceComplete
public import MathlibExt.NumberTheory.GobelNonIntegralityDiagonalIsZigzagBelowGobelResidueWalkOfOdd
public import MathlibExt.NumberTheory.GobelNonIntegralityExistsUniqueGobelASequence
public import MathlibExt.NumberTheory.GobelThreeModFourLocalization
public import MathlibExt.NumberTheory.GobelNonIntegralityGobelResidueWalkEvenChainOfOneModFour

/-!
# A non-integral congruence class of Göbel sequences

`MetaMathlibExt.gobelSequence_nonintegral_congruence_class_of_odd_multiple` finds an even
representative between `2` and `p - 3` for a seed class modulo a prime `p ≥ 13` with
`p % 4 = 1`. For positive seeds in the class and exponents that are positive odd multiples of
`(p - 1) / 2`, the term at index `p` has negative `p`-adic valuation and is thus non-integral.
The proof reflects a residue walk and uses the multiplicativity of the Jacobi symbol.
-/

namespace MetaMathlibExt

@[expose] public section

private abbrev symbol (p a : ℕ) : ℤ := jacobiSym (a : ℤ) p

private theorem symbol_sign {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p) :
    symbol p a = 1 ∨ symbol p a = -1 :=
  jacobiSym.eq_one_or_neg_one (Nat.coprime_of_lt_prime ha.ne' hap hp).symm

private theorem symbol_reflect {p a : ℕ} (hp4 : p % 4 = 1) (ha : a ≤ p) :
    symbol p (p - a) = symbol p a := by
  have hs : jacobiSym ((p - a : ℕ) : ℤ) p = jacobiSym (-(a : ℤ)) p := by
    apply jacobiSym.mod_left'
    rw [Nat.cast_sub ha, Int.sub_emod_left]
  have hpOdd : Odd p := ⟨p / 2, by omega⟩
  exact hs.trans (by rw [jacobiSym.neg _ hpOdd,
    ZMod.χ₄_nat_one_mod_four hp4, one_mul])

private theorem symbol_mul (p a b : ℕ) : symbol p (a * b) = symbol p a * symbol p b := by
  simp only [symbol, Nat.cast_mul, jacobiSym.mul_left]

private theorem incompatible_symbol_reflections {p m : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hp4 : p % 4 = 1) (hmOdd : Odd m) (hmp : m + 2 ≤ p)
    (hanti : ∀ n, 0 < n → n < m → symbol p n = -symbol p (m - n))
    (hperiod : ∀ n, 0 < n → n + m < p → symbol p (n + m) = symbol p n) : False := by
  have hm : 0 < m := hmOdd.pos
  have hone : symbol p 1 = 1 := jacobiSym.one_left p
  have hsq (a : ℕ) (ha : 0 < a) (hap : a < p) : symbol p (a * a) = 1 := by
    rw [symbol_mul]
    rcases symbol_sign hp ha hap with h | h <;> rw [h] <;> decide
  have hrepeat (j k : ℕ) (hj : 0 < j) (hk : j + k * m < p) :
      symbol p (j + k * m) = symbol p j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc] at hk ⊢
      exact (hperiod (j + k * m) (by omega) hk).trans (ih (by omega))
  -- When two periods fit, doubling preserves the symbol at the period itself.
  by_cases hsmall : 2 * m < p
  · by_cases hm1 : m = 1
    · subst m
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
        rw [ZMod.ringChar_zmod_n]; omega)
      have hval : a.val < p := a.val_lt
      have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
      have hval0 : 0 < a.val := Nat.pos_of_ne_zero (by
        intro hz
        apply ha0
        rw [← ZMod.natCast_zmod_val a, hz, Nat.cast_zero])
      have hneg : symbol p a.val = -1 := by
        apply (ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := (a.val : ℤ))).mpr
        simpa using ha
      have heq := hrepeat 1 (a.val - 1) (by decide) (by omega)
      have hindex : 1 + (a.val - 1) * 1 = a.val := by omega
      rw [hindex, hone] at heq
      omega
    · have htwo : symbol p 2 = 1 := by
        have hs := hperiod m hm (by omega)
        rw [← two_mul, symbol_mul] at hs
        rcases symbol_sign hp hm (by omega) with h | h <;> rw [h] at hs <;> nlinarith
      let d := p % m
      have hdlt : d < m := Nat.mod_lt p hm
      have hd0 : 0 < d := by
        by_contra! hz
        have hdvd : m ∣ p := Nat.dvd_of_mod_eq_zero (by omega : p % m = 0)
        rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
      have hdecomp : p = m * (p / m) + d := (Nat.div_add_mod p m).symm
      have hdiv : 1 ≤ p / m := Nat.div_pos (by omega) hm
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p / m ≠ 0)
      have hi : p - 2 * d = (m - d) + q * m := by
        rw [hq, Nat.mul_succ, Nat.mul_comm m q] at hdecomp
        omega
      have hs := hrepeat (m - d) q (by omega) (by omega)
      rw [← hi, symbol_reflect hp4 (a := 2 * d) (by omega), symbol_mul, htwo, one_mul] at hs
      have hc := hanti d hd0 hdlt
      rcases symbol_sign hp hd0 (by omega) with h | h <;> omega
  · -- Reflecting about the prime turns the shorter shift into a sign change.
    let d := p - m
    have hshift (n : ℕ) (hn : 0 < n) (hnm : n < m) :
        symbol p (n + d) = -symbol p n := by
      have hi : p - (n + d) = m - n := by omega
      rw [← symbol_reflect hp4 (a := n + d) (by omega), hi]
      linarith [hanti n hn hnm]
    by_cases hd : 2 * d + 2 < p
    · have h1 := hshift 1 (by decide) (by omega)
      have h2 := hshift 2 (by decide) (by omega)
      have h3 := hshift (2 + d) (by omega) (by omega)
      have hi : 2 + d + d = 2 * (1 + d) := by omega
      rw [hi, symbol_mul, h1, hone] at h3
      rw [h2] at h3
      rcases symbol_sign hp (a := 2) (by decide) (by omega) with h | h <;>
        rw [h] at h3 <;> norm_num at h3
    · -- At the midpoint, doubling a reflected argument gives the value at 9.
      have hpEq : p = 2 * d + 1 := by omega
      have hmEq : m = 1 + d := by omega
      have hdm : symbol p d = symbol p m := by
        exact symbol_reflect hp4 (by omega : m ≤ p)
      have hdneg : symbol p d = -1 := by rw [hdm, hmEq, hshift 1 (by decide) (by omega), hone]
      have h2 : symbol p 2 = -1 := by
        have hs : symbol p (2 * d) = 1 := by
          rw [show 2 * d = p - 1 by omega, symbol_reflect hp4 (a := 1) (by omega), hone]
        rw [symbol_mul, hdneg] at hs
        nlinarith
      have href := hperiod 4 (by decide) (by omega)
      have hi : p - (4 + m) = d - 4 := by omega
      rw [← symbol_reflect hp4 (a := 4 + m) (by omega), hi] at href
      have h4 := hsq 2 (by decide) (by omega)
      have h9 := hsq 3 (by decide) (by omega)
      change symbol p 4 = 1 at h4
      change symbol p 9 = 1 at h9
      have heq : p - 9 = 2 * (d - 4) := by omega
      have hz := symbol_reflect hp4 (a := 9) (by omega)
      rw [heq, symbol_mul, h2, href, h4, h9] at hz
      norm_num at hz

local notation "walk" => gobelResidueWalk

private theorem walk_signed_step {p l n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hnp : n < p)
    (hx : 0 < walk p l n ∧ walk p l n < p) :
    (walk p l (n + 1) = walk p l n + 1 ∧ symbol p n * symbol p (walk p l n) = 1) ∨
    (walk p l (n + 1) + 1 = walk p l n ∧ symbol p n * symbol p (walk p l n) = -1) := by
  have hprod : symbol p n * symbol p (walk p l n) = 1 ∨
      symbol p n * symbol p (walk p l n) = -1 := by
    rcases symbol_sign hp hn hnp with h | h <;>
      rcases symbol_sign hp hx.1 hx.2 with h' | h' <;> simp [h, h']
  have hs := gobelResidueWalk_succ_of_between p l n hn hx
  change walk p l (n + 1) =
    Int.toNat ((walk p l n : ℤ) + symbol p n * symbol p (walk p l n)) at hs
  rcases hprod with h | h
  · rw [h] at hs
    exact Or.inl ⟨by omega, h⟩
  · rw [h] at hs
    exact Or.inr ⟨by omega, h⟩

private theorem walk_boundary {p l i j b : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hb : b = 0 ∨ b = p) (h : walk p l i = b) : walk p l j = b := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ n hin ih =>
    rcases hb with hb | hb
    · exact (gobelResidueWalk_succ_of_eq_zero p l n (hi.trans hin) (ih.trans hb)).trans hb.symm
    · exact (gobelResidueWalk_succ_of_eq_prime p l n (hi.trans hin) (ih.trans hb)).trans hb.symm

private theorem walk_distance {p l i j : ℕ} (hp : p.Prime) (hl : l < p)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ p) :
    walk p l i ≤ walk p l j + (j - i) ∧ walk p l j ≤ walk p l i + (j - i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n hin ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    have hbound := gobelResidueWalk_le p l hl n
    by_cases hx : 0 < walk p l n ∧ walk p l n < p
    · rcases walk_signed_step hp (hi.trans hin) (by omega) hx with h | h <;> omega
    · have hb : walk p l n = 0 ∨ walk p l n = p := by omega
      have heq := walk_boundary (hi.trans hin) (Nat.le_succ n) hb rfl
      change walk p l (n + 1) = walk p l n at heq
      omega

private theorem walk_even_seed_parity {p l n : ℕ} (hp : p.Prime) (hl : l < p)
    (hle : Even l) (hn : 1 ≤ n) (hnp : n ≤ p) (hx : 0 < walk p l n ∧ walk p l n < p) :
    (walk p l n + n) % 2 = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [gobelResidueWalk_one]
    have hlmod := Nat.even_iff.mp hle
    omega
  | succ n hn ih =>
    have hbound := gobelResidueWalk_le p l hl n
    have hxPrev : 0 < walk p l n ∧ walk p l n < p := by
      by_contra! h
      have hb : walk p l n = 0 ∨ walk p l n = p := by omega
      have heq := walk_boundary hn (Nat.le_succ n) hb rfl
      change walk p l (n + 1) = walk p l n at heq
      omega
    have hpar := ih (by omega) hxPrev
    rcases walk_signed_step hp hn (by omega) hxPrev with h | h <;> omega

-- Opposite endpoints for consecutive even seeds force both walks to reach their endpoints as
-- quickly as unit steps allow. Reflect the lower walk through the center of the square.
private theorem opposite_endpoints_force_straight_walks {p l : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hle : Even l) (hl : l + 2 < p)
    (hzero : walk p l p = 0) (hprime : walk p (l + 2) p = p) :
    walk p l (l + 1) = 0 ∧ walk p (l + 2) (p - (l + 1)) = p := by
  have hpOdd : p % 2 = 1 := by omega
  have hupperEven : Even (l + 2) := hle.add (by decide)
  have hneP (n : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p) : walk p l n < p := by
    have hbound := gobelResidueWalk_le p l (by omega) n
    by_contra! h
    have heq : walk p l n = p := by omega
    have := walk_boundary hn hnp (Or.inr rfl) heq
    omega
  have hne0 (n : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p) : 0 < walk p (l + 2) n := by
    by_contra! h
    have heq : walk p (l + 2) n = 0 := by omega
    have := walk_boundary hn hnp (Or.inl rfl) heq
    omega
  let P (n : ℕ) := 1 ≤ n ∧ walk p l n = 0
  have hex : ∃ n, P n := ⟨p, hp.pos, hzero⟩
  let t := Nat.find hex
  have ht1 : 1 ≤ t := (Nat.find_spec hex).1
  have ht0 : walk p l t = 0 := (Nat.find_spec hex).2
  have htp : t ≤ p := Nat.find_min' hex ⟨hp.pos, hzero⟩
  have hbefore (n : ℕ) (hn : 1 ≤ n) (hnt : n < t) :
      0 < walk p l n ∧ walk p l n < p := by
    refine ⟨?_, hneP n hn (by omega)⟩
    by_contra! h
    have hmin := Nat.find_min' hex (m := n) ⟨hn, by omega⟩
    omega
  have htOdd : t % 2 = 1 := by
    rcases eq_or_lt_of_le ht1 with h | h
    · omega
    · have hx := hbefore (t - 1) (by omega) (by omega)
      have hpar := walk_even_seed_parity hp (by omega) hle (by omega) (by omega) hx
      have hs := walk_signed_step hp (n := t - 1) (by omega) (by omega) hx
      have hi : t - 1 + 1 = t := by omega
      rw [hi, ht0] at hs
      rcases hs with h | h <;> omega
  have htlt : t < p := by
    by_contra! htp'
    have htEq : t = p := by omega
    have hx := hbefore (p - 1) (by have := hp.two_le; omega) (by omega)
    have hs := walk_signed_step hp (n := p - 1) (by have := hp.two_le; omega) (by omega) hx
    rw [Nat.sub_add_cancel hp.pos, hzero] at hs
    rcases hs with h | ⟨hvalue, hsign⟩
    · omega
    · have hone : symbol p 1 = 1 := jacobiSym.one_left p
      have hlast := symbol_reflect hp4 (a := 1) hp.pos
      have hval : walk p l (p - 1) = 1 := by omega
      rw [hval, hlast, hone] at hsign
      norm_num at hsign
  have hminTime : l + 1 ≤ t := by
    have h := (walk_distance (l := l) hp (by omega) (i := 1) (by decide) ht1 htp).1
    rw [ht0, gobelResidueWalk_one] at h
    omega
  let s := p - t
  have hs1 : 1 ≤ s := by omega
  have hsp : s ≤ p - 1 := by omega
  suffices hhit : walk p (l + 2) s = p by
    have h := (walk_distance (l := l + 2) hp hl (i := 1) (by decide) hs1 (by omega)).2
    rw [hhit, gobelResidueWalk_one] at h
    have htEq : t = l + 1 := by omega
    exact ⟨htEq ▸ ht0, (by simpa only [s, htEq] using hhit)⟩
  by_contra hmiss
  have hys : walk p (l + 2) s < p :=
    lt_of_le_of_ne (gobelResidueWalk_le p (l + 2) hl s) hmiss
  let z (n : ℕ) := p - walk p l (p - n)
  -- A contact from below occurs on a downward reflected step, so the next upper step
  -- also goes down and cannot cross the reflection.
  have hbarrier (n : ℕ) (hsn : s ≤ n) (hnp : n ≤ p - 1) :
      walk p (l + 2) n < p ∧ walk p (l + 2) n ≤ z n ∧
      (walk p (l + 2) n = z n → walk p l (p - n + 1) + 1 = walk p l (p - n)) := by
    induction n, hsn using Nat.le_induction with
    | base =>
      have hz : z s = p := by
        have hi : p - s = t := by omega
        simp [z, hi, ht0]
      exact ⟨hys, by omega, by omega⟩
    | succ n hsn ih =>
      obtain ⟨hy, hbelow, hequal⟩ := ih (by omega)
      have hn1 := hs1.trans hsn
      have hyn : 0 < walk p (l + 2) n ∧ walk p (l + 2) n < p := ⟨hne0 n hn1 (by omega), hy⟩
      have hxNext := hbefore (p - (n + 1)) (by omega) (by omega)
      have hxBound := hneP (p - n) (by omega) (by omega)
      have hz : z n = p - walk p l (p - n) := rfl
      have hzNext : z (n + 1) = p - walk p l (p - (n + 1)) := rfl
      have hi : p - (n + 1) + 1 = p - n := by omega
      have hsx := walk_signed_step hp (n := p - (n + 1)) (by omega) (by omega) hxNext
      rw [hi] at hsx ⊢
      have hsy := walk_signed_step hp hn1 (by omega) hyn
      have hyBound : walk p (l + 2) (n + 1) ≤ walk p (l + 2) n + 1 := by
        rcases hsy with h | h <;> omega
      rcases hbelow.eq_or_lt with heq | hlt
      · have hxPos : 0 < walk p l (p - n) := by omega
        have hprod : symbol p (p - n) * symbol p (walk p l (p - n)) = -1 := by
          rcases walk_signed_step hp (n := p - n) (by omega) (by omega) ⟨hxPos, hxBound⟩ with
            h | h
          · have := hequal heq
            omega
          · exact h.2
        have hsign : symbol p (walk p (l + 2) n) = symbol p (walk p l (p - n)) := by
          rw [heq, hz]
          exact symbol_reflect hp4 hxBound.le
        have hdown : walk p (l + 2) (n + 1) + 1 = walk p (l + 2) n := by
          rcases hsy with ⟨_, hUp⟩ | h
          · rw [← symbol_reflect hp4 (a := n) (by omega), hsign, hprod] at hUp
            contradiction
          · exact h.1
        rcases hsx with h | h <;> omega
      · have hparY := walk_even_seed_parity hp hl hupperEven hn1 (by omega) hyn
        have hparX : (walk p l (p - n) + (p - n)) % 2 = 1 := by
          by_cases he : n = s
          · have hi' : p - n = t := by omega
            rw [hi', ht0, zero_add, htOdd]
          · have hx := hbefore (p - n) (by omega) (by omega)
            exact walk_even_seed_parity hp (by omega) hle (by omega) (by omega) hx
        have hgap : walk p (l + 2) n + 2 ≤ z n := by omega
        rcases hsx with h | h <;> omega
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hyn : 0 < walk p (l + 2) (p - 1) ∧ walk p (l + 2) (p - 1) < p :=
    ⟨hne0 _ hp1 (by omega), (hbarrier (p - 1) hsp le_rfl).1⟩
  have hpar := walk_even_seed_parity hp hl hupperEven hp1 (by omega) hyn
  have hlast := walk_signed_step hp hp1 (by omega) hyn
  rw [Nat.sub_add_cancel hp.pos, hprime] at hlast
  rcases hlast with h | h <;> omega

private theorem exists_even_interior_walk {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hp4 : p % 4 = 1) :
    ∃ l, Even l ∧ 2 ≤ l ∧ l ≤ p - 3 ∧ 0 < walk p l p ∧ walk p l p < p := by
  by_contra h
  have hpOdd : p % 2 = 1 := by omega
  have hone : symbol p 1 = 1 := jacobiSym.one_left p
  have hlast : walk p (p - 1) p = p := by
    have hx : 0 < walk p (p - 1) 1 ∧ walk p (p - 1) 1 < p := by
      rw [gobelResidueWalk_one]
      omega
    have hs := walk_signed_step hp (n := 1) (by decide) (by omega) hx
    rw [gobelResidueWalk_one, symbol_reflect hp4 (a := 1) (by omega), hone] at hs
    have htwo : walk p (p - 1) 2 = p := by
      rcases hs with h | h
      · norm_num at h
        omega
      · norm_num at h
    exact walk_boundary (by decide) (by omega) (Or.inr rfl) htwo
  have hex : ∃ r, walk p (2 * r) p = p := ⟨(p - 1) / 2, by
    rwa [show 2 * ((p - 1) / 2) = p - 1 by omega]⟩
  let r := Nat.find hex
  have hr := Nat.find_spec hex
  change walk p (2 * r) p = p at hr
  have hrBound : r ≤ (p - 1) / 2 := Nat.find_min' hex (by
    rwa [show 2 * ((p - 1) / 2) = p - 1 by omega])
  have h0 : walk p 0 p = 0 :=
    walk_boundary (i := 1) (by decide) hp.pos (Or.inl rfl) (gobelResidueWalk_one p 0)
  have hrPos : 0 < r := by
    by_contra! hz
    have hr0 : r = 0 := by omega
    simp only [hr0, mul_zero, h0] at hr
    omega
  let l := 2 * (r - 1)
  have hEven : Even l := ⟨r - 1, by omega⟩
  have hUpper : walk p (l + 2) p = p := by
    rwa [show l + 2 = 2 * r by omega]
  have hLower : walk p l p = 0 := by
    by_cases hl0 : l = 0
    · simpa only [hl0] using h0
    have hlt : walk p l p < p := by
      refine lt_of_le_of_ne (gobelResidueWalk_le p l (by omega) p) ?_
      intro he
      have hmin : r ≤ r - 1 := Nat.find_min' hex he
      omega
    exact Nat.eq_zero_of_not_pos fun hpos =>
      h ⟨l, hEven, by omega, by omega, hpos, hlt⟩
  have hl : l + 2 < p := by omega
  let m := l + 1
  let s := p - m
  obtain ⟨hm0, hsp⟩ := opposite_endpoints_force_straight_walks hp hp4 hEven hl hLower hUpper
  change walk p l m = 0 at hm0
  change walk p (l + 2) s = p at hsp
  have hlo (n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) : walk p l n = m - n := by
    have h1 := (walk_distance (l := l) hp (by omega) (i := 1) (by decide) hn (by omega)).1
    have h2 := (walk_distance (l := l) hp (by omega) hn hnm (by omega)).1
    rw [gobelResidueWalk_one] at h1
    rw [hm0] at h2
    omega
  have hhi (n : ℕ) (hn : 1 ≤ n) (hns : n ≤ s) : walk p (l + 2) n = n + m := by
    have h1 := (walk_distance (l := l + 2) hp hl (i := 1) (by decide) hn (by omega)).2
    have h2 := (walk_distance (l := l + 2) hp hl hn hns (by omega)).2
    rw [gobelResidueWalk_one] at h1
    rw [hsp] at h2
    omega
  apply incompatible_symbol_reflections hp hp13 hp4 (m := m) (by
    exact ⟨r - 1, by omega⟩) (by omega)
  · intro n hn hnm
    have hx : 0 < walk p l n ∧ walk p l n < p := by rw [hlo n hn hnm.le]; omega
    have hs := walk_signed_step hp hn (by omega) hx
    rw [hlo n hn hnm.le, hlo (n + 1) (by omega) (by omega)] at hs
    rcases hs with h | ⟨_, hprod⟩
    · omega
    · rcases symbol_sign hp hn (by omega) with hsign | hsign <;>
        rw [hsign] at hprod ⊢ <;> linarith only [hprod]
  · intro n hn hnm
    have hx : 0 < walk p (l + 2) n ∧ walk p (l + 2) n < p := by
      rw [hhi n hn (by omega)]
      omega
    have hs := walk_signed_step hp hn (by omega) hx
    rw [hhi n hn (by omega), hhi (n + 1) (by omega) (by omega)] at hs
    rcases hs with ⟨_, hprod⟩ | h
    · rcases symbol_sign hp hn (by omega) with hsign | hsign <;>
        rw [hsign] at hprod ⊢ <;> linarith only [hprod]
    · omega

/-- **A congruence class of non-integral Göbel sequences.** Let $g_{k,l}$ denote the
$(k, l)$-Göbel sequence, let $p \ge 13$ be a prime with $p \equiv 1 \pmod 4$, and let
$k = \frac{p-1}{2} q$ for a positive odd natural number $q$. Then there is an even natural number
$l$ with $2 \le l \le p-3$ such that for every positive natural number $l'$ with
$l' \equiv l \pmod p$, the $p$-adic valuation of $g_{k,l'}(p)$ is negative, and some
$g_{k,l'}(n)$ with $1 \le n \le p$ is not an integer.

Every such $k$ is positive and even, as the paper requires.

Source: Yuh Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel
Sequences*, Journal of Integer Sequences 29 (2026), Article 26.3.8, Corollary 2. -/
public theorem gobelSequence_nonintegral_congruence_class_of_odd_multiple
    (k p : ℕ) (hp : p.Prime) (hp13 : 13 ≤ p)
    (hmod : p % 4 = 1)
    (hmultiple : ∃ q, 0 < q ∧ Odd q ∧ k = ((p - 1) / 2) * q) :
    ∃ l, Even l ∧ 2 ≤ l ∧ l ≤ p - 3 ∧
      ∀ l', 0 < l' → l' % p = l % p →
        padicValRat p (gobelSequence k l' p) < 0 ∧
        ∃ n, 1 ≤ n ∧ n ≤ p ∧ ¬∃ z : ℤ, gobelSequence k l' n = z
    := by
  obtain ⟨q, hq, hqOdd, rfl⟩ := hmultiple
  let m := (p - 1) / 2
  have hm : 1 ≤ m := by omega
  have hmq : 1 ≤ m * q := Nat.mul_pos hm hq
  have hpOdd : Odd p := ⟨p / 2, by omega⟩
  obtain ⟨l, hEven, hl2, hlp, hlow, hhigh⟩ := exists_even_interior_walk hp hp13 hmod
  have hbase : ¬0 ≤ padicValRat p (gobelSequence m l p) := by
    intro h
    rcases (gobelSequence_half_pred_congruent_residue_walk p l hp hpOdd (by omega)).2.mp h
      with hzero | hprime <;> omega
  have : Fact p.Prime := ⟨hp⟩
  have hfactorial : padicValNat p p.factorial = 1 := by
    rw [Nat.padicValNat_def]
    simpa using (multiplicity_factorial_mul (p := p) 1)
  have hqmod : q ≡ 1 [MOD 2] := by
    change q % 2 = 1 % 2
    rw [Nat.odd_iff.mp hqOdd]
  have hmodexp : m * q ≡ m [MOD p - 1] := by
    have htwo : m * 2 = p - 1 := by dsimp [m]; omega
    simpa only [htwo, mul_one] using hqmod.mul_left' m
  have hproperties := gobelSequence_padic_key_properties p hp p hp.pos
  have hexp := hproperties.2.2.1 (m * q) m l p le_rfl (by omega) hp.pos le_rfl
    (by rwa [hfactorial]) (by rwa [hfactorial])
    (by simpa only [hfactorial, pow_one, Nat.totient_prime hp] using hmodexp)
  refine ⟨l, hEven, hl2, hlp, fun l' hl' hlmod => ?_⟩
  have hseed := hproperties.2.2.2 (m * q) l' l p le_rfl hmq hl' (by omega) hp.pos le_rfl
    (by rw [hfactorial, pow_one]; exact hlmod)
  have hneg : padicValRat p (gobelSequence (m * q) l' p) < 0 :=
    lt_of_not_ge fun h => hbase (hexp.1.mp (hseed.1.mp h))
  refine ⟨hneg, p, hp.pos, le_rfl, ?_⟩
  rintro ⟨z, hz⟩
  rw [hz, padicValRat.of_int] at hneg
  exact (not_lt_of_ge (Int.natCast_nonneg _) hneg)

end

end MetaMathlibExt
