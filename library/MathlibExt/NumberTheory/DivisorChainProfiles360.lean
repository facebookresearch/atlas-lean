/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsBasis
import Mathlib.Tactic

open Finset ArithmeticFunction

namespace MetaMathlibExt
namespace DivisorChainProfiles

/-- Successive ratios of divisor chains with a fixed length and endpoint. -/
@[expose] public def jumps (s : Bool) : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 1 then {[]} else ∅
  | k + 1, n => n.divisors.biUnion fun d =>
    if s && d == 1 then ∅ else (jumps s k (n / d)).image (List.cons d)

private lemma jumps_mem (s : Bool) (k n : ℕ) (hn : n ≠ 0) (w : List ℕ) :
    w ∈ jumps s k n ↔ w.length = k ∧ w.prod = n ∧ ∀ d ∈ w, s = true → d ≠ 1 := by
  induction k generalizing w n with
  | zero =>
    cases w <;> by_cases h : n = 1 <;> simp_all [jumps]; omega
  | succ k ih =>
    cases w with
    | nil => simp [jumps]; grind
    | cons d w =>
      constructor
      · intro h
        obtain ⟨b,hb,h⟩ := mem_biUnion.mp h
        split_ifs at h with he
        · simp at h
        obtain ⟨u,hu,heq⟩ := mem_image.mp h
        obtain ⟨rfl,rfl⟩ := List.cons.inj heq
        have hb' := Nat.mem_divisors.mp hb
        obtain ⟨h₁,h₂,h₃⟩ := (ih _ (Nat.div_pos (Nat.le_of_dvd (by omega) hb'.1)
          (Nat.pos_of_mem_divisors hb)).ne' _).mp hu
        simp only [List.length_cons, List.prod_cons, List.mem_cons, Nat.succ.injEq]
        refine ⟨h₁, ?_, ?_⟩
        · rw [h₂, Nat.mul_div_cancel' hb'.1]
        · grind
      · rintro ⟨hw,hp,hs⟩
        rw [List.prod_cons] at hp
        have hdz : d ≠ 0 := by rintro rfl; simp_all
        have hd : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨w.prod,hp.symm⟩,hn⟩
        refine mem_biUnion.mpr ⟨d,hd,?_⟩
        have hd1 : ¬ (s && d == 1) = true := by
          simpa using (show ¬(s = true ∧ d = 1) from fun h => hs d (by simp) h.1 h.2)
        simp only [hd1]
        apply mem_image.mpr
        have hq : n / d = w.prod := by rw [← hp, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hdz)]
        have hwz : w.prod ≠ 0 := by rintro h; simp_all
        refine ⟨w, ?_,rfl⟩
        rw [hq, ih _ hwz]
        exact ⟨by simpa using hw,rfl,fun t ht => hs t (by simp [ht])⟩

private abbrev Z := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

private def basisWeight (s : Bool) : ArithmeticFunction ℤ := if s then Z - 1 else Z

private lemma weight_apply (s : Bool) (n : ℕ) (hn : 0 < n) :
    basisWeight s n = if s && n == 1 then 0 else 1 := by
  cases s <;> by_cases h : n = 1 <;>
    simp [basisWeight, h, hn.ne', natCoe_apply]

private lemma count_eq (s : Bool) (k n : ℕ) :
    ((jumps s k n).card : ℤ) = (basisWeight s ^ k) n := by
  induction k generalizing n with
  | zero => by_cases h : n = 1 <;> simp [jumps, h]
  | succ k ih =>
    rw [pow_succ', ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun d m => basisWeight s d * (basisWeight s ^ k) m)]
    change ((n.divisors.biUnion _).card : ℤ) = _
    rw [card_biUnion]
    · push_cast
      apply sum_congr rfl
      intro d hd
      rw [weight_apply s d (Nat.pos_of_mem_divisors hd)]
      split_ifs
      · simp
      · rw [card_image_of_injective _ List.cons_injective, ih, one_mul]
    · intro a ha b hb hab
      apply disjoint_left.mpr
      intro w hx hy
      dsimp only at hx hy
      split_ifs at hx hy <;> simp only [Finset.notMem_empty, mem_image] at hx hy
      obtain ⟨x,_,rfl⟩ := hx
      obtain ⟨y,_,he⟩ := hy
      exact hab (List.cons.inj he).1.symm

private lemma prime_power {p : ℕ} (hp : p.Prime) (k e : ℕ) :
    (Z ^ (k + 1)) (p ^ e) = (Nat.choose (e + k) k : ℤ) := by
  induction k generalizing e with
  | zero => simp [hp.ne_zero]
  | succ k ih =>
    rw [pow_succ, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    exact_mod_cast Nat.sum_range_add_choose e k

private lemma weak_count (k n : ℕ) (hn : n ≠ 0) :
    ((jumps false (k + 1) n).card : ℤ) =
      ∏ p ∈ n.primeFactors, (Nat.choose (n.factorization p + k) k : ℤ) := by
  rw [count_eq]
  change (Z ^ (k+1)) n = _
  have hm : (Z ^ (k+1)).IsMultiplicative := by arith_mult
  rw [hm.multiplicative_factorization _ hn]
  exact prod_congr n.support_factorization fun p hp =>
    prime_power (Nat.prime_of_mem_primeFactors hp) _ _

private lemma strict_count (k n : ℕ) :
    ((jumps true k n).card : ℤ) = ∑ j ∈ range (k+1),
      (-1 : ℤ) ^ (k-j) * k.choose j * (jumps false j n).card := by
  simp_rw [count_eq]
  change ((Z - 1) ^ k) n = _
  rw [sub_eq_add_neg, add_pow]
  let ev : ArithmeticFunction ℤ →+ ℤ := ⟨⟨fun f => f n, rfl⟩, fun _ _ => rfl⟩
  change ev _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  have he : Z ^ j * (-1) ^ (k-j) * (k.choose j : ArithmeticFunction ℤ) =
      ((-1 : ℤ) ^ (k-j) * k.choose j) • (Z ^ j) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [he]
  change ((-1 : ℤ) ^ (k-j) * k.choose j) • (Z ^ j) n = _
  rw [zsmul_eq_mul]
  rfl

/-- Number of strict decreases between adjacent entries. -/
public abbrev descents : List ℕ → ℕ := MetaMathlibExt.listDescents

private lemma lower_prod (w : List ℕ) (h : ∀ a ∈ w, 2 ≤ a) : 2 ^ w.length ≤ w.prod := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h _ (by simp)) (ih (fun x hx => h _ (by simp [hx])))

private lemma vanish_360 (k : ℕ) (hk : 6 < k) : (jumps true k 360).card = 0 := by
  by_cases h : k < 9
  · interval_cases k <;> decide +kernel
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hl,hp,hs⟩ := (jumps_mem _ _ _ (by decide) _).mp hw
  have hpos (x) (hx : x ∈ w) : x ≠ 0 := by
    rintro rfl
    have := List.prod_eq_zero hx
    omega
  have H := lower_prod w fun x hx => by have := hpos x hx; have := hs x hx rfl; omega
  rw [hl,hp] at H
  have H' : (2:ℕ)^9 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  omega

-- The jump list gives all vertices after the initial vertex by successive products.
private def vertices (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => a*d :: vertices (a*d) ds

/-- Divisor chains starting at the given positive integer, with the initial vertex omitted. -/
@[expose] public def chain (s : Bool) (a n : ℕ) : List ℕ → Prop
  | [] => a = n
  | b :: bs => a ∣ b ∧ 0 < b ∧ (s = true → a ≠ b) ∧ chain s b n bs

private lemma chain_iff {s : Bool} {a n : ℕ} (ha : 0 < a) (l : List ℕ) :
    chain s a n l ↔ ∃ w : List ℕ, vertices a w = l ∧ a*w.prod = n ∧
      ∀ x ∈ w, 0 < x ∧ (s = true → x ≠ 1) := by
  induction l generalizing a with
  | nil =>
    constructor
    · intro h
      exact ⟨[],rfl,by simpa [chain] using h,by simp⟩
    · rintro ⟨w,hw,hp,_⟩
      cases w <;> simp_all [vertices,chain]
  | cons b bs ih =>
    constructor
    · rintro ⟨⟨x,hx⟩,hb,hne,ht⟩
      obtain ⟨t,he,hp,hs⟩ := (ih hb).mp ht
      refine ⟨x::t,by simp [vertices,← hx,he],by simpa [← mul_assoc, ← hx] using hp,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨by by_contra! h; simp_all, fun h hx1 => hne h (by simp_all)⟩
      · exact hs d hd
    · rintro ⟨w,hw,hp,hs⟩
      cases w with
      | nil => simp [vertices] at hw
      | cons x t =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hw
        have hx := hs x (by simp)
        refine ⟨dvd_mul_right .., Nat.mul_pos ha hx.1, ?_, (ih (Nat.mul_pos ha hx.1)).mpr ?_⟩
        · intro H eq
          exact hx.2 H (Nat.eq_one_of_dvd_one (by
            have he : a*x = a*1 := by simpa using eq.symm
            rw [Nat.mul_left_cancel ha he]))
        · exact ⟨t,rfl,by simpa [mul_assoc] using hp, fun d hd => hs d (by simp [hd])⟩

private lemma vertices_length (a : ℕ) (w : List ℕ) : (vertices a w).length = w.length := by
  induction w generalizing a <;> simp_all [vertices]

private lemma vertices_inj {a : ℕ} (ha : 0 < a) {v w : List ℕ}
    (hv : ∀ x ∈ v, 0 < x) (h : vertices a v = vertices a w) : v = w := by
  induction v generalizing a w with
  | nil => cases w <;> simp_all [vertices]
  | cons x t ih =>
    cases w with
    | nil => simp [vertices] at h
    | cons y u =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj h
      obtain rfl := Nat.mul_left_cancel ha h₁
      rw [ih (Nat.mul_pos ha (hv x (by simp))) (by intro z hz; exact hv z (by simp [hz])) h₂]

private lemma jump_pos {s k n} (hn : 0 < n) {w : List ℕ} (h : w ∈ jumps s k n)
    {x : ℕ} (hx : x ∈ w) : 0 < x := by
  obtain ⟨_,hp,_⟩ := (jumps_mem s k n hn.ne' w).mp h
  by_contra! hzero
  have : 0 ∈ w := by simpa [show x = 0 by omega] using hx
  have := List.prod_eq_zero this
  omega

private lemma chain_card (s : Bool) (k n : ℕ) (hn : 0 < n) :
    Nat.card {l : List ℕ // l.length = k ∧ chain s 1 n l} = (jumps s k n).card := by
  classical
  symm
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  let V (w : jumps s k n) : {l : List ℕ // l.length = k ∧ chain s 1 n l} := by
    refine ⟨vertices 1 w.1, ?_⟩
    obtain ⟨hl,hp,hs⟩ := (jumps_mem s k n hn.ne' w.1).mp w.2
    exact ⟨(vertices_length ..).trans hl, (chain_iff (by decide) _).mpr
      ⟨w.1,rfl,by simpa using hp,fun x hx => ⟨jump_pos hn w.2 hx, hs x hx⟩⟩⟩
  apply Equiv.ofBijective V
  constructor
  · intro a b h
    exact Subtype.ext (vertices_inj (by decide) (fun _ hx => jump_pos hn a.2 hx)
      (congrArg Subtype.val h))
  · rintro ⟨l,hl,hc⟩
    obtain ⟨w,hw,hp,hs⟩ := (chain_iff (by decide) l).mp hc
    refine ⟨⟨w,(jumps_mem s k n hn.ne' w).mpr ⟨?_,by simpa using hp,fun d hd => (hs d hd).2⟩⟩,
      Subtype.ext hw⟩
    simpa [← hw,vertices_length] using hl

end DivisorChainProfiles

open DivisorChainProfiles in
/-- **Strict and weak factorization chains of 360.**
Assume the endpoint is an integer greater than one. For a positive step count, weak divisor
chains from one to that endpoint have one stars-and-bars factor for each prime exponent. The
strict count is the alternating binomial transform of the weak count, allowing zero steps in the
transform. Encoding a chain by its successive ratios gives its ordered factorization.

At 360 the strict counts in lengths one through six are 1, 22, 111, 220, 190 and 60; no longer
strict chain exists. The successive ratios of the sixty longest chains have zero, one, two or
three descents in 1, 17, 33 and 9 cases respectively.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction* (2018),
[Example 8.34, p. 116](http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=116) and
[Exercise 8.8, p. 118](http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=118).
The exercise interprets incidence powers by weak chains. The strict and descent counts specialize
that interpretation to divisor intervals. -/
public theorem strict_and_weak_factorization_chains_of_three_hundred_sixty :
    let C (s : Bool) (k n : ℕ) := Nat.card {l : List ℕ // l.length = k ∧ chain s 1 n l}
    (∀ k n, 1 < n → (C false (k+1) n : ℤ) =
      ∏ p ∈ n.primeFactors, (Nat.choose (n.factorization p+k) k : ℤ)) ∧
    (∀ k n, 1 < n → (C true k n : ℤ) = ∑ j ∈ range (k+1),
      (-1 : ℤ)^(k-j) * k.choose j * C false j n) ∧
    (∀ i : Fin 6, C true (i.val+1) 360 = (![1,22,111,220,190,60] : Fin 6 → ℕ) i) ∧
    (∀ k > 6, C true k 360 = 0) ∧
    (∀ i : Fin 4, ((jumps true 6 360).filter fun l => descents l = i.val).card =
      (![1,17,33,9] : Fin 4 → ℕ) i) := by
  dsimp only
  refine ⟨fun k n hn => ?_,fun k n hn => ?_,fun i => ?_,fun k hk => ?_,?_⟩
  · rw [chain_card _ _ n (by omega)]
    exact weak_count k n (by omega)
  · simp_rw [chain_card _ _ _ (by omega : 0 < n)]
    exact strict_count k n
  · rw [chain_card _ _ 360 (by decide)]
    exact (by decide +kernel : ∀ j : Fin 6, (jumps true (j.val+1) 360).card =
      (![1,22,111,220,190,60] : Fin 6 → ℕ) j) i
  · rw [chain_card _ _ 360 (by decide), vanish_360 k hk]
  · decide +kernel

end MetaMathlibExt
