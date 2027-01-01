/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import MathlibExt.NumberTheory.SumProductPrimeCover

/-!
# Bounded sums of inverses of small integers

Clearing the denominators of two sums over sets of `k` primes gives two numerators of degree
at most `2k - 1`, not `2k`. Thus even sets of primes much smaller than the modulus give more
than its square root in distinct sums. Every slope is then a quotient of differences.
Two counting injections enlarge products of those differences, then sums without signs;
the prime-field sum-product covering lemma finishes the argument.

Source: T. F. Bloom, Erdős Problems, Problem #1180, https://www.erdosproblems.com/1180.
UnsolvedMath record UM-30007221 (`EP-1180`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.SmallModularInversesSumsErdosProblem1180Wanted

@[expose] public section

/-- Erdős Problem 1180: for every `ε > 0` there is `C` such that, for every prime `p`, every
residue modulo `p` is a sum of at most `C` inverses `n⁻¹ mod p` with `1 ≤ n ≤ p^ε` (`n` coprime to
`p`; repetitions allowed). -/
def boundedSumsOfSmallInverses : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ p : ℕ, p.Prime → ∀ a : ZMod p,
    ∃ s : Multiset ℕ, s.card ≤ C ∧ (∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ (p : ℝ) ^ ε ∧ n.Coprime p) ∧
      (s.map fun n : ℕ => (n : ZMod p)⁻¹).sum = a

end

noncomputable section

open Finset Filter
open scoped Pointwise

private def value (p : ℕ) (s : Multiset ℕ) : ZMod p :=
  (s.map fun n : ℕ => (n : ZMod p)⁻¹).sum

-- A multiset witness tracks both the number of terms and the largest denominator.
private def good (p H c : ℕ) (x : ZMod p) : Prop :=
  ∃ s : Multiset ℕ, s.card ≤ c ∧ (∀ n ∈ s, 1 ≤ n ∧ n ≤ H ∧ n.Coprime p) ∧ value p s = x

private lemma good_zero {p H c : ℕ} : good p H c 0 := ⟨0, by simp [value]⟩

private lemma good_one {p : ℕ} : good p 1 1 1 := ⟨{1}, by simp [value]⟩

private lemma good_add {p H c d : ℕ} {a b : ZMod p} (ha : good p H c a)
    (hb : good p H d b) : good p H (c + d) (a + b) := by
  obtain ⟨s, hs, ms, rfl⟩ := ha
  obtain ⟨t, ht, mt, rfl⟩ := hb
  refine ⟨s + t, by simpa using Nat.add_le_add hs ht, ?_, by simp [value]⟩
  intro n hn
  exact (Multiset.mem_add.mp hn).elim (ms n) (mt n)

private lemma scale {p H J d n : ℕ} [Fact p.Prime] {b : ZMod p}
    (hn : 1 ≤ n ∧ n ≤ H ∧ n.Coprime p) (hb : good p J d b) :
    good p (H * J) d ((n : ZMod p)⁻¹ * b) := by
  obtain ⟨t, ht, mt, rfl⟩ := hb
  refine ⟨t.map (n * ·), by simpa using ht, ?_, ?_⟩
  · intro m hm
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hm
    obtain ⟨hj₁, hj₂, hj₃⟩ := mt j hj
    exact ⟨Nat.mul_pos hn.1 hj₁, Nat.mul_le_mul hn.2.1 hj₂, hn.2.2.mul_left hj₃⟩
  · clear mt ht
    induction t using Multiset.induction_on with
    | empty => simp [value]
    | cons i s ih =>
      simp only [value, Multiset.map_cons, Multiset.sum_cons, Nat.cast_mul, mul_inv_rev,
        mul_add] at ih ⊢
      rw [ih, mul_comm (i : ZMod p)⁻¹]

private lemma good_mul {p H J c d : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : good p H c a)
    (hb : good p J d b) : good p (H * J) (c * d) (a * b) := by
  obtain ⟨s, hs, ms, rfl⟩ := ha
  suffices h : good p (H * J) (s.card * d) (value p s * b) by
    obtain ⟨t, ht, mt, he⟩ := h
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ hs), mt, he⟩
  clear hs
  induction s using Multiset.induction_on with
  | empty => simpa [value] using (good_zero (p := p) (H := H * J) (c := 0))
  | cons i s ih =>
    have hi := scale (ms i (Multiset.mem_cons_self ..)) hb
    have h := good_add hi (ih fun j hj => ms j (Multiset.mem_cons_of_mem hj))
    simpa [value, add_mul, Nat.succ_mul, Nat.add_comm, add_comm] using h

private noncomputable def box (p H c : ℕ) [NeZero p] : Finset (ZMod p) := by
  classical exact univ.filter (good p H c)

private lemma mem_box {p H c : ℕ} [NeZero p] {x : ZMod p} : x ∈ box p H c ↔ good p H c x := by
  classical simp [box]

private lemma small_prime {p : ℕ} (hp : p.Prime) (a : ZMod p) : good p 1 p a := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Multiset.replicate a.val 1, by simpa using a.val_lt.le, ?_, ?_⟩
  · intro n hn
    have := Multiset.eq_of_mem_replicate hn
    subst n
    simp
  · simp [value]

private def omitted (U : Finset ℕ) (q : ℕ) := ∏ r ∈ U.erase q, r

-- Reduction modulo the modulus recovers the integer numerator; reduction modulo a prime
-- in the union then detects whether that prime occurs among the summands.
/-- Let `p` be prime and `H, k` natural numbers with `0 < H < p` and `k H^(2k - 1) < p`, using
natural number subtraction in the exponent. Distinct `k`-element subsets of the primes at most `H`
give distinct sums of inverses modulo `p`. -/
public lemma seed_inj {H k p : ℕ} [Fact p.Prime] (hH : 0 < H) (hHp : H < p)
    (hlift : k * H ^ (2 * k - 1) < p) : Set.InjOn (fun S : Finset ℕ =>
      ∑ q ∈ S, (q : ZMod p)⁻¹) (↑(H.primesLE.powersetCard k) : Set (Finset ℕ)) := by
  classical
  intro S hS T hT hsum
  obtain ⟨hSP, hSk⟩ := mem_powersetCard.mp hS
  obtain ⟨hTP, hTk⟩ := mem_powersetCard.mp hT
  let U := S ∪ T
  have hU : U ⊆ H.primesLE := union_subset hSP hTP
  have hUS : S ⊆ U := subset_union_left
  have hUT : T ⊆ U := subset_union_right
  have hcU : U.card ≤ 2 * k := by dsimp [U]; simpa [hSk, hTk, two_mul] using card_union_le S T
  have hclear (V : Finset ℕ) (hV : V ⊆ U) :
      ((∑ q ∈ V, omitted U q : ℕ) : ZMod p) =
      ((∏ r ∈ U, r : ℕ) : ZMod p) * ∑ q ∈ V, (q : ZMod p)⁻¹ := by
    rw [Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro q hq
    have hqP := hU (hV hq)
    have hq0 : (q : ZMod p) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt ((Nat.le_of_mem_primesLE hqP).trans_lt hHp), ZMod.val_zero] at hv
      exact (Nat.prime_of_mem_primesLE hqP).ne_zero hv
    rw [← prod_erase_mul U (fun r : ℕ => r) (hV hq), Nat.cast_mul]
    simp [omitted, hq0]
  have hbound (V : Finset ℕ) (hV : V ⊆ U) (hk : V.card = k) :
      ∑ q ∈ V, omitted U q < p := by
    refine lt_of_le_of_lt ?_ hlift
    calc
      _ ≤ ∑ _q ∈ V, H ^ (2 * k - 1) := by
        apply sum_le_sum
        intro q hq
        calc
          omitted U q ≤ ∏ _r ∈ U.erase q, H := prod_le_prod fun r hr =>
            Nat.le_of_mem_primesLE (hU (mem_of_mem_erase hr))
          _ = H ^ (U.erase q).card := prod_const _
          _ ≤ _ := Nat.pow_le_pow_right hH (by rw [card_erase_of_mem (hV hq)]; omega)
      _ = _ := by simp [hk]
  have hm := congrArg (fun z : ZMod p => ((∏ r ∈ U, r : ℕ) : ZMod p) * z) hsum
  have heq := congrArg ZMod.val ((hclear S hUS).trans (hm.trans (hclear T hUT).symm))
  rw [ZMod.val_natCast_of_lt (hbound S hUS hSk), ZMod.val_natCast_of_lt (hbound T hUT hTk)] at heq
  have distinguish (q : ℕ) (hq : q ∈ U) (V : Finset ℕ) :
      q ∣ ∑ r ∈ V, omitted U r ↔ q ∉ V := by
    have hprime := Nat.prime_of_mem_primesLE (hU hq)
    have hother (r : ℕ) (hr : r ≠ q) : q ∣ omitted U r :=
      dvd_prod_of_mem id (mem_erase.mpr ⟨hr.symm, hq⟩)
    constructor
    · intro hd hmem
      rw [← sum_erase_add _ _ hmem] at hd
      have he : q ∣ ∑ r ∈ V.erase q, omitted U r :=
        Finset.dvd_sum fun r hr => hother r (ne_of_mem_erase hr)
      have hbad := (Nat.dvd_add_right he).mp hd
      obtain ⟨r, hr, hdvd⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hbad
      have hprimeR := Nat.prime_of_mem_primesLE (hU (mem_of_mem_erase hr))
      have heqr := hprimeR.eq_one_or_self_of_dvd q hdvd
      exact (ne_of_mem_erase hr) (heqr.resolve_left hprime.ne_one).symm
    · intro hmem
      exact Finset.dvd_sum fun r hr => hother r (fun h => hmem (h ▸ hr))
  ext q
  by_cases hq : q ∈ U
  · have hh := (distinguish q hq S).symm
    rw [heq, distinguish q hq T] at hh
    tauto
  · exact iff_of_false (fun h => hq (hUS h)) (fun h => hq (hUT h))

private lemma desc_lower (n k : ℕ) : (n - k) ^ k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    calc
      _ ≤ n.descFactorial k * (n - k) := Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega : n - (k + 1) ≤ n - k) k).trans ih) (by omega)
      _ = _ := Nat.mul_comm ..

/-- For real exponents `a < b` and any real constant `C`, the inequality `C x^a < x^b` holds for
all sufficiently large real `x`. -/
public lemma absorb {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a < x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_gt_atTop C,
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  calc C * x ^ a < x ^ (b - a) * x ^ a := mul_lt_mul_of_pos_right hx (Real.rpow_pos_of_pos hx0 _)
       _ = x ^ b := by rw [← Real.rpow_add hx0, sub_add_cancel]

-- A weak Chebyshev estimate suffices. Both error terms are smaller than `y`.
private lemma theta_lower : ∀ᶠ y : ℝ in atTop, y / 4 ≤ Chebyshev.theta y := by
  filter_upwards [absorb (a := 3 / 4) (b := 1) (by norm_num) 100,
    eventually_ge_atTop (16 : ℝ)] with y herr hy
  rw [Real.rpow_one] at herr
  have hy₁ : 1 ≤ y := by linarith
  have hy₀ : 0 < y := by linarith
  have hψ := Chebyshev.psi_ge' hy₀.le
  have hθ := Chebyshev.psi_sub_theta_le hy₁
  have hlog := Real.log_le_rpow_div hy₀.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog' : Real.log (y + 2) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) hy₀.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hpow : y ^ (1 / 4 : ℝ) ≤ y ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy₁ (by norm_num)
  have hroot : Real.sqrt y * y ^ (1 / 4 : ℝ) = y ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy₀]; norm_num
  have he := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg y)
  have hl₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmain := mul_le_mul_of_nonneg_left hl₂ (sub_nonneg.mpr hy₁)
  nlinarith only [hψ, hθ, hlog', hlog, hpow, hroot, he, hmain, herr, hy, Real.log_two_lt_d9]

private lemma many_primes {a b : ℝ} (hb : 0 < b) (hab : b < a) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ b ≤ (⌊x ^ a⌋₊.primesLE.card : ℝ) := by
  let d := (a - b) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have ha : 0 < a := hb.trans hab
  filter_upwards [absorb (a := b + d) (b := a) (by dsimp [d]; linarith) (4 * C * a / d),
    (tendsto_rpow_atTop ha).eventually theta_lower, eventually_gt_atTop (1 : ℝ)] with x hx hθ hx1
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog := Real.log_le_rpow_div hx0.le hd
  change x ^ a / 4 ≤ Chebyshev.theta (x ^ a) at hθ
  have heq : Chebyshev.theta (x ^ a) = Chebyshev.theta (⌊x ^ a⌋₊ : ℕ) := by
    rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  rw [heq] at hθ
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
  have bound : (∑ q ∈ ⌊x ^ a⌋₊.primesLE, Real.log q) ≤
      (⌊x ^ a⌋₊.primesLE.card : ℝ) * Real.log (x ^ a) := by
    calc _ ≤ ∑ _q ∈ ⌊x ^ a⌋₊.primesLE, Real.log (x ^ a) := by
           apply sum_le_sum
           intro q hq
           apply Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos)
           exact (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hq)).trans (Nat.floor_le (by positivity))
         _ = _ := by simp
  rw [Real.log_rpow hx0] at bound
  rw [Real.rpow_add hx0] at hx
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_right hn (mul_pos ha (Real.log_pos hx1))
  have hC : 0 ≤ C * x ^ b * a := mul_nonneg ((Nat.cast_nonneg _).trans hn.le) ha.le
  have haux := mul_le_mul_of_nonneg_left hlog hC
  nlinarith only [hθ, bound, hlt, haux, hx, show (4 * C * a / d) * (x ^ b * x ^ d) =
    4 * (C * x ^ b * a * (x ^ d / d)) by ring]

private lemma seed {k H p : ℕ} [Fact p.Prime] (hH : 0 < H) (hHp : H < p)
    (hlift : k * H ^ (2 * k - 1) < p) (hsize : p < (H.primesLE.card.choose k) ^ 2) :
    p < (box p H k).card ^ 2 := by
  classical
  let f (S : Finset ℕ) := ∑ q ∈ S, (q : ZMod p)⁻¹
  have hs : ((H.primesLE.powersetCard k).image f) ⊆ box p H k := by
    intro a ha
    obtain ⟨S, hS, rfl⟩ := mem_image.mp ha
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
    apply mem_box.mpr
    refine ⟨S.val, hcard.le, ?_, rfl⟩
    intro q hq
    have h := hsub hq
    have hp := Fact.out (p := p.Prime)
    exact ⟨(Nat.prime_of_mem_primesLE h).pos, Nat.le_of_mem_primesLE h,
      (hp.coprime_iff_not_dvd.mpr (fun hh => (Nat.le_of_mem_primesLE h).not_gt
        (hHp.trans_le (Nat.le_of_dvd (Nat.prime_of_mem_primesLE h).pos hh)))).symm⟩
  have hc := card_le_card hs
  rw [card_image_of_injOn (seed_inj hH hHp hlift), card_powersetCard] at hc
  exact hsize.trans_le (Nat.pow_le_pow_left hc 2)

private lemma slopes {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (h : p < A.card ^ 2)
    (r : ZMod p) : ∃ v ∈ A - A, v ≠ 0 ∧ r * v ∈ A - A := by
  classical
  have hc : (univ : Finset (ZMod p)).card < (A ×ˢ A).card := by
    simpa [ZMod.card, pow_two] using h
  let f (z : ZMod p × ZMod p) := z.1 + r * z.2
  obtain ⟨a, ha, b, hb, hab, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (fun z _ => mem_univ (f z))
  obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_product.mp hb
  change a.1 + r * a.2=b.1 + r * b.2 at he
  have hv : a.2 ≠ b.2 := by
    intro hh
    rw [hh] at he
    exact hab (Prod.ext (add_right_cancel he) hh)
  refine ⟨a.2 - b.2, sub_mem_sub ha₂ hb₂, sub_ne_zero.mpr hv, ?_⟩
  rw [show r * (a.2 - b.2) = b.1 - a.1 by linear_combination he]
  exact sub_mem_sub hb₁ ha₁

private def products {p : ℕ} (A : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {1}
  | n + 1 => ((A - A) * products A n).erase 0

private lemma products_ne {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (n : ℕ)
    {x : ZMod p} (hx : x ∈ products A n) : x ≠ 0 := by
  cases n with
  | zero =>
    obtain rfl : x = 1 := mem_singleton.mp hx
    exact one_ne_zero
  | succ n => exact ne_of_mem_erase hx

-- For every nonzero slope choose a single direction vector. Its nonzero multiples
-- are distinct, and vectors from different slopes cannot coincide.
private lemma products_grow {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (h : p < A.card ^ 2)
    (n : ℕ) : (p - 1) * (products A n).card ≤ (products A (n + 1)).card ^ 2 := by
  classical
  choose v hv hne hr using slopes A h
  let D := (univ : Finset (ZMod p)).erase 0
  let B := products A n
  let B' := products A (n + 1)
  have bound : (D ×ˢ B).card ≤ (B' ×ˢ B').card := by
    apply card_le_card_of_injOn (fun z : ZMod p × ZMod p =>
      (z.1 * v z.1 * z.2, v z.1 * z.2))
    · intro z hz
      obtain ⟨hd, hb⟩ := mem_product.mp hz
      have hz0 := products_ne A n hb
      exact mem_product.mpr ⟨mem_erase.mpr ⟨mul_ne_zero (mul_ne_zero (ne_of_mem_erase hd)
        (hne _)) hz0, mul_mem_mul (hr _) hb⟩,
        mem_erase.mpr ⟨mul_ne_zero (hne _) hz0, mul_mem_mul (hv _) hb⟩⟩
    · rintro ⟨r, u⟩ hu ⟨s, w⟩ hw he
      have hfst : r * v r * u = s * v s * w := congrArg Prod.fst he
      have hsnd : v r * u = v s * w := congrArg Prod.snd he
      rw [mul_assoc, mul_assoc, ← hsnd] at hfst
      have hn : v r * u ≠ 0 := mul_ne_zero (hne r) (products_ne A n (mem_product.mp hu).2)
      have hrs := mul_right_cancel₀ hn hfst
      subst s
      exact Prod.ext rfl (mul_left_cancel₀ (hne _) hsnd)
  simpa [D, B, B', ZMod.card, pow_two, card_erase_of_mem] using bound

private lemma products_repr {p H k : ℕ} [Fact p.Prime] (n : ℕ) :
    products (box p H k) n ⊆ box p (H ^ n) ((2 * k) ^ n) - box p (H ^ n) ((2 * k) ^ n) := by
  induction n with
  | zero =>
    intro x hx
    obtain rfl : x = 1 := mem_singleton.mp hx
    exact mem_sub.mpr ⟨1, by simpa using mem_box.mpr (good_one (p := p)), 0,
      mem_box.mpr good_zero, sub_zero _⟩
  | succ n ih =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp (mem_of_mem_erase hx)
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp ha
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_sub.mp (ih hb)
    have prod {y z : ZMod p} (hy : y ∈ box p H k) (hz : z ∈ box p (H ^ n) ((2 * k) ^ n)) :
        good p (H ^ (n + 1)) (k * (2 * k) ^ n) (y * z) := by
      simpa only [pow_succ H, Nat.mul_comm H] using good_mul (mem_box.mp hy) (mem_box.mp hz)
    have cardEq : (2 * k) ^ (n + 1) = k * (2 * k) ^ n + k * (2 * k) ^ n := by rw [pow_succ]; ring
    rw [cardEq]
    exact mem_sub.mpr ⟨_, mem_box.mpr (good_add (prod hu hs) (prod hv ht)), _,
      mem_box.mpr (good_add (prod hu ht) (prod hv hs)), by ring⟩

private lemma sums_grow {p H k : ℕ} [Fact p.Prime] (D : Finset (ZMod p))
    (hD : D ⊆ box p H k - box p H k) (n : ℕ) :
    D.card * (box p H (n * k)).card ≤ (box p H ((n + 1) * k)).card ^ 2 := by
  classical
  let V := box p H k
  have rep (r : ZMod p) : ∃ v : ZMod p, r ∈ D → v ∈ V ∧ r + v ∈ V := by
    by_cases h : r ∈ D
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp (hD h)
      exact ⟨v, fun _ => ⟨hv, by simpa using hu⟩⟩
    · exact ⟨0, fun hr => (h hr).elim⟩
  choose v hv using rep
  let B := box p H (n * k)
  let B' := box p H ((n + 1) * k)
  have add {a b : ZMod p} (ha : a ∈ V) (hb : b ∈ B) : a + b ∈ B' := by
    apply mem_box.mpr
    simpa only [Nat.succ_mul, Nat.add_comm k] using good_add (mem_box.mp ha) (mem_box.mp hb)
  have bound : (D ×ˢ B).card ≤ (B' ×ˢ B').card := by
    apply card_le_card_of_injOn (fun z : ZMod p × ZMod p => (z.1 + v z.1 + z.2, v z.1 + z.2))
    · intro z hz
      obtain ⟨hd, hb⟩ := mem_product.mp hz
      exact mem_product.mpr ⟨add (hv _ hd).2 hb, add (hv _ hd).1 hb⟩
    · rintro ⟨r, u⟩ _ ⟨s, w⟩ _ he
      have hfst : r + v r + u = s + v s + w := congrArg Prod.fst he
      have hsnd : v r + u = v s + w := congrArg Prod.snd he
      rw [add_assoc, add_assoc, ← hsnd] at hfst
      obtain rfl := add_right_cancel hfst
      exact Prod.ext rfl (add_left_cancel hsnd)
  simpa only [B, B', card_product, pow_two] using bound

-- Four applications of the counting injection give |D|^15 ≤ |B₄|^16.
private lemma four_steps (D : ℕ) (f : ℕ → ℕ) (hzero : 1 ≤ f 0)
    (hg : ∀ n, D * f n ≤ f (n + 1) ^ 2) : D ^ 15 ≤ f 4 ^ 16 := by
  have step {n a b : ℕ} (h : D ^ a ≤ f n ^ b) : D ^ (b + a) ≤ f (n + 1) ^ (2 * b) := by
    calc _ = D ^ b * D ^ a := pow_add ..
         _ ≤ D ^ b * f n ^ b := Nat.mul_le_mul_left _ h
         _ = (D * f n) ^ b := (mul_pow ..).symm
         _ ≤ (f (n + 1) ^ 2) ^ b := Nat.pow_le_pow_left (hg n) b
         _ = _ := (pow_mul ..).symm
  have h : D ^ 0 ≤ f 0 ^ 1 := by simpa using hzero
  exact step (step (step (step h)))

private lemma covering {p H k : ℕ} [Fact p.Prime] (hp : 2 ^ 225 < p)
    (hseed : p < (box p H k).card ^ 2) (a : ZMod p) :
    ∃ b c d e : ZMod p, b ∈ box p (H ^ 4) (4 * (2 * k) ^ 4) ∧ c ∈ box p (H ^ 4) (4 * (2 * k) ^ 4) ∧
      d ∈ box p (H ^ 4) (4 * (2 * k) ^ 4) ∧ e ∈ box p (H ^ 4) (4 * (2 * k) ^ 4) ∧
      b * c + d + e = a := by
  classical
  let A := box p H k
  let D := products A 4
  let X := box p (H ^ 4) (4 * (2 * k) ^ 4)
  have hm : (p - 1) ^ 15 ≤ D.card ^ 16 := four_steps _ (fun j => (products A j).card)
    (by simp [products]) (products_grow A hseed)
  have ha : D.card ^ 15 ≤ X.card ^ 16 :=
    four_steps _ (fun j => (box p (H ^ 4) (j * (2 * k) ^ 4)).card)
    (card_pos.mpr ⟨0, mem_box.mpr good_zero⟩) (sums_grow D (products_repr 4))
  have hs : (p - 1) ^ 225 ≤ X.card ^ 256 := calc
    _ = ((p - 1) ^ 15) ^ 15 := by rw [← pow_mul]
    _ ≤ (D.card ^ 16) ^ 15 := Nat.pow_le_pow_left hm _
    _ = (D.card ^ 15) ^ 16 := by simp only [← pow_mul]
    _ ≤ (X.card ^ 16) ^ 16 := Nat.pow_le_pow_left ha _
    _ = _ := by rw [← pow_mul]
  have hcard : p ^ 3 < X.card * X.card * X.card * X.card := by
    by_contra! hc
    have hx : X.card ^ 4 ≤ p ^ 3 := by simpa only [pow_succ, pow_zero, one_mul] using hc
    have hh : (p - 1) ^ 225 ≤ p ^ 192 := hs.trans (by
      simpa only [← pow_mul] using (Nat.pow_le_pow_left hx 64))
    have hp2 := (Fact.out : p.Prime).two_le
    have hn : p ^ 225 ≤ 2 ^ 225 * p ^ 192 := calc
      _ ≤ (2 * (p - 1)) ^ 225 := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ 225 * (p - 1) ^ 225 := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_left _ hh
    have hlt : 2 ^ 225 * p ^ 192 < p ^ 225 := calc
      _ < p * p ^ 192 := Nat.mul_lt_mul_of_pos_right hp (by positivity)
      _ = p ^ 193 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have h := MetaMathlibExt.product_add_add_eq_univ_of_card_mul_gt p X X X X hcard
  have hmema : a ∈ X * X + X + X := by rw [h]; exact mem_univ _
  obtain ⟨z, hz, e, he, rfl⟩ := mem_add.mp hmema
  obtain ⟨w, hw, d, hd, rfl⟩ := mem_add.mp hz
  obtain ⟨b, hb, c, hc, rfl⟩ := mem_mul.mp hw
  exact ⟨b, c, d, e, hb, hc, hd, he, rfl⟩

private lemma good_mono {p H J c : ℕ} {a : ZMod p} (h : H ≤ J) (ha : good p H c a) :
    good p J c a := by
  obtain ⟨s, hs, ms, he⟩ := ha
  exact ⟨s, hs, fun n hn => ⟨(ms n hn).1, (ms n hn).2.1.trans h, (ms n hn).2.2⟩, he⟩

-- The exponent interval 1/(2k) < b < a < 1/(2k-1) simultaneously guarantees enough
-- prime subsets and prevents their cleared numerators from wrapping modulo p.
private lemma large_primes (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z : ZMod p, good p ⌊(p : ℝ) ^ ε⌋₊ c z := by
  obtain ⟨k, hk⟩ := exists_nat_gt (8 / ε + 2)
  have hk₀ : (2 : ℝ) < k := by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hε]
  let a : ℝ := 1 / (2 * k - 1 / 2)
  let b : ℝ := 1 / (2 * k - 1 / 4)
  have hda : (0 : ℝ) < 2 * k - 1 / 2 := by linarith
  have hdb : (0 : ℝ) < 2 * k - 1 / 4 := by linarith
  have ha : 0 < a := one_div_pos.mpr hda
  have hb : 0 < b := one_div_pos.mpr hdb
  have hba : b < a := one_div_lt_one_div_of_lt hda (by linarith)
  have ha₁ : a < 1 := (div_lt_iff₀ hda).mpr (by linarith)
  have hsmall : 8 * a ≤ ε := by
    have h := (div_lt_iff₀ hε).mp (show 8 / ε < k from by linarith)
    dsimp [a]
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hda]
    nlinarith [mul_pos hε (by linarith : (0 : ℝ) < (k : ℝ) - 1 / 2)]
  have hexp : a * ((2 * k - 1 : ℕ) : ℝ) < 1 := by
    have hkN : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
    have hc : 1 ≤ 2 * k := by omega
    rw [Nat.cast_sub hc]; push_cast
    dsimp [a]; rw [one_div_mul_eq_div, div_lt_iff₀ hda]; linarith
  have hcount : (1 / 2 : ℝ) < b * k := by
    dsimp [b]; rw [one_div_mul_eq_div, lt_div_iff₀ hdb]; linarith
  let M := 4 * (2 * k) ^ 4
  refine ⟨M * M + M + M, ?_⟩
  have hP := many_primes hb hba ((k : ℝ) + 1)
  have hNat : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (2 ^ 225 : ℕ), hNat.eventually hP,
    hNat.eventually (absorb hexp k), hNat.eventually (absorb hcount k.factorial)]
    with p hbig hπ hlift hc
  intro hp z
  have : Fact p.Prime := ⟨hp⟩
  have hp₁ : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp₀ := zero_lt_one.trans hp₁
  let H := ⌊(p : ℝ) ^ a⌋₊
  have hHle : (H : ℝ) ≤ (p : ℝ) ^ a := Nat.floor_le (by positivity)
  have hH : 1 ≤ H := (Nat.le_floor_iff (by positivity)).mpr (by
    simpa using Real.one_le_rpow hp₁.le ha.le)
  have hHp : H < p := by
    have hh : (p : ℝ) ^ a < (p : ℝ) := by simpa using Real.rpow_lt_rpow_of_exponent_lt hp₁ ha₁
    exact_mod_cast hHle.trans_lt hh
  change (k : ℝ) * (p : ℝ) ^ (a * (2 * k - 1 : ℕ)) < (p : ℝ) ^ (1 : ℝ) at hlift
  rw [Real.rpow_one, Real.rpow_mul hp₀.le, Real.rpow_natCast] at hlift
  have hlift' : k * H ^ (2 * k - 1) < p := by
    exact_mod_cast lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg H) hHle (2 * k - 1)) (Nat.cast_nonneg k)) hlift
  change ((k : ℝ) + 1) * (p : ℝ) ^ b ≤ (H.primesLE.card : ℝ) at hπ
  have hxb := Real.one_le_rpow hp₁.le hb.le
  have hkx := mul_le_mul_of_nonneg_left hxb (Nat.cast_nonneg k)
  have hkπ : k ≤ H.primesLE.card := by
    exact_mod_cast (show (k : ℝ) ≤ H.primesLE.card by nlinarith only [hkx, hxb, hπ])
  have hπ' : (p : ℝ) ^ b ≤ ((H.primesLE.card - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkπ]; nlinarith [mul_le_mul_of_nonneg_left hxb (Nat.cast_nonneg k)]
  have hch : (p : ℝ) ^ (b * k) ≤ (k.factorial : ℝ) * (H.primesLE.card.choose k : ℝ) := by
    rw [Real.rpow_mul hp₀.le, Real.rpow_natCast]
    refine (pow_le_pow_left₀ (Real.rpow_nonneg hp₀.le _) hπ' _).trans ?_
    have h := desc_lower H.primesLE.card k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact_mod_cast h
  change (k.factorial : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) < (p : ℝ) ^ (b * k) at hc
  have hch' := lt_of_mul_lt_mul_left (hc.trans_le hch) (Nat.cast_nonneg k.factorial)
  have hsize : p < (H.primesLE.card.choose k) ^ 2 := by
    have := pow_lt_pow_left₀ hch' (Real.rpow_nonneg hp₀.le _) (show (2 : ℕ) ≠ 0 by decide)
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hp₀.le] at this
    exact_mod_cast this
  obtain ⟨u, v, w, t, hu, hv, hw, ht, rfl⟩ := covering hbig (seed hH hHp hlift' hsize) z
  have hHH : H ^ 4 ≤ H ^ 4 * H ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  apply good_mono (J := ⌊(p : ℝ) ^ ε⌋₊) (H := H ^ 4 * H ^ 4)
  · apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    calc _ ≤ ((p : ℝ) ^ a) ^ 4 * ((p : ℝ) ^ a) ^ 4 := by gcongr
         _ = ((p : ℝ) ^ a) ^ 8 := by ring
         _ = (p : ℝ) ^ (8 * a) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp₀.le]; congr 1; ring
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp₁.le hsmall
  · exact good_add (good_add (good_mul (mem_box.mp hu) (mem_box.mp hv))
      (good_mono hHH (mem_box.mp hw))) (good_mono hHH (mem_box.mp ht))

/--
Resolved true: Shparlinski proved that for all sufficiently large primes `p`, every residue is a sum
of `≪ ε^{-3}` inverses `n⁻¹` with `1 ≤ n ≤ p^ε` (Glibichuk: `≪ ε^{-2}`); these bounds are not proved
here, the statement asserts only that some `C` exists. The remaining primes need at most `p - 1`
copies of `1`. erdosproblems.com/1180 lists the problem as proved. Source: T. F. Bloom, Erdős
Problems, Problem #1180, https://www.erdosproblems.com/1180 (status PROVED); resolution: I. E.
Shparlinski, On a question of Erdős and Graham, Arch. Math. (Basel) 78 (2002), 445-448,
erdosproblems.com/1180: answered yes with C_ε ≪ ε^{-3} (for all large p); improved to ε^{-2} by A.
A. Glibichuk, Mat. Zametki (2006), 384-395.
-/
public theorem boundedSumsOfSmallInverses_holds : boundedSumsOfSmallInverses := by
  intro ε hε
  obtain ⟨c, hc⟩ := large_primes ε hε
  obtain ⟨P, hP⟩ := eventually_atTop.1 hc
  refine ⟨max P c, fun p hp z => ?_⟩
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hfloor := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg p) ε)
  by_cases h : P ≤ p
  · obtain ⟨s, hs, ms, he⟩ := hP p h hp z
    exact ⟨s, hs.trans (le_max_right ..), fun n hn => ⟨(ms n hn).1,
      (Nat.cast_le.mpr (ms n hn).2.1).trans hfloor, (ms n hn).2.2⟩, he⟩
  · obtain ⟨s, hs, ms, he⟩ := small_prime hp z
    refine ⟨s, hs.trans ((le_of_not_ge h).trans (le_max_left ..)), fun n hn => ?_, he⟩
    exact ⟨(ms n hn).1, (by exact_mod_cast (ms n hn).2.1 : (n:ℝ) ≤ 1).trans
      (Real.one_le_rpow hp₁ hε.le), (ms n hn).2.2⟩

end

end MathlibExt.NumberTheory.SmallModularInversesSumsErdosProblem1180Wanted
