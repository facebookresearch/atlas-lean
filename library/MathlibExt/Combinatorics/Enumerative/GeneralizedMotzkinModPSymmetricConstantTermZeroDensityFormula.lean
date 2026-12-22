/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.FloorPow
public import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinPrimeSymmetry
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo


/-!
# Density of zeros of shifted central trinomial combinations

For integer parameters with a nonzero off-center coefficient, a prime modulus, fewer shifts than
the modulus, and nonvanishing central trinomial coefficients modulo that prime, the density of
zeros is determined by the last digits without carries and two finite counts for carry parities.
The proof derives the square identity from nonvanishing, splits the shifted sum at its first
carry, and proves convergence of the two-state counts for all natural cutoffs.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Lemma 2.
-/

namespace MetaMathlibExt

open LaurentPolynomial Filter Topology

private theorem square_of_nonzero (α β : ℤ) (p : ℕ) (hp : p.Prime)
    (hne : ¬(centralTrinomial α β (p - 1) ≡ 0 [ZMOD p])) :
    centralTrinomial α β (p - 1) ^ 2 ≡ 1 [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  apply centralTrinomial_prime_minus_one_sq α β p hp
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero] at hne ⊢
  push_cast
  rcases hp.two_le.eq_or_lt with rfl | hp2
  · have ht : centralTrinomial α β 1 = β := by
      rw [centralTrinomial, pow_one, trinomialLaurent,
        ← single_eq_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C]
      norm_num [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, -single_eq_C_mul_T]
    simp only [Nat.reduceSub, ht] at hne
    have h4 : (4 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide)
    simpa [h4] using pow_ne_zero 2 hne
  · have hs := centralTrinomial_mod_prime_symmetry α β p 0 hp hp2 (Nat.zero_le _)
    rw [← ZMod.intCast_eq_intCast_iff] at hs
    push_cast at hs
    have hz : centralTrinomial α β 0 = 1 := by
      simp [centralTrinomial, AddMonoidAlgebra.one_def,
        -single_eq_C_mul_T]
    simp only [Nat.sub_zero, hz, Int.cast_one, mul_one] at hs
    intro hd
    have hexp : (p - 1) / 2 ≠ 0 := by omega
    apply hne
    rw [hs, hd, zero_pow hexp]

private theorem two_state_count (p : ℕ) (hp : 1 < p)
    (F G D : ℕ → Prop) [DecidablePred F] [DecidablePred G] [DecidablePred D]
    (hlow : ∀ u d, d < p - 1 → (F (u * p + d) ↔ D d))
    (hcarry : ∀ u, F (u * p + (p - 1)) ↔ G u) (N : ℕ) :
    Nat.count F (N * p) = N * Nat.count D (p - 1) + Nat.count G N := by
  have hblock (u : ℕ) : Nat.count (fun d => F (u * p + d)) p =
      Nat.count D (p - 1) + if G u then 1 else 0 := by
    rw [show p = (p - 1) + 1 by omega, Nat.count_add, Nat.count_one]
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    congr 1
    · simp only [Nat.count_eq_card_filter_range]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right (fun hd => hlow u d hd)
    · simp only [Nat.add_zero, hcarry]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.add_mul, Nat.one_mul, Nat.count_add, hblock, ih, Nat.count_succ, Nat.add_mul]
    omega

private theorem recursive_error_tendsto (B : ℕ) (hB : 1 < B) (e : ℕ → ℝ)
    (A M : ℝ) (hM : 0 ≤ M)
    (hstep : ∀ N, |e N| ≤ A + |e (N / B)|)
    (hbound : ∀ N, |e N| ≤ M * N) :
    Tendsto (fun N : ℕ => e N / N) atTop (𝓝 0) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hiter (K N : ℕ) : |e N| ≤ A * K + M * N / (B : ℝ) ^ K := by
    induction K generalizing N with
    | zero => simpa using hbound N
    | succ K ih =>
      have hq : ((N / B : ℕ) : ℝ) ≤ (N : ℝ) / B := Nat.cast_div_le
      have ht : M * ((N / B : ℕ) : ℝ) / (B : ℝ) ^ K ≤
          M * (N : ℝ) / (B : ℝ) ^ (K + 1) := by
        calc _ ≤ M * ((N : ℝ) / B) / (B : ℝ) ^ K :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hM) (by positivity)
          _ = _ := by rw [pow_succ]; field_simp
      have hi := ih (N / B)
      have hs := hstep N
      push_cast
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, M / (B : ℝ) ^ K < ε / 2 := by
    have ht : Tendsto (fun K : ℕ => M / (B : ℝ) ^ K) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, Nat.cast_pow] using
        (tendsto_const_div_atTop_nhds_zero_nat M).comp
          (tendsto_pow_atTop_atTop_of_one_lt hB)
    exact (ht.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 2))).exists
  have ht : Tendsto (fun N : ℕ => A * K / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (ht.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 2)))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hi := div_le_div_of_nonneg_right (hiter K N) hNr.le
  have he : (A * K + M * N / (B : ℝ) ^ K) / N = A * K / N + M / (B : ℝ) ^ K := by
    field_simp
  rw [he] at hi
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNr]
  exact hi.trans_lt (by linarith [hN₀ N (by omega)])

/-- **Density for a two-state digit test.** Let $p>1$ and let $F,G,D,E$ be decidable
predicates on $\mathbb N$. Suppose that for every $u$ and every $d<p-1$, $F(up+d)$ holds exactly
when $D(d)$ does and $G(up+d)$ holds exactly when $E(d)$ does, while $F(up+p-1)$ holds exactly
when $G(u)$ does and $G(up+p-1)$ exactly when $F(u)$ does. Then the proportion of $n<N$ with
$F(n)$ tends to $\bigl(p\,\#\{d<p-1 : D(d)\} + \#\{d<p-1 : E(d)\}\bigr)/(p^2-1)$.

Source: proved here. -/
public theorem two_state_count_limit (p : ℕ) (hp : 1 < p)
    (F G D E : ℕ → Prop) [DecidablePred F]
    [DecidablePred D] [DecidablePred E]
    (hF : ∀ u d, d < p - 1 → (F (u * p + d) ↔ D d))
    (hFc : ∀ u, F (u * p + (p - 1)) ↔ G u)
    (hG : ∀ u d, d < p - 1 → (G (u * p + d) ↔ E d))
    (hGc : ∀ u, G (u * p + (p - 1)) ↔ F u) :
    Tendsto (fun N : ℕ => (Nat.count F N : ℝ) / N) atTop
      (𝓝 (((p : ℝ) * Nat.count D (p - 1) + Nat.count E (p - 1)) /
        ((p : ℝ) ^ 2 - 1))) := by
  classical
  let B := p * p
  let L := p * Nat.count D (p - 1) + Nat.count E (p - 1)
  let δ : ℝ := (L : ℝ) / ((B : ℝ) - 1)
  have hB : 1 < B := by dsimp [B]; nlinarith
  have hBr : (1 : ℝ) < B := by exact_mod_cast hB
  have hL : L ≤ B - 1 := by
    have h₀ := Nat.count_le (p := D) (n := p - 1)
    have h₁ := Nat.count_le (p := E) (n := p - 1)
    have hm := Nat.mul_le_mul_left p h₀
    have hsq : 1 ≤ p * p := by nlinarith
    dsimp [L, B]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.sub_add_cancel hsq]
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by linarith)]
    have hc : (L : ℝ) ≤ (B - 1 : ℕ) := by exact_mod_cast hL
    simpa only [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] using hc
  have hδ : δ * ((B : ℝ) - 1) = L := by
    dsimp [δ]
    exact div_mul_cancel₀ _ (by linarith)
  have hrec (N : ℕ) : Nat.count F (N * B) = N * L + Nat.count F N := by
    dsimp [B, L]
    rw [← Nat.mul_assoc, two_state_count p hp F G D hF hFc,
      two_state_count p hp G F E hG hGc]
    ring
  let e (N : ℕ) : ℝ := Nat.count F N - δ * N
  have hbound (N : ℕ) : |e N| ≤ N := by
    have hc : (Nat.count F N : ℝ) ≤ N := by exact_mod_cast Nat.count_le (p := F) (n := N)
    have hc0 : (0 : ℝ) ≤ Nat.count F N := Nat.cast_nonneg _
    dsimp [e]
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hstep (N : ℕ) : |e N| ≤ (B : ℝ) + |e (N / B)| := by
    let R := Nat.count (fun d => F (N / B * B + d)) (N % B)
    have hc : Nat.count F N = N / B * L + Nat.count F (N / B) + R := by
      nth_rw 1 [← Nat.div_add_mod' N B]
      rw [Nat.count_add, hrec]
    have hNr : (N : ℝ) = (N / B : ℕ) * (B : ℝ) + (N % B : ℕ) := by
      exact_mod_cast (Nat.div_add_mod' N B).symm
    have he : e N = e (N / B) + ((R : ℝ) - δ * (N % B : ℕ)) := by
      dsimp [e]
      rw [hc]
      push_cast
      nlinarith [hδ]
    have hR : R ≤ N % B := Nat.count_le ..
    have hmod := Nat.mod_lt N (by omega : 0 < B)
    have hRr : (R : ℝ) ≤ N % B := by exact_mod_cast hR
    have hmodr : ((N % B : ℕ) : ℝ) < B := by exact_mod_cast hmod
    have hrem : |(R : ℝ) - δ * (N % B : ℕ)| ≤ B := by
      rw [abs_le]
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) R,
        Nat.cast_nonneg (α := ℝ) (N % B)]
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  have ht := recursive_error_tendsto B hB e B 1 (by norm_num) hstep
    (fun N => by simpa using hbound N)
  have hout : Tendsto (fun N : ℕ => (Nat.count F N : ℝ) / N) atTop (𝓝 δ) := by
    have hs := ht.add_const δ
    simp only [zero_add] at hs
    apply hs.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    dsimp [e]
    field_simp
    ring
  simpa only [δ, L, B, Nat.cast_mul, Nat.cast_add, pow_two] using hout

private theorem count_by_last_digit (F : ℕ → Prop) [DecidablePred F] (p N : ℕ) :
    Nat.count F (N * p) = ∑ r ∈ Finset.range p, Nat.count (fun u => F (u * p + r)) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.add_mul, Nat.one_mul, Nat.count_add, ih]
    simp only [Nat.count_succ, Finset.sum_add_distrib]
    congr 1
    rw [Nat.count_eq_card_filter_range, Finset.sum_boole]
    rfl

private theorem central_digit (α β : ℤ) (p : ℕ) (hp : p.Prime) (u d : ℕ) (hd : d < p) :
    (centralTrinomial α β (u * p + d) : ZMod p) =
      (centralTrinomial α β u : ZMod p) * (centralTrinomial α β d : ZMod p) := by
  have hdigits (n : ℕ) : (centralTrinomial α β n : ZMod p) =
      ((p.digits n).map (fun i => (centralTrinomial α β i : ZMod p))).prod := by
    have h := (constantTerm_linearLaurent_pow_digits α β α α β p n hp).2
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_list_prod, List.map_map] at h
    exact h
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp [centralTrinomial, AddMonoidAlgebra.one_def, -LaurentPolynomial.single_eq_C_mul_T]
  · rw [hdigits, show u * p + d = d + p * u by ring,
      Nat.digits_add p hp.one_lt d u hd (Or.inr hu.ne'), List.map_cons, List.prod_cons,
      ← hdigits, mul_comm]

private theorem pair_count_limit (p : ℕ) (hp : p.Prime) (f : ℕ → ZMod p)
    (hf : ∀ u d, d < p → f (u * p + d) = f u * f d)
    (hf0 : f 0 = 1) (hne : ∀ u, f u ≠ 0) (hsq : f (p - 1) ^ 2 = 1)
    (S T : ZMod p) :
    Tendsto (fun N : ℕ => (Nat.count (fun u => f u * S + f (u + 1) * T = 0) N : ℝ) / N)
      atTop (𝓝 (((p : ℝ) * Nat.count (fun m => f m * S + f (m + 1) * T = 0) (p - 1) +
        Nat.count (fun m => f m * S + f (p - 1) * f (m + 1) * T = 0) (p - 1)) /
        ((p : ℝ) ^ 2 - 1))) := by
  let : Fact p.Prime := ⟨hp⟩
  let τ := f (p - 1)
  let F (u : ℕ) := f u * S + f (u + 1) * T = 0
  let G (u : ℕ) := f u * S + τ * f (u + 1) * T = 0
  have hF (u m : ℕ) (hm : m < p - 1) : F (u * p + m) ↔ F m := by
    dsimp [F]
    rw [hf u m (by omega), show u * p + m + 1 = u * p + (m + 1) by omega,
      hf u (m + 1) (by omega)]
    rw [show f u * f m * S + f u * f (m + 1) * T =
      f u * (f m * S + f (m + 1) * T) by ring, mul_eq_zero]
    simp [hne u]
  have hG (u m : ℕ) (hm : m < p - 1) : G (u * p + m) ↔ G m := by
    dsimp [G]
    rw [hf u m (by omega), show u * p + m + 1 = u * p + (m + 1) by omega,
      hf u (m + 1) (by omega)]
    rw [show f u * f m * S + τ * (f u * f (m + 1)) * T =
      f u * (f m * S + τ * f (m + 1) * T) by ring, mul_eq_zero]
    simp [hne u]
  have hτ : τ * τ = 1 := by simpa only [pow_two] using hsq
  have hFc (u : ℕ) : F (u * p + (p - 1)) ↔ G u := by
    dsimp [F, G]
    rw [hf u (p - 1) (Nat.sub_lt hp.pos Nat.one_pos),
      show u * p + (p - 1) + 1 = (u + 1) * p + 0 by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_zero]
        have := hp.one_le
        omega,
      hf (u + 1) 0 hp.pos, hf0, mul_one]
    have he : f u * τ * S + f (u + 1) * T =
        τ * (f u * S + τ * f (u + 1) * T) := by
      calc _ = f u * τ * S + (τ * τ) * f (u + 1) * T := by rw [hτ]; ring
        _ = _ := by ring
    rw [he, mul_eq_zero]
    simp [τ, hne (p - 1)]
  have hGc (u : ℕ) : G (u * p + (p - 1)) ↔ F u := by
    dsimp [F, G]
    rw [hf u (p - 1) (Nat.sub_lt hp.pos Nat.one_pos),
      show u * p + (p - 1) + 1 = (u + 1) * p + 0 by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_zero]
        have := hp.one_le
        omega,
      hf (u + 1) 0 hp.pos, hf0, mul_one]
    rw [show f u * τ * S + τ * f (u + 1) * T =
      τ * (f u * S + f (u + 1) * T) by ring, mul_eq_zero]
    simp [τ, hne (p - 1)]
  exact two_state_count_limit p hp.one_lt F G F G hF hFc hG hGc

@[expose] public section

/-- **Zero density of shifted combinations of central trinomial coefficients.** Let $\alpha$ and
$\beta$ be integers with $\alpha \neq 0$, and write $a_r$ for the generalized central trinomial
coefficient with parameters $\alpha, \beta$, the constant term of
$(\alpha x^{-1} + \beta + \alpha x)^r$. Let $p$ be a prime, let $h < p$ be a natural number, let
$(c_i)_{i \ge 0}$ be a sequence of integers, and set $b_r = \sum_{i=0}^{h} c_i a_{r+i}$ for
$r \in \mathbb{N}$. Suppose that $a_r \not\equiv 0 \pmod p$ for every $r \in \mathbb{N}$. For
$p - h \le r \le p - 1$ put $C_r = \min(h, p - r - 1)$, $S_r = \sum_{i=0}^{C_r} c_i a_{r+i}$ and
$S'_r = \sum_{i=C_r+1}^{h} c_i a_{i-(p-r)}$. Let $N_0$ be the number of $r$ with $0 \le r < p - h$
and $b_r \equiv 0 \pmod p$, let $N_1$ be the number of pairs $(r, m)$ with $p - h \le r \le p - 1$
and $0 \le m \le p - 2$ such that $a_m S_r \equiv -a_{m+1} S'_r \pmod p$, and let $N_2$ be the
number of pairs $(r, m)$ in that range such that $a_m S_r \equiv -a_{p-1} a_{m+1} S'_r \pmod p$.
Then the set of $r \in \mathbb{N}$ with $b_r \equiv 0 \pmod p$ has natural density

$$\frac{N_0}{p} + \frac{N_1}{(p-1)(p+1)} + \frac{N_2}{(p-1)p(p+1)}.$$

No assumption $p > 2$ is made.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo
p*, INTEGERS 26 (2026), Article A22, Lemma 2. -/
public theorem symmetricConstantTerm_zero_density_formula
    (α β : ℤ) (hα : α ≠ 0) (c : ℕ → ℤ) (h p : ℕ)
    (hp : p.Prime) (hph : h < p)
    (hnonzero : ∀ r : ℕ, ¬(centralTrinomial α β r ≡ 0 [ZMOD p])) :
    let a := centralTrinomial α β
    let b := fun r : ℕ => ∑ i ∈ Finset.range (h + 1), c i * a (r + i)
    let boundary := (Finset.Icc (p - h) (p - 1)).product (Finset.range (p - 1))
    let firstPairs := boundary.filter (fun nm =>
      let r := nm.1
      let m := nm.2
      let C := min h (p - r - 1)
      a m * (∑ i ∈ Finset.range (C + 1), c i * a (r + i)) ≡
        -(a (m + 1) * (∑ i ∈ Finset.Icc (C + 1) h,
          c i * a (i - (p - r)))) [ZMOD p])
    let secondPairs := boundary.filter (fun nm =>
      let r := nm.1
      let m := nm.2
      let C := min h (p - r - 1)
      a m * (∑ i ∈ Finset.range (C + 1), c i * a (r + i)) ≡
        -(a (p - 1) * a (m + 1) *
          (∑ i ∈ Finset.Icc (C + 1) h, c i * a (i - (p - r)))) [ZMOD p])
    ({r | b r ≡ 0 [ZMOD p]} : Set ℕ).HasDensity
      ((((Finset.range (p - h)).filter (fun r => b r ≡ 0 [ZMOD p])).card : ℝ) /
          (p : ℝ) +
        (firstPairs.card : ℝ) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
        (secondPairs.card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)))
    := by
  intro a b boundary firstPairs secondPairs
  by_cases hzero : α = 0
  · exact (hα hzero).elim
  let : Fact p.Prime := ⟨hp⟩
  let f (n : ℕ) : ZMod p := a n
  let B (n : ℕ) : ZMod p := b n
  let C (r : ℕ) := min h (p - r - 1)
  let S (r : ℕ) : ZMod p := ∑ i ∈ Finset.range (C r + 1), (c i : ZMod p) * f (r + i)
  let T (r : ℕ) : ZMod p := ∑ i ∈ Finset.Icc (C r + 1) h,
    (c i : ZMod p) * f (i - (p - r))
  let D (r m : ℕ) := f m * S r + f (m + 1) * T r = 0
  let E (r m : ℕ) := f m * S r + f (p - 1) * f (m + 1) * T r = 0
  let δ (r : ℕ) : ℝ := if r < p - h then (if B r = 0 then 1 else 0) else
    ((p : ℝ) * Nat.count (D r) (p - 1) + Nat.count (E r) (p - 1)) /
      ((p : ℝ) ^ 2 - 1)
  have hf (u d : ℕ) (hd : d < p) : f (u * p + d) = f u * f d :=
    central_digit α β p hp u d hd
  have hf0 : f 0 = 1 := by
    simp [f, a, centralTrinomial, AddMonoidAlgebra.one_def, -single_eq_C_mul_T]
  have hne (u : ℕ) : f u ≠ 0 := by
    simpa only [f, a, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using hnonzero u
  have hsq : f (p - 1) ^ 2 = 1 := by
    have hs := square_of_nonzero α β p hp (hnonzero (p - 1))
    simpa only [f, a, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one] using hs
  have hB (n : ℕ) : B n = ∑ i ∈ Finset.range (h + 1), (c i : ZMod p) * f (n + i) := by
    dsimp [B, b, f]
    push_cast
    rfl
  have hsmall (u r : ℕ) (hr : r < p - h) : B (u * p + r) = f u * B r := by
    rw [hB, hB, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show u * p + r + i = u * p + (r + i) by omega, hf u (r + i) (by omega)]
    ring
  have hboundary (u r : ℕ) (hr : p - h ≤ r) (hrp : r < p) :
      B (u * p + r) = f u * S r + f (u + 1) * T r := by
    have hC : C r + 1 = p - r := by dsimp [C]; omega
    rw [hB]
    rw [← Finset.sum_range_add_sum_Ico (fun i => (c i : ZMod p) * f (u * p + r + i))
      (show C r + 1 ≤ h + 1 by dsimp [C]; omega), Finset.Ico_add_one_right_eq_Icc]
    dsimp only [S, T]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show u * p + r + i = u * p + (r + i) by omega, hf u (r + i) (by omega)]
      ring
    · apply Finset.sum_congr rfl
      intro i hi
      have ⟨hi0, hi1⟩ := Finset.mem_Icc.mp hi
      rw [hC] at hi0
      have he : u * p + r + i = (u + 1) * p + (i - (p - r)) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [he, hf (u + 1) (i - (p - r)) (by omega)]
      ring
  have hlim (r : ℕ) (hr : r ∈ Finset.range p) :
      Tendsto (fun N : ℕ => (Nat.count (fun u => B (u * p + r) = 0) N : ℝ) / N)
        atTop (𝓝 (δ r)) := by
    have hrp := Finset.mem_range.mp hr
    by_cases hs : r < p - h
    · have he : (fun u => B (u * p + r) = 0) = (fun _ => B r = 0) := by
        funext u
        apply propext
        rw [hsmall u r hs, mul_eq_zero]
        simp [hne u]
      simp only [he]
      dsimp [δ]
      rw [ite_eq_left hs]
      by_cases hz : B r = 0
      · simp only [hz, ite_true, Nat.count_true]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop 1] with N hN
        exact (div_self (by exact_mod_cast (by omega : N ≠ 0))).symm
      · simpa only [hz, ite_false, Nat.count_false, Nat.cast_zero, zero_div] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have he : (fun u => B (u * p + r) = 0) =
          (fun u => f u * S r + f (u + 1) * T r = 0) := by
        funext u
        rw [hboundary u r (by omega) hrp]
      simp only [he]
      simpa only [δ, hs, ite_false, D, E] using
        pair_count_limit p hp f hf hf0 hne hsq (S r) (T r)
  have hblock : Tendsto (fun N : ℕ => (Nat.count (fun n => B n = 0) (N * p) : ℝ) /
      (N * p : ℕ)) atTop (𝓝 ((∑ r ∈ Finset.range p, δ r) / p)) := by
    have ht := (tendsto_finsetSum (Finset.range p) hlim).div_const (p : ℝ)
    convert ht using 1
    funext N
    rw [count_by_last_digit, Nat.cast_sum]
    simp only [Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul, mul_inv_rev]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Nat.mul_comm]
    ring
  have hall : Tendsto (fun N : ℕ => (Nat.count (fun n => B n = 0) N : ℝ) / N)
      atTop (𝓝 ((∑ r ∈ Finset.range p, δ r) / p)) := by
    apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div
    · intro i j hij
      change (Nat.count (fun n => B n = 0) i : ℝ) ≤ Nat.count (fun n => B n = 0) j
      exact_mod_cast (Nat.count_monotone (fun n => B n = 0)) hij
    · intro t ht
      refine ⟨fun n => n * p, ?_, ?_, hblock⟩
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - 1))
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
        have htr : 0 < t - 1 := by linarith
        have he := (div_lt_iff₀ htr).mp hN
        push_cast
        have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
        have he' : 1 ≤ (t - 1) * (N : ℝ) := by simpa only [mul_comm] using he.le
        have hn1 : 1 ≤ (t - 1) * (n : ℝ) :=
          he'.trans (mul_le_mul_of_nonneg_left hnr htr.le)
        have hm := mul_le_mul_of_nonneg_right hn1 hpr.le
        nlinarith
      · rw [tendsto_atTop]
        intro N
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnp : n ≤ n * p := Nat.le_mul_of_pos_right _ hp.pos
        omega
  have hcard : (∑ r ∈ Finset.range p, δ r) / p =
      ((((Finset.range (p - h)).filter (fun r => b r ≡ 0 [ZMOD p])).card : ℝ) / p +
        (firstPairs.card : ℝ) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
        (secondPairs.card : ℝ) / (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ))) := by
    have hfirst : firstPairs = boundary.filter (fun nm => D nm.1 nm.2) := by
      ext nm
      simp only [firstPairs, Finset.mem_filter]
      apply and_congr_right
      intro _
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      change f nm.2 * S nm.1 = -(f (nm.2 + 1) * T nm.1) ↔ D nm.1 nm.2
      exact eq_neg_iff_add_eq_zero
    have hsecond : secondPairs = boundary.filter (fun nm => E nm.1 nm.2) := by
      ext nm
      simp only [secondPairs, Finset.mem_filter]
      apply and_congr_right
      intro _
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      change f nm.2 * S nm.1 = -(f (p - 1) * f (nm.2 + 1) * T nm.1) ↔ E nm.1 nm.2
      exact eq_neg_iff_add_eq_zero
    have hc₁ : (firstPairs.card : ℝ) = ∑ r ∈ Finset.Icc (p - h) (p - 1),
        (Nat.count (D r) (p - 1) : ℝ) := by
      rw [hfirst, ← Finset.sum_boole]
      dsimp only [boundary]
      rw [Finset.product_eq_sprod,
        Finset.sum_product (Finset.Icc (p - h) (p - 1)) (Finset.range (p - 1))
          (fun nm : ℕ × ℕ => if D nm.1 nm.2 then (1 : ℝ) else 0)]
      apply Finset.sum_congr rfl
      intro r _
      rw [Nat.count_eq_card_filter_range, ← Finset.sum_boole]
    have hc₂ : (secondPairs.card : ℝ) = ∑ r ∈ Finset.Icc (p - h) (p - 1),
        (Nat.count (E r) (p - 1) : ℝ) := by
      rw [hsecond, ← Finset.sum_boole]
      dsimp only [boundary]
      rw [Finset.product_eq_sprod,
        Finset.sum_product (Finset.Icc (p - h) (p - 1)) (Finset.range (p - 1))
          (fun nm : ℕ × ℕ => if E nm.1 nm.2 then (1 : ℝ) else 0)]
      apply Finset.sum_congr rfl
      intro r _
      rw [Nat.count_eq_card_filter_range, ← Finset.sum_boole]
    have hc₀ : (((Finset.range (p - h)).filter (fun r => b r ≡ 0 [ZMOD p])).card : ℝ) =
        ∑ r ∈ Finset.range (p - h), if B r = 0 then 1 else 0 := by
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro r _
      simp only [B, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
    have hlow : (∑ r ∈ Finset.range (p - h), δ r) =
        ∑ r ∈ Finset.range (p - h), if B r = 0 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [δ, Finset.mem_range.mp hr, ite_true]
    have hhigh : (∑ r ∈ Finset.Icc (p - h) (p - 1), δ r) =
        ((p : ℝ) * firstPairs.card + secondPairs.card) / ((p : ℝ) ^ 2 - 1) := by
      calc
        _ = ∑ r ∈ Finset.Icc (p - h) (p - 1),
            ((p : ℝ) * Nat.count (D r) (p - 1) + Nat.count (E r) (p - 1)) /
              ((p : ℝ) ^ 2 - 1) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hnr : ¬r < p - h := not_lt.mpr (Finset.mem_Icc.mp hr).1
          simp only [δ, hnr, ite_false]
        _ = _ := by
          rw [hc₁, hc₂]
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul (Finset.Icc (p - h) (p - 1))
            (fun r => (p : ℝ) * Nat.count (D r) (p - 1) + Nat.count (E r) (p - 1))]
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hi : Finset.Ico (p - h) p = Finset.Icc (p - h) (p - 1) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      have := hp.pos
      omega
    rw [← Finset.sum_range_add_sum_Ico δ (Nat.sub_le p h), hi, hlow, hhigh, ← hc₀]
    have hden : (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) = (p : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub hp.one_le]
      push_cast
      ring
    have hden₂ : (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)) =
        (p : ℝ) * ((p : ℝ) ^ 2 - 1) := by
      rw [Nat.cast_sub hp.one_le]
      push_cast
      ring
    have hpr : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [hden, hden₂]
    field_simp
    ring
  rw [hcard] at hall
  rw [Set.hasDensity_nat_iff]
  convert hall using 1
  funext N
  have hc : (({r | b r ≡ 0 [ZMOD p]} : Set ℕ) ∩ Set.Iio N).ncard =
      Nat.count (fun n => B n = 0) N := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range, B, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
    tauto
  rw [hc]

end

end MetaMathlibExt
