/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Polynomial.Roots
import MathlibExt.Order.IncidenceAlgebra.PhilipHall

/-!
# The zeta polynomial of a finite poset

Grouping multichains by their endpoints identifies their count with a sum of entries of a
convolution power of the incidence zeta function. Expanding this power in the strict-order
indicator gives the binomial-basis formula in terms of strict chains.

## Reference

R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[§3.12, Proposition 3.12.1, p. 333](https://math.mit.edu/~rstan/ec/ec1.pdf#page=333).
-/

@[expose] public section

open Finset Polynomial IncidenceAlgebra
open MathlibExt.Order.IncidenceAlgebra.PhilipHall

namespace MathlibExt.Combinatorics.Poset

variable (P : Type*) [PartialOrder P] [Fintype P]

/-- **Zeta polynomial in the binomial basis.** For a finite poset $P$, write $b_{i+2}$ for the
number of strict chains $t_0<\cdots<t_i$ in $P$. Its zeta polynomial is
$Z(P,X)=\sum_{0\le i<|P|} b_{i+2}\binom{X-2}{i}$.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 3.12.1(a),
equation (3.51), p. 333. -/
noncomputable def zetaPolynomial : ℚ[X] :=
  ∑ i ∈ range (Fintype.card P),
    C (Nat.card {f : Fin (i + 1) → P // StrictMono f} : ℚ) * Ring.choose (X - 2) i

variable {P}

open Classical in
private noncomputable def fiber {i : ℕ} (p : (Fin (i + 1) → P) → Prop) (a b : P) :=
  univ.filter fun f => p f ∧ f 0 = a ∧ f (Fin.last i) = b

omit [PartialOrder P] in
private lemma card_by_ends {i : ℕ} (p : (Fin (i + 1) → P) → Prop) :
    Nat.card {f // p f} = ∑ a : P, ∑ b : P, (fiber p a b).card := by
  classical
  have h := card_eq_sum_card_fiberwise (s := univ.filter p) (t := univ)
    (f := fun f => (f 0, f (Fin.last i))) (fun _ _ => mem_univ _)
  rw [← Fintype.card_eq_nat_card, Fintype.card_subtype, h, Fintype.sum_prod_type]
  simp only [fiber, filter_filter, Prod.mk.injEq]

variable [LocallyFiniteOrder P]

private lemma card_strict_fiber (a b : P) (i : ℕ) :
    (fiber (i := i) StrictMono a b).card = chainCount a b i := by
  classical
  congr 1
  ext f
  simp [fiber, mem_chainsBetween]

-- As in Philip Hall’s strict-chain recurrence, remove the last entry and remember its
-- predecessor. For weak chains that predecessor may equal the endpoint.
private lemma weak_succ (a b : P) (i : ℕ) :
    (fiber (i := i + 1) Monotone a b).card =
      ∑ c ∈ Icc a b, (fiber (i := i) Monotone a c).card := by
  classical
  rw [← card_sigma]
  apply card_nbij' (fun f => ⟨f (Fin.last i).castSucc, Fin.init f⟩)
    (fun v => Fin.snoc v.2 b)
  · intro f hf
    simp only [fiber, mem_coe, mem_filter_univ] at hf
    obtain ⟨hm, h0, hl⟩ := hf
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, fiber, mem_filter_univ]
    refine ⟨⟨h0 ▸ hm (Fin.zero_le _), hl ▸ hm (Fin.le_last _)⟩, ?_, ?_, rfl⟩
    · exact fun _ _ h => hm (Fin.castSucc_le_castSucc_iff.mpr h)
    · exact h0
  · rintro ⟨c, g⟩ hg
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, fiber, mem_filter_univ] at hg
    obtain ⟨⟨-, hcb⟩, hm, h0, hl⟩ := hg
    simp only [mem_coe, fiber, mem_filter_univ]
    refine ⟨Fin.monotone_iff_le_succ.mpr ?_, ?_, by simp⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa [hl] using hcb
      | cast j => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hm j.castSucc_le_succ
    · change Fin.snoc (α := fun _ => P) g b (Fin.castSucc 0) = a
      simpa using h0
  · intro f hf
    simp only [fiber, mem_coe, mem_filter_univ] at hf
    exact hf.2.2 ▸ Fin.snoc_init_self f
  · rintro ⟨c, g⟩ hg
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, fiber, mem_filter_univ] at hg
    simp [hg.2.2.2, Fin.init_snoc]

variable [DecidableEq P] [DecidableLE P]

private lemma weak_eq_zeta_pow (a b : P) (m : ℕ) :
    ((fiber (i := m) Monotone a b).card : ℚ) = (zeta ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  induction m generalizing b with
  | zero =>
    have h : fiber (i := 0) Monotone a b = fiber (i := 0) StrictMono a b := by
      classical
      ext f
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      simp [fiber, Subsingleton.monotone f, Subsingleton.strictMono f]
    rw [h, card_strict_fiber, chainCount_zero, pow_zero, IncidenceAlgebra.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [weak_succ, Nat.cast_sum, pow_succ, IncidenceAlgebra.mul_apply]
    exact sum_congr rfl fun c hc => by rw [ih, zeta_of_le (mem_Icc.mp hc).2, mul_one]

omit [Fintype P] in
private lemma strict_eq_pow (a b : P) (i : ℕ) :
    (chainCount a b i : ℚ) = ((zeta ℚ - 1 : IncidenceAlgebra ℚ P) ^ i) a b := by
  induction i generalizing b with
  | zero => simp [chainCount_zero, apply_ite]
  | succ i ih =>
    rw [chainCount_succ, Nat.cast_sum, pow_succ, IncidenceAlgebra.mul_apply]
    by_cases hab : a ≤ b
    · rw [Icc_eq_cons_Ico hab, sum_cons]
      simp only [IncidenceAlgebra.sub_apply, zeta_of_le le_rfl, IncidenceAlgebra.one_apply,
        ite_true, sub_self, mul_zero, zero_add]
      exact sum_congr rfl fun c hc => by
        have hcb := (mem_Ico.mp hc).2
        rw [ih, zeta_of_le hcb.le, ite_eq_right hcb.ne, sub_zero, mul_one]
    · simp [Icc_eq_empty hab, Ico_eq_empty (fun h => hab h.le)]

private noncomputable def intervalPoly (a b : P) : ℚ[X] :=
  ∑ i ∈ range (Fintype.card P), C (chainCount a b i : ℚ) * Ring.choose X i

private lemma eval_choose (x : ℚ) (p : ℚ[X]) (i : ℕ) :
    (Ring.choose p i).eval x = Ring.choose (p.eval x) i := Ring.map_choose (evalRingHom x) p i

private lemma intervalPoly_nat (a b : P) (m : ℕ) :
    (intervalPoly a b).eval (m : ℚ) = (zeta ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  let s : IncidenceAlgebra ℚ P := zeta ℚ - 1
  have h := (Commute.one_right s).add_pow m
  rw [show s + 1 = zeta ℚ by simp [s]] at h
  simp only [one_pow, mul_one, ← nsmul_eq_mul'] at h
  let e : IncidenceAlgebra ℚ P →+ ℚ := ⟨⟨fun f => f a b, rfl⟩, fun _ _ => rfl⟩
  change _ = e (zeta ℚ ^ m)
  rw [h, map_sum]
  simp_rw [map_nsmul]
  simp only [intervalPoly, eval_finsetSum, eval_mul, eval_C, eval_choose, eval_X,
    Ring.choose_natCast, nsmul_eq_mul]
  apply sum_congr_of_eq_on_inter
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi), Nat.cast_zero, mul_zero]
  · intro i _ hi
    have hi' : (Icc a b).card ≤ i := (card_le_univ _).trans (by simpa using hi)
    change _ * ((zeta ℚ - 1 : IncidenceAlgebra ℚ P) ^ i) a b = 0
    rw [← strict_eq_pow, chainCount_eq_zero_of_card_le hi', Nat.cast_zero, mul_zero]
  · intro i _ _
    rw [mul_comm]
    exact congrArg (_ * ·) (strict_eq_pow a b i)

omit [DecidableEq P] [DecidableLE P] in
private lemma eval_eq_sum_intervals (x : ℚ) :
    (zetaPolynomial P).eval x = ∑ a : P, ∑ b : P, (intervalPoly a b).eval (x - 2) := by
  classical
  simp only [zetaPolynomial, intervalPoly, eval_finsetSum, eval_mul, eval_C, eval_choose, eval_X,
    eval_sub, eval_ofNat, card_by_ends, card_strict_fiber, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

omit [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P] in
variable (P) in
/-- **Multichains counted by the zeta polynomial.** If $P$ is a finite poset and $m\ge 0$, then
$Z(P,m+2)$ counts the multichains $t_0\le\cdots\le t_m$ in $P$.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., §3.12, definition preceding
Proposition 3.12.1 and part (a), p. 333. -/
theorem zetaPolynomial_eval_nat_add_two (m : ℕ) :
    (zetaPolynomial P).eval ((m : ℚ) + 2) = Nat.card {f : Fin (m + 1) → P // Monotone f} := by
  classical
  let : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  rw [eval_eq_sum_intervals, add_sub_cancel_right, card_by_ends]
  simp only [Nat.cast_sum, weak_eq_zeta_pow, intervalPoly_nat]

omit [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P] in
variable (P) in
/-- **Multichain count from strict-chain counts.** For $m\ge 0$, the number of multichains
$t_0\le\cdots\le t_m$ of a finite poset $P$ is $\sum_{i=0}^{|P|-1}b_{i+2}\binom{m}{i}$,
where $b_{i+2}$ counts the strict chains $t_0<\cdots<t_i$.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 3.12.1(a),
equation (3.51), p. 333. -/
theorem card_multichains_eq_sum_choose (m : ℕ) :
    Nat.card {f : Fin (m + 1) → P // Monotone f} = ∑ i ∈ range (Fintype.card P),
      Nat.card {f : Fin (i + 1) → P // StrictMono f} * m.choose i := by
  have h := (zetaPolynomial_eval_nat_add_two P m).symm
  simp only [zetaPolynomial, eval_finsetSum, eval_mul, eval_C, eval_choose, eval_sub, eval_X,
    eval_ofNat, add_sub_cancel_right, Ring.choose_natCast] at h
  exact_mod_cast h

variable [BoundedOrder P]

omit [DecidableEq P] in
private lemma sum_entries (f : IncidenceAlgebra ℚ P) :
    ∑ a, ∑ b, f a b = (zeta ℚ * (f * zeta ℚ) : IncidenceAlgebra ℚ P) (⊥ : P) ⊤ := by
  rw [IncidenceAlgebra.mul_apply, Icc_bot_top]
  refine sum_congr rfl fun a _ => ?_
  rw [zeta_of_le bot_le, one_mul, IncidenceAlgebra.mul_apply]
  symm
  calc
    ∑ b ∈ Icc a ⊤, f a b * zeta ℚ b ⊤ = ∑ b ∈ Icc a ⊤, f a b := by simp [zeta_of_le le_top]
    _ = ∑ b, f a b := sum_subset (subset_univ _) fun b _ hb =>
      apply_eq_zero_of_not_le (by simpa using hb) f

private lemma eq_of_eval_nat_add {p q : ℚ[X]} (d : ℚ)
    (h : ∀ m : ℕ, p.eval ((m : ℚ) + d) = q.eval ((m : ℚ) + d)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun m : ℕ => (m : ℚ) + d) := fun _ _ he =>
    Nat.cast_injective (add_right_cancel he)
  exact (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr h)

omit [DecidableLE P] [DecidableEq P] in
private lemma bounded_eq_interval : zetaPolynomial P = intervalPoly (⊥ : P) ⊤ := by
  classical
  apply eq_of_eval_nat_add 2
  intro m
  rw [eval_eq_sum_intervals, add_sub_cancel_right]
  simp_rw [intervalPoly_nat]
  rw [sum_entries]
  rw [show (m : ℚ) + 2 = ((m + 2 : ℕ) : ℚ) by push_cast; rfl, intervalPoly_nat]
  rw [← pow_succ, ← pow_succ']

/-- **Nonnegative powers of the incidence zeta function.** For a finite poset $P$ with a least
and a greatest element and every $m\ge 0$, $Z(P,m)=(\zeta_P^m)(\hat 0,\hat 1)$, where the
power is taken in the incidence algebra.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 3.12.1(c), p. 333. -/
theorem zetaPolynomial_eval_natCast_eq_zeta_pow (m : ℕ) :
    (zetaPolynomial P).eval (m : ℚ) = (zeta ℚ ^ m : IncidenceAlgebra ℚ P) ⊥ ⊤ := by
  rw [bounded_eq_interval, intervalPoly_nat]

omit [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P] in
variable (P) in
/-- **Endpoint multichains counted by the zeta polynomial.** For a finite poset $P$ with a least
and a greatest element and every $m\ge 0$, $Z(P,m)$ counts the multichains
$\hat 0=t_0\le t_1\le\cdots\le t_m=\hat 1$.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 3.12.1(c) and its
proof, p. 333. -/
theorem zetaPolynomial_eval_natCast_eq_card (m : ℕ) :
    (zetaPolynomial P).eval (m : ℚ) =
      Nat.card {f : Fin (m + 1) → P // Monotone f ∧ f 0 = ⊥ ∧ f (Fin.last m) = ⊤} := by
  classical
  let : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  rw [zetaPolynomial_eval_natCast_eq_zeta_pow, ← weak_eq_zeta_pow, ← Fintype.card_eq_nat_card,
    Fintype.card_subtype]
  congr 2
  ext f
  simp [fiber]

-- Polynomial continuation of the convolution identity ζⁿ⁺¹ * μ = ζⁿ. Evaluating at
-- negative arguments lets us move downwards using only ordinary powers of the Möbius function.
omit [BoundedOrder P] [DecidableLE P] in
private lemma intervalPoly_sub_one (a b : P) :
    (intervalPoly a b).comp (X - 1) = ∑ c ∈ Icc a b, intervalPoly a c * C (mu ℚ c b) := by
  classical
  apply eq_of_eval_nat_add 1
  intro m
  simp only [eval_comp, eval_sub, eval_X, eval_one, add_sub_cancel_right, eval_finsetSum,
    eval_mul, eval_C, intervalPoly_nat]
  rw [← Nat.cast_succ]
  simp_rw [intervalPoly_nat]
  rw [← IncidenceAlgebra.mul_apply, pow_succ, mul_assoc, zeta_mul_mu, mul_one]

omit [BoundedOrder P] [DecidableLE P] in
private lemma intervalPoly_neg_nat (a b : P) (m : ℕ) :
    (intervalPoly a b).eval (-(m : ℚ)) = (mu ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  classical
  induction m generalizing b with
  | zero => simpa using intervalPoly_nat a b 0
  | succ m ih =>
    have h := congrArg (eval (-(m : ℚ))) (intervalPoly_sub_one a b)
    simp only [eval_comp, eval_sub, eval_X, eval_one, eval_finsetSum, eval_mul, eval_C, ih] at h
    simpa only [pow_succ, IncidenceAlgebra.mul_apply, Nat.cast_succ, neg_add_rev, sub_eq_add_neg,
      add_comm (-1 : ℚ)] using h

/-- **Zeta-polynomial values at nonpositive integers.** Let $P$ be a finite poset with a least
and a greatest element, and let $\mu_P$ be its Möbius function. For every nonnegative integer
$m$, $Z(P,-m)=(\mu_P^m)(\hat 0,\hat 1)$, where the power is taken in the incidence algebra.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 3.12.1(c), p. 333. -/
theorem zetaPolynomial_eval_neg_natCast (P : Type*) [PartialOrder P] [Fintype P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] (m : ℕ) :
    (zetaPolynomial P).eval (-(m : ℚ)) = (mu ℚ ^ m : IncidenceAlgebra ℚ P) ⊥ ⊤ := by
  classical
  rw [bounded_eq_interval, intervalPoly_neg_nat]

/-- **Möbius number as a zeta-polynomial value.** For a finite poset $P$ with a least and a
greatest element, $Z(P,-1)=\mu_P(\hat 0,\hat 1)$.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 3.12.1(c), p. 333. -/
theorem zetaPolynomial_eval_neg_one (P : Type*) [PartialOrder P] [Fintype P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] :
    (zetaPolynomial P).eval (-1) = mu ℚ (⊥ : P) ⊤ := by
  simpa using zetaPolynomial_eval_neg_natCast P 1

end MathlibExt.Combinatorics.Poset
