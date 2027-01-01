/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Binomial congruences and Ducci sequences

For prime `p` and positive `k`, Pascal's identity gives the alternating residues of row `p ^ k - 1`
in `choose_prime_pow_sub_one_mod`. Substituting `X ^ (p ^ (k - 1))` for `X` in `(X + 1) ^ (p - 1)`
gives `(X + 1) ^ (p ^ k - p ^ (k - 1))` in characteristic `p`. Its coefficients give the binomial
congruence of Lewis and Tefft for Ducci sequences. For even length, `ducci_pred_iff` characterizes
the image of the Ducci map by the vanishing of the alternating coordinate sum.

If `n = p ^ k * n₁` is even and `m = p * m₁`, where `p` is prime, `k ≥ 1`,
`n₁` and `m₁` are coprime, and `p` divides neither `n₁` nor `m₁`, then the basic
tuple first reaches a cycle after `p ^ k` steps. The proof uses the factorization
of `X ^ n - 1` at `X = -1` over the two Chinese remainder factors of `ZMod m`.

## References

* Mark L. Lewis and Shannon M. Tefft, *The Maximum Length for Ducci Sequences on
  ℤₘⁿ when n Is Even*,
  [INTEGERS 26 (2026), Article A17](https://math.colgate.edu/~integers/aa17/aa17.pdf),
  Theorem 1(2) (p. 2, proof beginning on p. 11), Theorem 1(4) (p. 2, proof on p. 19),
  and Theorem 2 and Lemmas 1–2.
* F. Breuer, *Ducci Sequences over Abelian groups*, Communications in Algebra 27(12) (1999),
  pp. 5999–6013, Lemma 1, which identifies the basic tuple as a maximizer of the length.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DucciWanted

/-- **Ducci coefficients.** For natural numbers $n$, $r$ and $s$, the Ducci coefficient is
$a_{r,s} = \sum_{0 \le j \le r,\ j \equiv s - 1 \ (\mathrm{mod}\ n)} \binom{r}{j}$, where $s - 1$
is read as $0$ when $s = 0$ and congruence modulo $0$ is equality.

For $1 \le s \le n$, $a_{r,s}$ is the coefficient of $x_s$ in the first entry of $D^r(x)$, where
the Ducci map $D$ on $\mathbb{Z}_m^n$ sends $(x_1, \dots, x_n)$ to
$(x_1 + x_2, x_2 + x_3, \dots, x_n + x_1)$. -/
def ducciCoeff (n r s : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (r + 1)).filter
    (fun j => j % n = (s - 1) % n), Nat.choose r j

/- The defining binomial sum for a Ducci coefficient. -/
theorem ducciCoeff_eq_sum (n r s : ℕ) :
    ducciCoeff n r s = ∑ j ∈ (Finset.range (r + 1)).filter
      (fun j => j % n = (s - 1) % n), Nat.choose r j := rfl

/-- **Binomial coefficients $\binom{p^k - 1}{j}$ modulo $p$.** Let $p$ be a prime, let $k \ge 1$,
and let $j$ be an integer with $0 \le j \le p^k - 1$. Then
$\binom{p^k - 1}{j} \equiv (-1)^j \pmod{p}$.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
Lemma 1. -/
theorem choose_prime_pow_sub_one_mod (p k j : ℕ)
    (hp : p.Prime) (hk : 1 ≤ k) (hj : j ≤ p ^ k - 1) :
    ((Nat.choose (p ^ k - 1) j : ℤ) : ZMod p) = (-1) ^ j := by
  rw [Int.cast_natCast]
  have hpos : 1 ≤ p ^ k := hp.one_le.trans (Nat.le_self_pow (Nat.ne_of_gt hk) p)
  induction j with
  | zero => simp
  | succ j ih =>
    have hzero := (ZMod.natCast_eq_zero_iff _ p).2
      (hp.dvd_choose_pow j.succ_ne_zero (by omega : j.succ ≠ p ^ k))
    have hpascal := Nat.choose_succ_succ (p ^ k - 1) j
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at hpascal
    rw [hpascal, Nat.cast_add, ih (Nat.le_of_succ_le hj)] at hzero
    simpa [pow_succ] using eq_neg_of_add_eq_zero_right hzero

open Polynomial in
/-- **Binomial coefficients $\binom{p^k - p^{k-1}}{j}$ modulo $p$.** Let $p$ be a prime,
let $k \ge 2$, and let $j$ be an integer with $0 \le j \le p^k - p^{k-1}$. If $j = c\,p^{k-1}$
for an integer $c$, then $\binom{p^k - p^{k-1}}{j} \equiv (-1)^c \pmod{p}$; otherwise
$\binom{p^k - p^{k-1}}{j} \equiv 0 \pmod{p}$.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
Lemma 2. The source assumes an odd prime $p$; the case $p = 2$ is derived here. -/
theorem choose_prime_pow_sub_mod (p k j : ℕ)
    (hp : p.Prime) (hk : 2 ≤ k)
    (hj : j ≤ p ^ k - p ^ (k - 1)) :
    ((Nat.choose (p ^ k - p ^ (k - 1)) j : ℤ) : ZMod p) =
      if j % p ^ (k - 1) = 0 then (-1) ^ (j / p ^ (k - 1))
      else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let q := p ^ (k - 1)
  have hq : 0 < q := pow_pos hp.pos _
  have htop : p ^ k - q = q * (p - 1) := by
    dsimp [q]
    rw [Nat.mul_sub, Nat.mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hc : j / q ≤ p - 1 := calc
    j / q ≤ q * (p - 1) / q := Nat.div_le_div_right (htop ▸ hj)
    _ = p - 1 := Nat.mul_div_cancel_left _ hq
  have hcoeff := choose_prime_pow_sub_one_mod p 1 (j / q) hp le_rfl (by simpa using hc)
  simp only [pow_one, Int.cast_natCast] at hcoeff
  have hexpand : (X + 1 : (ZMod p)[X]) ^ (q * (p - 1)) =
      expand (ZMod p) q ((X + 1) ^ (p - 1)) := by
    simp [q, pow_mul, add_pow_char_pow]
  change ((Nat.choose (p ^ k - q) j : ℤ) : ZMod p) =
    if j % q = 0 then (-1) ^ (j / q) else 0
  rw [Int.cast_natCast, htop, ← coeff_X_add_one_pow, hexpand, coeff_expand hq,
    coeff_X_add_one_pow, hcoeff]
  simp only [Nat.dvd_iff_mod_eq_zero]

/-- The Ducci map on `ℤ_m^n`:
`D(x)_i = x_i + x_{i+1}`, indices cyclic.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Section 1. -/
def ducciMap (m n : ℕ) [NeZero n] (x : Fin n → ZMod m) : Fin n → ZMod m :=
  fun i => x i + x (i + 1)

/- Coordinate formula for the Ducci map. -/
theorem ducciMap_apply (m n : ℕ) [NeZero n] (x : Fin n → ZMod m) (i : Fin n) :
    ducciMap m n x i = x i + x (i + 1) := rfl

open Fin.NatCast in
/-- **Ducci predecessor criterion for even length.** Let $m \ge 0$ be an integer, let $n \ge 2$ be
even, and write $\mathbb{Z}_m = \mathbb{Z}/m\mathbb{Z}$ (so $\mathbb{Z}_0 = \mathbb{Z}$). A tuple
$x = (x_1, \dots, x_n) \in \mathbb{Z}_m^n$ has a Ducci predecessor, that is, a tuple
$y \in \mathbb{Z}_m^n$ with $y_i + y_{i+1} = x_i$ for all $i$ (indices taken cyclically, so
$y_{n+1} = y_1$), if and only if $x_1 - x_2 + x_3 - \cdots + x_{n-1} - x_n = 0$ in $\mathbb{Z}_m$.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
Theorem 2. -/
theorem ducci_pred_iff (m n : ℕ) [NeZero n]
    (hn : Even n) (x : Fin n → ZMod m) :
    (∃ y : Fin n → ZMod m, ∀ i : Fin n, y i + y (i + 1) = x i) ↔
      ∑ i : Fin n, (-1 : ZMod m) ^ i.val * x i = 0 := by
  -- The alternating sum telescopes to the difference of the endpoint values.
  have telescope (y : ℕ → ZMod m) (step : ∀ k : ℕ, y k + y (k + 1) = x k) :
      ∑ i : Fin n, (-1 : ZMod m) ^ i.val * x i = y 0 - y n := by
    calc
      _ = ∑ k ∈ Finset.range n, (-1 : ZMod m) ^ k * x k := by
        simpa using Fin.sum_univ_eq_sum_range (fun k : ℕ => (-1 : ZMod m) ^ k * x k) n
      _ = ∑ k ∈ Finset.range n, ((-1 : ZMod m) ^ k * y k - (-1) ^ (k + 1) * y (k + 1)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← step k]
        simp [mul_add, pow_succ]
      _ = y 0 - y n := by
        simpa [hn.neg_one_pow] using Finset.sum_range_sub' (fun k => (-1 : ZMod m) ^ k * y k) n
  constructor
  · rintro ⟨y, hy⟩
    simpa using telescope (fun k => y k) (fun k => by simpa using hy k)
  · intro h
    let y : ℕ → ZMod m := Nat.rec 0 (fun k previous => x k - previous)
    have step (k : ℕ) : y k + y (k + 1) = x k := by
      change y k + (x k - y k) = x k
      exact add_sub_cancel _ _
    have close : y 0 = y n := sub_eq_zero.mp ((telescope y step).symm.trans h)
    refine ⟨fun i => y i.val, fun i => ?_⟩
    have next : y (i + 1).val = y (i.val + 1) := by
      rcases Nat.lt_or_eq_of_le i.isLt with hi | hi
      · rw [Fin.val_add_one_of_lt' hi]
      · have wrap : i + 1 = 0 := by
          simpa using congrArg (fun k : ℕ => (k : Fin n)) hi
        rw [wrap, Fin.val_zero, show i.val + 1 = n from hi]
        exact close
    simpa only [next, Fin.cast_val_eq_self] using step i.val

/-- The basic tuple `(0, …, 0, 1) ∈ ℤ_m^n`.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Section 1 (basic Ducci sequence). -/
def ducciBasic (m n : ℕ) [NeZero n] : Fin n → ZMod m :=
  fun i => if i.val = n - 1 then 1 else 0

/- Coordinate formula for the basic tuple. -/
theorem ducciBasic_apply (m n : ℕ) [NeZero n] (i : Fin n) :
    ducciBasic m n i = if i.val = n - 1 then 1 else 0 := rfl

/-- `L_m(n) = Len(0, …, 0, 1)`: the least `α` such that
`D^{α+β}(u) = D^α(u)` for some `β ≥ 1`, `u` the basic
tuple. The modulus is positive (`[NeZero m]`), so `ℤ_m^n` is
finite and such `α` exists; for `m = 0` the sequence in
`ℤ^n` need not recur.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Definition 1 and Section 1. -/
noncomputable def ducciMaxLength (m n : ℕ) [NeZero m] [NeZero n] : ℕ :=
  sInf {α | ∃ β, 1 ≤ β ∧
    (ducciMap m n)^[α + β] (ducciBasic m n) = (ducciMap m n)^[α] (ducciBasic m n)}

/-- Characteristic value: in `ℤ_5^4`, `D(0, 0, 0, 1) = (0, 0, 1, 1)`.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Section 1 (example). -/
theorem ducciMap_basic_five_four :
    ducciMap 5 4 (ducciBasic 5 4) = ![0, 0, 1, 1] := by
  decide

/-- `L_m(n)` is at most any `α` that returns after some
`β ≥ 1` steps.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Definition 1. -/
theorem ducciMaxLength_le {m n : ℕ} [NeZero m] [NeZero n] {α β : ℕ} (hβ : 1 ≤ β)
    (h : (ducciMap m n)^[α + β] (ducciBasic m n) = (ducciMap m n)^[α] (ducciBasic m n)) :
    ducciMaxLength m n ≤ α :=
  Nat.sInf_le ⟨β, hβ, h⟩

/-- **Ducci length from a first return.** The length of the basic tuple at positive modulus
and tuple size is `α` if it returns after a positive number of steps from time `α`, and every
positive return of the basic tuple starts no earlier than `α`. -/
theorem ducciMaxLength_eq_of_first_return {m n : ℕ} [NeZero m] [NeZero n] {α β : ℕ}
    (hβ : 1 ≤ β)
    (hreturn : (ducciMap m n)^[α + β] (ducciBasic m n) = (ducciMap m n)^[α] (ducciBasic m n))
    (hfirst : ∀ r s, 1 ≤ s →
      (ducciMap m n)^[r + s] (ducciBasic m n) = (ducciMap m n)^[r] (ducciBasic m n) → α ≤ r) :
    ducciMaxLength m n = α := by
  refine le_antisymm (ducciMaxLength_le hβ hreturn) ?_
  unfold ducciMaxLength
  refine le_csInf ?_ ?_
  · exact ⟨α, β, hβ, hreturn⟩
  · rintro r ⟨s, hs, hr⟩
    exact hfirst r s hs hr

/-- Characteristic value: `L_5(4) ≤ 1`, from the paper's
example `D^5(0, 0, 0, 1) = D(0, 0, 0, 1)` in `ℤ_5^4`.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Section 1 (example). -/
theorem ducciMaxLength_five_four_le : ducciMaxLength 5 4 ≤ 1 :=
  ducciMaxLength_le (β := 4) (by decide) (by decide)

section Length

open Polynomial Function Fin.NatCast

variable {m n : ℕ} [NeZero n]

/-- **Cyclic shift of $\mathbb{Z}_m^n$.** The $\mathbb{Z}_m$-linear endomorphism $S$ of
$\mathbb{Z}_m^n$ (tuples `Fin n → ZMod m`) that reads each coordinate from the next one, indices
taken modulo $n$: $S(x)_i = x_{i+1}$. It is `LinearMap.funLeft` along $i \mapsto i + 1$. -/
def ducciShift (m n : ℕ) [NeZero n] : Module.End (ZMod m) (Fin n → ZMod m) :=
  LinearMap.funLeft (ZMod m) (ZMod m) (fun i => i + 1)

private noncomputable abbrev ducciEval (m n : ℕ) [NeZero n] :
    (ZMod m)[X] →ₐ[ZMod m] Module.End (ZMod m) (Fin n → ZMod m) :=
  aeval (ducciShift m n)

/-- **Powers of the cyclic shift.** For every $r \in \mathbb{N}$, the $r$-th power of the cyclic
shift `ducciShift` reads each coordinate $r$ places ahead, indices taken modulo $n$:
$(S^r x)_i = x_{i+r}$. -/
theorem ducciShift_pow_apply (r : ℕ) (x : Fin n → ZMod m) (i : Fin n) :
    (ducciShift m n ^ r) x i = x (i + (r : Fin n)) := by
  induction r generalizing i with
  | zero => simp [one_apply_eq_self]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (ducciShift m n ^ r) x (i + 1) = x (i + ((r + 1 : ℕ) : Fin n))
    rw [ih, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : Fin n)]

/-- **The `n`-th power of the cyclic shift is the identity.** The cyclic shift `ducciShift` of
$\mathbb{Z}_m^n$ satisfies $S^n = 1$. -/
theorem ducciShift_pow_length :
    ducciShift m n ^ n = 1 := by
  ext x i
  simp [ducciShift_pow_apply]

private theorem aeval_X_add_one_apply (x : Fin n → ZMod m) :
    ducciEval m n (X + 1) x = ducciMap m n x := by
  rw [map_add, aeval_X, map_one]
  ext i
  simp only [ducciMap_apply, LinearMap.add_apply, one_apply_eq_self]
  exact add_comm _ _

private theorem aeval_X_add_one_pow (r : ℕ) (x : Fin n → ZMod m) :
    ducciEval m n ((X + 1) ^ r) x = (ducciMap m n)^[r] x := by
  have he : ⇑(ducciEval m n (X + 1)) = ducciMap m n :=
    funext aeval_X_add_one_apply
  rw [map_pow, pow_apply_eq_iterate, he]

private theorem aeval_X_pow_sub_one :
    ducciEval m n (X ^ n - 1) = 0 := by
  simp only [map_sub, map_pow, aeval_X, map_one, ducciShift_pow_length, sub_self]

-- The first n shifts of the basic tuple are distinct coordinate vectors. In degree less
-- than n, looking at the coordinate of the rth shift recovers the coefficient of X^r.
private theorem eq_zero_of_aeval_apply_basic_of_natDegree_lt
    {P : (ZMod m)[X]} (hP : P.natDegree < n)
    (hz : ducciEval m n P (ducciBasic m n) = 0) : P = 0 := by
  classical
  ext r
  by_cases hr : r < n
  · let j : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos _) Nat.zero_lt_one⟩
    let i : Fin n := j - (r : Fin n)
    have hi : i + (r : Fin n) = j := sub_add_cancel ..
    have hj (s : ℕ) (hs : s ∈ Finset.range n) :
        (i + (s : Fin n)).val = n - 1 ↔ s = r := by
      change (i + (s : Fin n)).val = j.val ↔ s = r
      rw [Fin.val_inj, ← hi, add_right_inj, ← Fin.val_inj, Fin.val_natCast, Fin.val_natCast,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hs), Nat.mod_eq_of_lt hr]
    have hcoord := congrFun hz i
    rw [aeval_eq_sum_range' hP, LinearMap.sum_apply, Finset.sum_apply] at hcoord
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ducciShift_pow_apply,
      ducciBasic_apply, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)] at hcoord
    · simpa only [hi, j, ite_eq_left, mul_one, coeff_zero] using hcoord
    · intro s hs hsr
      rw [ite_eq_right (fun h => hsr ((hj s hs).mp h)), mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_le (Nat.le_of_not_gt hr)), coeff_zero]

private theorem dvd_of_aeval_apply_basic_eq_zero [Nontrivial (ZMod m)]
    {P : (ZMod m)[X]} (hP : ducciEval m n P (ducciBasic m n) = 0) :
    X ^ n - 1 ∣ P := by
  let F : (ZMod m)[X] := X ^ n - 1
  have hmonic : F.Monic := by simpa only [F, C_1] using monic_X_pow_sub_C (1 : ZMod m) (NeZero.ne n)
  have hdeg : F.natDegree = n := by
    simpa only [F, C_1] using natDegree_X_pow_sub_C (n := n) (1 : ZMod m)
  have hne : F ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdeg
    exact NeZero.ne n hdeg.symm
  refine (modByMonic_eq_zero_iff_dvd hmonic).mp
    (eq_zero_of_aeval_apply_basic_of_natDegree_lt (hdeg ▸ natDegree_modByMonic_lt P hmonic hne) ?_)
  rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, show ducciEval m n F = 0 from
    aeval_X_pow_sub_one, zero_mul, sub_zero, hP]

private theorem factor_X_pow_sub_one {R : Type*} [CommRing R] (d : ℕ)
    (hroot : (-1 : R) ^ d = 1) (hd : IsUnit (d : R)) :
    ∃ B : R[X], X ^ d - 1 = (X + 1) * B ∧ IsUnit (B.eval (-1)) := by
  have hdvd : (X - C (-1 : R)) ∣ X ^ d - 1 :=
    dvd_iff_isRoot.mpr (by simp [IsRoot, hroot])
  obtain ⟨B, hB⟩ := hdvd
  rw [C_neg, C_1, sub_neg_eq_add] at hB
  refine ⟨B, hB, ?_⟩
  have hv := congrArg (fun P : R[X] => P.derivative.eval (-1)) hB
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C,
    eval_pow, eval_X, derivative_mul, derivative_add, derivative_X, add_zero, one_mul,
    eval_add, eval_one, neg_add_cancel, zero_mul] at hv
  rw [← hv]
  exact hd.mul ((isUnit_one.neg : IsUnit (-1 : R)).pow _)

-- Once (X + 1)^e has been applied, the orbit lies in the kernel of B(S).
-- On that finite kernel the step is injective since B(-1) is a unit.
private theorem ducci_period_of_factor [NeZero m] {e : ℕ} {B : (ZMod m)[X]}
    (hfactor : X ^ n - 1 = (X + 1) ^ e * B) (hB : IsUnit (B.eval (-1))) :
    ∃ β > 0, IsPeriodicPt (ducciMap m n) β ((ducciMap m n)^[e] (ducciBasic m n)) := by
  let E := ducciEval m n
  let K := LinearMap.ker (E B)
  have hcomm (P : (ZMod m)[X]) : E B * E P = E P * E B := by
    rw [← map_mul, mul_comm, map_mul]
  let step : K → K := fun x => ⟨ducciMap m n x, by
    change E B (ducciMap m n x) = 0
    rw [← aeval_X_add_one_apply, ← mul_apply_eq_comp, hcomm, mul_apply_eq_comp,
      LinearMap.mem_ker.mp x.property, map_zero]⟩
  obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := B) (a := -1)
  rw [C_neg, C_1, sub_neg_eq_add, mul_comm] at hQ
  have hstep (x : K) : E Q (ducciMap m n x) = -(B.eval (-1) • (x : Fin n → ZMod m)) := by
    rw [← aeval_X_add_one_apply, ← mul_apply_eq_comp, ← map_mul E, ← hQ, map_sub, aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.mem_ker.mp x.property, zero_sub]
  have hinj : Injective step := by
    intro x y hxy
    have hxy' : ducciMap m n x = ducciMap m n y := congrArg Subtype.val hxy
    have h := congrArg (fun w => E Q w) hxy'
    rw [hstep, hstep, neg_inj] at h
    exact Subtype.ext (hB.smul_left_cancel.mp h)
  let x : K := ⟨(ducciMap m n)^[e] (ducciBasic m n), by
    change E B ((ducciMap m n)^[e] (ducciBasic m n)) = 0
    rw [← aeval_X_add_one_pow, ← mul_apply_eq_comp, hcomm, ← map_mul E, ← hfactor]
    rw [show E (X ^ n - 1) = 0 from aeval_X_pow_sub_one, LinearMap.zero_apply]⟩
  obtain ⟨β, hβ, hperiod⟩ := mem_periodicPts.mp (hinj.mem_periodicPts x)
  exact ⟨β, hβ, hperiod.map (show Semiconj Subtype.val step (ducciMap m n) from fun _ => rfl)⟩

/-- **Ring maps carry the basic Ducci sequence to the basic Ducci sequence.** Let
$f : \mathbb{Z}_m \to \mathbb{Z}_d$ be a ring homomorphism, $D$ the Ducci map `ducciMap` and
$u = (0, \dots, 0, 1)$ the basic tuple `ducciBasic`. For every $r \in \mathbb{N}$ and every index
$i$, $f(D^r(u)_i) = D^r(u)_i$, where the left side is computed in $\mathbb{Z}_m^n$ and the right
side in $\mathbb{Z}_d^n$. -/
theorem map_iterate_ducciBasic {d : ℕ} (f : ZMod m →+* ZMod d) (r : ℕ) (i : Fin n) :
    f ((ducciMap m n)^[r] (ducciBasic m n) i) = (ducciMap d n)^[r] (ducciBasic d n) i := by
  have hf : Semiconj (fun x i => f (x i)) (ducciMap m n) (ducciMap d n) := by
    intro x
    ext j
    simp only [ducciMap_apply, map_add]
  have hb : (fun i => f (ducciBasic m n i)) = ducciBasic d n := by
    ext j
    simp only [ducciBasic_apply]
    split <;> simp
  exact congrFun ((hf.iterate_right r) (ducciBasic m n)) i |>.trans (by rw [hb])

/-- **Chinese remainder splitting of the basic Ducci sequence.** Let $p$ and $d$ be coprime, $D$
the Ducci map `ducciMap` and $u = (0, \dots, 0, 1)$ the basic tuple `ducciBasic`. For all
$a, b \in \mathbb{N}$, $D^a(u) = D^b(u)$ in $\mathbb{Z}_{pd}^n$ if and only if $D^a(u) = D^b(u)$ in
$\mathbb{Z}_p^n$ and in $\mathbb{Z}_d^n$. -/
theorem ducci_iterate_eq_mul_iff {p d : ℕ} (hcop : p.Coprime d) {a b : ℕ} :
    (ducciMap (p * d) n)^[a] (ducciBasic (p * d) n) =
        (ducciMap (p * d) n)^[b] (ducciBasic (p * d) n) ↔
      (ducciMap p n)^[a] (ducciBasic p n) = (ducciMap p n)^[b] (ducciBasic p n) ∧
      (ducciMap d n)^[a] (ducciBasic d n) = (ducciMap d n)^[b] (ducciBasic d n) := by
  let E := ZMod.chineseRemainder hcop
  let f := (RingHom.fst (ZMod p) (ZMod d)).comp E.toRingHom
  let g := (RingHom.snd (ZMod p) (ZMod d)).comp E.toRingHom
  constructor
  · intro h
    exact ⟨funext fun i => by rw [← map_iterate_ducciBasic f, ← map_iterate_ducciBasic f, h],
      funext fun i => by rw [← map_iterate_ducciBasic g, ← map_iterate_ducciBasic g, h]⟩
  · rintro ⟨h₁, h₂⟩
    ext i
    apply E.injective
    apply Prod.ext
    · change f ((ducciMap (p * d) n)^[a] (ducciBasic (p * d) n) i) = _
      exact (map_iterate_ducciBasic f a i).trans ((congrFun h₁ i).trans
        (map_iterate_ducciBasic f b i).symm)
    · change g ((ducciMap (p * d) n)^[a] (ducciBasic (p * d) n) i) = _
      exact (map_iterate_ducciBasic g a i).trans ((congrFun h₂ i).trans
        (map_iterate_ducciBasic g b i).symm)

private theorem le_of_X_add_one_pow_dvd_return {R : Type*} [CommRing R] [IsDomain R]
    {e α β : ℕ} (hβ : 0 < β)
    (h : (X + (1 : R[X])) ^ e ∣ (X + 1) ^ α * ((X + 1) ^ β - 1)) : e ≤ α := by
  by_contra! hlt
  obtain ⟨Q, hQ⟩ := h
  have hne : (X + (1 : R[X])) ≠ 0 := by simpa only [C_1] using X_add_C_ne_zero (1 : R)
  have hQ' : (X + (1 : R[X])) ^ β - 1 = (X + 1) ^ (e - α) * Q := by
    apply mul_left_cancel₀ (pow_ne_zero α hne)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le, hQ]
  have hzero := congrArg (Polynomial.eval (-1 : R)) hQ'
  simp [zero_pow hβ.ne', zero_pow (Nat.sub_pos_of_lt hlt).ne'] at hzero

/-- **Theorem 1 (2)**: for even `n = p^k n₁` and
`m = p m₁` with `p` prime, `k ≥ 1`, `gcd(n₁, m₁) = 1` and
`p ∤ n₁, m₁`, `L_m(n) = p^k`.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Theorem 1, part 2 (`integers-2026-A17-thm-1`). -/
theorem ducciMaxLength_eq_prime_pow (m n p k n₁ m₁ : ℕ) [NeZero m] [NeZero n] (hn : Even n)
    (hp : p.Prime) (hk : 1 ≤ k) (hn₁ : n = p ^ k * n₁) (hm₁ : m = p * m₁)
    (hcop : Nat.Coprime n₁ m₁) (hpn : ¬ p ∣ n₁) (hpm : ¬ p ∣ m₁) :
    ducciMaxLength m n = p ^ k := by
  subst m
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero m₁ := ⟨fun h => NeZero.ne (p * m₁) (by simp [h])⟩
  let e := p ^ k
  have he : 1 ≤ e := hp.one_le.trans (Nat.le_self_pow (Nat.ne_of_gt hk) p)
  have hp₁ : p.Coprime m₁ := hp.coprime_iff_not_dvd.mpr hpm
  have hn_m₁ : n.Coprime m₁ := by
    rw [hn₁]
    exact (hp₁.pow_left k).mul_left hcop
  have hfrobenius : (X ^ n - 1 : (ZMod p)[X]) = (X ^ n₁ - 1) ^ e := by
    rw [sub_pow_char_pow, one_pow, ← pow_mul, Nat.mul_comm n₁, ← hn₁]
  have hroot_p : (-1 : ZMod p) ^ n₁ = 1 := by
    have hz := congrArg (Polynomial.eval (-1 : ZMod p)) hfrobenius
    simp only [eval_sub, eval_pow, eval_X, eval_one, hn.neg_one_pow, sub_self] at hz
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz.symm)
  obtain ⟨B, hB, hBunit⟩ := factor_X_pow_sub_one n₁ hroot_p (by
    rw [← ZMod.coe_unitOfCoprime n₁ (hp.coprime_iff_not_dvd.mpr hpn).symm]
    exact Units.isUnit _)
  have hf_p : (X ^ n - 1 : (ZMod p)[X]) = (X + 1) ^ e * B ^ e := by
    rw [hfrobenius, hB, mul_pow]
  obtain ⟨C, hC, hCunit⟩ := factor_X_pow_sub_one n (hn.neg_one_pow : (-1 : ZMod m₁) ^ n = 1)
    (by rw [← ZMod.coe_unitOfCoprime n hn_m₁]; exact Units.isUnit _)
  obtain ⟨β₁, hβ₁, hper₁⟩ := ducci_period_of_factor hf_p (by rw [eval_pow]; exact hBunit.pow _)
  obtain ⟨β₂, hβ₂, hper₂⟩ := ducci_period_of_factor (e := 1) (by simpa only [pow_one] using hC)
    hCunit
  have hper₂' := (hper₂.apply_iterate (e - 1)).mul_const β₁
  rw [← iterate_add_apply, Nat.sub_add_cancel he, Nat.mul_comm β₂] at hper₂'
  have hreturn : (ducciMap (p * m₁) n)^[e + β₁ * β₂] (ducciBasic (p * m₁) n) =
      (ducciMap (p * m₁) n)^[e] (ducciBasic (p * m₁) n) := by
    apply (ducci_iterate_eq_mul_iff hp₁).mpr
    rw [Nat.add_comm e, iterate_add_apply, iterate_add_apply]
    exact ⟨hper₁.mul_const β₂, hper₂'⟩
  refine ducciMaxLength_eq_of_first_return (Nat.mul_pos hβ₁ hβ₂) hreturn ?_
  intro α β hβ hab
  have hab_p := ((ducci_iterate_eq_mul_iff hp₁).mp hab).1
  have hdvd : (X ^ n - 1 : (ZMod p)[X]) ∣ (X + 1) ^ α * ((X + 1) ^ β - 1) := by
    apply dvd_of_aeval_apply_basic_eq_zero
    rw [mul_sub, mul_one, ← pow_add, map_sub, LinearMap.sub_apply, aeval_X_add_one_pow,
      aeval_X_add_one_pow, hab_p, sub_self]
  rw [hf_p] at hdvd
  exact le_of_X_add_one_pow_dvd_return hβ ((dvd_mul_right _ _).trans hdvd)

end Length

section PrimePowerFactors

open Function Finset Polynomial

variable {m n : ℕ} [NeZero n]

private theorem ducciMaxLength_spec [NeZero m] :
    ∃ β, 0 < β ∧ IsPeriodicPt (ducciMap m n) β
      ((ducciMap m n)^[ducciMaxLength m n] (ducciBasic m n)) := by
  let f := ducciMap m n
  let u := ducciBasic m n
  have h : ∃ a b, 1 ≤ b ∧ f^[a + b] u = f^[a] u := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun r : ℕ => f^[r] u)
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, b - a, by omega, by simpa [Nat.add_sub_of_le hlt.le] using heq.symm⟩
    · exact ⟨b, a - b, by omega, by simpa [Nat.add_sub_of_le hlt.le] using heq⟩
  obtain ⟨a, b, hb, hr⟩ := h
  have hne : {a | ∃ b, 1 ≤ b ∧ f^[a + b] u = f^[a] u}.Nonempty := ⟨a, b, hb, hr⟩
  obtain ⟨β, hβ, hret⟩ := Nat.sInf_mem hne
  change f^[ducciMaxLength m n + β] u = f^[ducciMaxLength m n] u at hret
  rw [Nat.add_comm, iterate_add_apply] at hret
  exact ⟨β, hβ, hret⟩

private theorem ducciMaxLength_pos [NeZero m] (hn : Even n) (hm : 1 < m) :
    0 < ducciMaxLength m n := by
  by_contra! h
  have hz : ducciMaxLength m n = 0 := Nat.eq_zero_of_le_zero h
  obtain ⟨β, hβ, hp⟩ := ducciMaxLength_spec (m := m) (n := n)
  rw [hz, iterate_zero_apply] at hp
  obtain ⟨y, hy⟩ := periodicPts_subset_range (mem_periodicPts.mpr ⟨β, hβ, hp⟩)
  have hs := (ducci_pred_iff m n hn _).mp
    ⟨y, fun i => (ducciMap_apply m n y i).symm.trans (congrFun hy i)⟩
  let j : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩
  rw [Finset.sum_eq_single j] at hs
  · have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr hm.ne'
    have hunit : IsUnit ((-1 : ZMod m) ^ j.val) := isUnit_one.neg.pow _
    exact hunit.ne_zero (by simpa only [ducciBasic_apply, j, ite_eq_left, mul_one] using hs)
  · intro i _ hi
    rw [ducciBasic_apply, ite_eq_right (fun he => hi (Fin.ext he)), mul_zero]
  · simp

-- Repeatedly apply the existing two-factor Chinese remainder criterion.
private theorem ducci_iterate_eq_prod_mul_iff {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (d : ℕ) (hq : Pairwise fun i j => (q i).Coprime (q j))
    (hd : ∀ i, (q i).Coprime d) {a b : ℕ} :
    (ducciMap ((∏ i ∈ s, q i) * d) n)^[a] (ducciBasic ((∏ i ∈ s, q i) * d) n) =
        (ducciMap ((∏ i ∈ s, q i) * d) n)^[b] (ducciBasic ((∏ i ∈ s, q i) * d) n) ↔
      (∀ i ∈ s, (ducciMap (q i) n)^[a] (ducciBasic (q i) n) =
        (ducciMap (q i) n)^[b] (ducciBasic (q i) n)) ∧
      (ducciMap d n)^[a] (ducciBasic d n) = (ducciMap d n)^[b] (ducciBasic d n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Nat.one_mul]
    simp
  | insert i s hi ih =>
    have hc : (q i).Coprime ((∏ j ∈ s, q j) * d) :=
      (Nat.coprime_prod_right_iff.mpr fun j hj =>
        hq (show i ≠ j from fun e => hi (e.symm ▸ hj))).mul_right (hd i)
    rw [Finset.prod_insert hi, Nat.mul_assoc, ducci_iterate_eq_mul_iff hc, ih]
    simp only [Finset.forall_mem_insert, and_assoc]

/-- **Theorem 1 (4)**: for even `n = ∏ p_i^{k_i} n₁` and
`m = ∏ p_i^{l_i} m₁` with primes `p_1 < ⋯ < p_t`
(`t ≥ 1`), `k_i, l_i ≥ 1`, `gcd(n₁, m₁) = 1` and
`p_i ∤ n₁, m₁`, `L_m(n) = max_i L_{p_i^{l_i}}(n)`.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Theorem 1, part 4 (`integers-2026-A17-thm-1`). The
exponents are taken positive as in parts 2 and 3; `t ≥ 1`
is needed for the maximum (for `t = 0` and `m ≥ 2`, part 1
gives `L_m(n) = 1`; for `m = 1` the length is `0`). -/
theorem ducciMaxLength_eq_sup (m n t n₁ m₁ : ℕ) [NeZero m] [NeZero n] (hn : Even n)
    (ht : 1 ≤ t) (p k l : Fin t → ℕ) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p)
    (hk : ∀ i, 1 ≤ k i) (hl : ∀ i, 1 ≤ l i)
    (hn₁ : n = (∏ i, p i ^ k i) * n₁) (hm₁ : m = (∏ i, p i ^ l i) * m₁)
    (hcop : Nat.Coprime n₁ m₁) (hpn : ∀ i, ¬ p i ∣ n₁) (hpm : ∀ i, ¬ p i ∣ m₁) :
    ducciMaxLength m n = Finset.univ.sup fun i =>
      haveI : NeZero (p i ^ l i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
      ducciMaxLength (p i ^ l i) n := by
  -- These hypotheses specify the source's factorization of n; the argument only needs
  -- that the remaining modulus m₁ is coprime to n.
  have _ := hk
  have _ := hpn
  let q (i : Fin t) := p i ^ l i
  let (i : Fin t) : NeZero (q i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let len (i : Fin t) := ducciMaxLength (q i) n
  let S := Finset.univ.sup len
  have : NeZero m₁ := ⟨fun h => NeZero.ne m (by simp [hm₁, h])⟩
  have hq : Pairwise fun i j => (q i).Coprime (q j) := fun i j hij =>
    Nat.coprime_pow_primes _ _ (hp i) (hp j) (hmono.injective.ne hij)
  have hpm' (i : Fin t) : (p i).Coprime m₁ := (hp i).coprime_iff_not_dvd.mpr (hpm i)
  have hd : ∀ i, (q i).Coprime m₁ := fun i => (hpm' i).pow_left _
  have hc : n.Coprime m₁ := by
    rw [hn₁]
    exact (Nat.coprime_fintype_prod_left_iff.mpr fun i => (hpm' i).pow_left _).mul_left hcop
  have hsplit {a b : ℕ} :
      (ducciMap m n)^[a] (ducciBasic m n) = (ducciMap m n)^[b] (ducciBasic m n) ↔
        (∀ i, (ducciMap (q i) n)^[a] (ducciBasic (q i) n) =
          (ducciMap (q i) n)^[b] (ducciBasic (q i) n)) ∧
        (ducciMap m₁ n)^[a] (ducciBasic m₁ n) = (ducciMap m₁ n)^[b] (ducciBasic m₁ n) := by
    rw [hm₁]
    simpa only [Finset.mem_univ, true_implies, q] using
      (ducci_iterate_eq_prod_mul_iff (n := n) Finset.univ q m₁ hq hd (a := a) (b := b))
  have hle (i : Fin t) : len i ≤ S := Finset.le_sup (Finset.mem_univ i)
  change ducciMaxLength m n = S
  apply le_antisymm
  · -- All prime-power coordinates, and the coprime coordinate, return at time S.
    let i₀ : Fin t := ⟨0, ht⟩
    have hS : 1 ≤ S := (ducciMaxLength_pos hn
      ((hp i₀).one_lt.trans_le (Nat.le_self_pow (Nat.ne_of_gt (hl i₀)) (p i₀)))).trans_le (hle i₀)
    obtain ⟨B, hB, hBu⟩ := factor_X_pow_sub_one n (hn.neg_one_pow : (-1 : ZMod m₁) ^ n = 1)
      ((ZMod.isUnit_iff_coprime n m₁).mpr hc)
    obtain ⟨b, hb, hper⟩ := ducci_period_of_factor (e := 1)
      (by simpa only [pow_one] using hB) hBu
    choose β hβ hperiod using fun i : Fin t => ducciMaxLength_spec (m := q i) (n := n)
    let P := ∏ i, β i
    have hP : 0 < P := Finset.prod_pos fun i _ => hβ i
    refine ducciMaxLength_le (Nat.mul_pos hP hb) (hsplit.mpr ⟨?_, ?_⟩)
    · intro i
      have hi := (hperiod i).apply_iterate (S - len i)
      rw [← iterate_add_apply, Nat.sub_add_cancel (hle i)] at hi
      have hdiv : β i ∣ P * b := dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem β (Finset.mem_univ i)) b
      rw [Nat.add_comm S, iterate_add_apply]
      exact hi.trans_dvd hdiv
    · have h := hper.apply_iterate (S - 1)
      rw [← iterate_add_apply, Nat.sub_add_cancel hS] at h
      rw [Nat.add_comm S, iterate_add_apply]
      exact h.const_mul P
  · -- A return modulo m is a return in each prime-power coordinate.
    obtain ⟨β, hβ, hret⟩ := ducciMaxLength_spec (m := m) (n := n)
    refine Finset.sup_le_iff.mpr fun i _ => ducciMaxLength_le hβ ((hsplit.mp ?_).1 i)
    rw [Nat.add_comm (ducciMaxLength m n), iterate_add_apply]
    exact hret

end PrimePowerFactors

end MathlibExt.NumberTheory.DucciWanted
