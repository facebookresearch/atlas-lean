/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Combinatorics.Enumerative.AperiodicProductNecklace
import MathlibExt.Combinatorics.Enumerative.IdentityProductNecklacePiCyclic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Full-period cyclic shifts with prescribed coordinate sum

A block repeated $d$ times has total sum $d$ times its block sum, evaluated in $\mathbb Z/q$.
The number of admissible block sums can therefore depend on the target even when it is nonzero.
-/

namespace MetaMathlibExt.CyclicShiftSum

open scoped ArithmeticFunction.Moebius

private theorem solvable (q d : ℕ) [NeZero q] (t : ZMod q) :
    (∃ a : ZMod q, (d : ZMod q) * a = t) ↔ d.gcd q ∣ t.val := by
  constructor
  · rintro ⟨a, ha⟩
    have h : d * a.val ≡ t.val [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using ha)
    exact (h.dvd_iff (Nat.gcd_dvd_right ..)).mp (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _)
  · rintro ⟨k, hk⟩
    have h := (ZMod.intCast_eq_intCast_iff _ _ q).mpr (Int.gcd_a_modEq d q)
    push_cast at h
    refine ⟨(d.gcdA q : ZMod q) * k, ?_⟩
    rw [← mul_assoc, h, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]

private theorem residue_count (q d : ℕ) [NeZero q] (t : ZMod q) :
    Nat.card {a : ZMod q // (d : ZMod q) * a = t} = if d.gcd q ∣ t.val then d.gcd q else 0 := by
  classical
  split_ifs with h
  · obtain ⟨b, hb⟩ := (solvable q d t).mpr h
    let e : {a : ZMod q // (d : ZMod q) * a = t} ≃ {a : ZMod q // (d : ZMod q) * a = 0} := {
      toFun := fun a => ⟨a.val - b, by rw [mul_sub, a.prop, hb, sub_self]⟩
      invFun := fun a => ⟨a.val + b, by rw [mul_add, a.prop, zero_add, hb]⟩
      left_inv := fun a => Subtype.ext (sub_add_cancel ..)
      right_inv := fun a => Subtype.ext (add_sub_cancel_right ..) }
    let u : {a : ZMod q // (d : ZMod q) * a = 0} ≃
        {x : Multiplicative (ZMod q) // x ^ d = 1} :=
      Multiplicative.ofAdd.subtypeEquiv fun a => by
        change ((d : ZMod q) * a = 0) ↔ d • a = 0; rw [nsmul_eq_mul]
    rw [Nat.card_congr (e.trans u), Nat.card_eq_fintype_card, card_pow_eq_one_zmod, Nat.gcd_comm]
  · have : IsEmpty {a : ZMod q // (d : ZMod q) * a = t} :=
      ⟨fun a => h ((solvable q d t).mp ⟨a.val, a.prop⟩)⟩
    exact Nat.card_of_isEmpty

private def blockEquiv (q d m : ℕ) (t : ZMod q) :
    {w : Fin (m + 1) → ZMod q // (d : ZMod q) * ∑ i, w i = t} ≃
      {a : ZMod q // (d : ZMod q) * a = t} × (Fin m → ZMod q) where
  toFun w := (⟨_, w.prop⟩, fun i => w.val i.succ)
  invFun p := ⟨Fin.cons (p.1.val - ∑ i, p.2 i) p.2, by
    rw [Fin.sum_univ_succ]; simpa using p.1.prop⟩
  left_inv w := by
    apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.sum_univ_succ]
    · simp
  right_inv p := by
    ext <;> simp [Fin.sum_univ_succ]

private theorem tagged_sum {n q : ℕ} (x : Fin n → ZMod q) :
    (List.ofFn (fun i => Multiplicative.ofAdd (x i))).prod = Multiplicative.ofAdd (∑ i, x i) := by
  rw [Fin.prod_ofFn, ofAdd_sum]

private theorem orbit_q (n q : ℕ) [NeZero q] (hn : 0 < n) (t : ZMod q) :
    let N := Set.ncard {O : Set (Fin n → ZMod q) | ∃ x, ∑ i, x i = t ∧
      O = tupleRotationOrbit x ∧ O.ncard = n}
    (q : ℚ) * n * N = ∑ d ∈ n.divisors, (μ d : ℚ) *
      (if d.gcd q ∣ t.val then (d.gcd q : ℚ) else 0) * (q : ℚ) ^ (n / d) := by
  classical
  let G := Multiplicative (ZMod q)
  let N := Set.ncard {O : Set (Fin n → ZMod q) | ∃ x, ∑ i, x i = t ∧
    O = tupleRotationOrbit x ∧ O.ncard = n}
  let N' := Set.ncard {O : Set (Fin n → G) | ∃ x,
    (List.ofFn x).prod ∈ ({Multiplicative.ofAdd t} : Set G) ∧
    O = tupleRotationOrbit x ∧ O.ncard = n}
  have hN : N = N' := by
    dsimp only [N, N']; apply congrArg Set.ncard; ext O; apply exists_congr; intro x
    rw [← Multiplicative.ofAdd.injective.eq_iff (a := ∑ i, x i) (b := t)]
    exact and_congr_left fun _ => by rw [← tagged_sum x]; rfl
  have h := aperiodic_productInNecklace_count G {Multiplicative.ofAdd t} (by
    intro x y hy; simpa [mul_comm, mul_assoc, mul_left_comm] using hy) n hn
  change (N' : ℚ) = _ at h
  have hf (e : ℕ) : (Set.ncard {a : G | a ^ e ∈ ({Multiplicative.ofAdd t} : Set G)} : ℚ) =
      if e.gcd q ∣ t.val then (e.gcd q : ℚ) else 0 := by
    have he := residue_count q e t
    change (Nat.card {a : ZMod q // e • a = t} : ℚ) = _
    simp only [nsmul_eq_mul, he]; split_ifs <;> simp
  change (q : ℚ) * n * N = _
  rw [hN, h, show Fintype.card G = q by simp [G, ZMod.card]]
  simp_rw [hf]
  have hn' : (n : ℚ) ≠ 0 := by positivity
  rw [← mul_assoc ((q : ℚ) * n) (1 / n), show (q : ℚ) * n * (1 / n) = q by field_simp,
    Finset.mul_sum]
  let v (d k : ℕ) := (q : ℚ) * ((μ d : ℚ) *
    (if d.gcd q ∣ t.val then (d.gcd q : ℚ) else 0) * (q : ℚ) ^ (k - 1))
  rw [← Nat.sum_divisorsAntidiagonal' (f := v), Nat.sum_divisorsAntidiagonal (f := v)]
  dsimp only [v]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hm := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1)
    (Nat.pos_of_mem_divisors hd)
  conv_rhs => rw [show n / d = (n / d - 1) + 1 by omega, pow_succ]
  ring

end MetaMathlibExt.CyclicShiftSum

namespace MetaMathlibExt

open CyclicShiftSum
open scoped ArithmeticFunction.Moebius

/-- **Coordinate-sum fibers for repeated blocks.** For a block of length $m+1$ over
$\mathbb Z/q\mathbb Z$ with $q\ge2$, repeating the block $d$ times multiplies its sum by $d$.
Given a residue $t$, the number of blocks whose sum multiplied by $d$ is $t$ is
$\gcd(d,q)q^m$ if $\gcd(d,q)$ divides the representative of $t$ in $[0,q)$, and zero otherwise.

Source: F. Ruskey, C. R. Miers and J. Sawada, *The Number of Irreducible Polynomials and Lyndon
Words with Given Trace*, SIAM Journal on Discrete Mathematics 14 (2001), no. 2, 240–245,
[DOI](https://doi.org/10.1137/S0895480100368050), read in the
[author-hosted copy](https://www.cis.uoguelph.ca/~sawada/papers/traceq.pdf#page=5), §4,
pp. 243–244. The proof of (4.1)–(4.2) counts words of fixed sum and the solutions of the linear
congruence for a positive repetition count. The case $d=0$ is proved here. -/
public theorem natCard_repeated_block_sum (q d m : ℕ) (hq : 2 ≤ q) (t : ZMod q) :
    Nat.card {w : Fin (m + 1) → ZMod q // (d : ZMod q) * ∑ i, w i = t} =
      if d.gcd q ∣ t.val then d.gcd q * q ^ m else 0 := by
  let _ : NeZero q := ⟨by omega⟩
  rw [Nat.card_congr (blockEquiv q d m t), Nat.card_prod, Nat.card_fun, residue_count]
  simp only [Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]; split_ifs <;> simp

/-- **Full-period shift orbits with prescribed coordinate sum.** Let $n\ge1$, $q\ge2$ and
$t\in\mathbb Z/q\mathbb Z$. Let $N$ count the distinct cyclic rotation orbits of size $n$ in
$(\mathbb Z/q\mathbb Z)^n$ whose coordinates sum to $t$. With $t$ represented in $[0,q)$ and
$\mu$ the Möbius function,

$$qnN=\sum_{d\mid n,\ \gcd(d,q)\mid t}\mu(d)\gcd(d,q)q^{n/d}.$$

Source: F. Ruskey, C. R. Miers and J. Sawada, *The Number of Irreducible Polynomials and Lyndon
Words with Given Trace*, SIAM Journal on Discrete Mathematics 14 (2001), no. 2, 240–245,
[DOI](https://doi.org/10.1137/S0895480100368050), read in the
[author-hosted copy](https://www.cis.uoguelph.ca/~sawada/papers/traceq.pdf#page=2), Theorem 1.2,
p. 241, and §4, (4.1)–(4.2), pp. 243–244. Theorem 1.2 counts Lyndon words. On p. 241 the authors
define a Lyndon word as the least rotation of an aperiodic word, so their formula counts each
full-period orbit once. The equality here is written with the denominator cleared. -/
public theorem fullPeriod_shift_orbits_with_sum (n q : ℕ) (hn : 0 < n) (hq : 2 ≤ q) (t : ZMod q) :
    let N := Set.ncard {O : Set (Fin n → ZMod q) | ∃ x, ∑ i, x i = t ∧
      O = tupleRotationOrbit x ∧ O.ncard = n}
    (q : ℤ) * n * N = ∑ d ∈ n.divisors with d.gcd q ∣ t.val,
      μ d * (d.gcd q : ℤ) * (q : ℤ) ^ (n / d) := by
  classical
  let _ : NeZero q := ⟨by omega⟩
  dsimp only
  have h := orbit_q n q hn t
  rw [Finset.sum_filter]
  have he (d : ℕ) : (if d.gcd q ∣ t.val then (μ d : ℚ) * d.gcd q * (q : ℚ) ^ (n / d) else 0) =
      (μ d : ℚ) * (if d.gcd q ∣ t.val then (d.gcd q : ℚ) else 0) * (q : ℚ) ^ (n / d) := by
    split_ifs <;> simp
  have h' := h.trans (Finset.sum_congr rfl (fun d _ => (he d).symm))
  exact_mod_cast h'

end MetaMathlibExt
