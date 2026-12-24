/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Quantum.Shor.OutcomeBound
public import Mathlib.Data.Nat.Totient

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting good outcomes of Shor period finding -/

public section

namespace Cslib.Shor

open Classical in
/-- **Counting good outcomes of Shor period finding.** Let $N \ge 2$, let $x$ be a unit modulo
$N$ of order $r$, and let $q = 2^L$ with $N^2 \le q < 2N^2$. The finiteness instance for the
second register uses $N \ne 0$, which follows from $N \ge 2$.
For each $d$ in $[0,r)$ coprime to $r$, choose an integer $c_d$ in $[0,q)$ nearest to $dq/r$,
expressed as $2 |r c_d - d q| \le r$ (either choice is allowed in a tie).
If every pair $(c_d, x^k \bmod N)$ for such $d$ and $0 \le k < r$ has probability at least
$c_0/r^2$ under Shor's outcome distribution, then the probability of measuring a $c$ with
$2 |r c - d q| \le r$ for some integer $d$ coprime to $r$ is at least $c_0\varphi(r)/r$.
The statement retains $c_0 > 0$ and the upper bound on $q$, although the counting bound does not
require them.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5)][shor1997polynomial] (not read; unverified). -/
theorem totient_mul_div_le_good_outcomeProb {N L : ℕ} [NeZero N] (hN : 2 ≤ N)
    (x : (ZMod N)ˣ) {c₀ : ℝ} (_hc₀ : 0 < c₀) :
    let r := orderOf x
    let q := (2 : ℕ) ^ L
    let ds := (Finset.range r).filter (r.Coprime ·)
    N ^ 2 ≤ q → q < 2 * N ^ 2 →
    ∀ (c : {d // d ∈ ds} → Fin q),
      (∀ d, 2 * |(r : ℤ) * (c d : ℕ) - (d.val : ℤ) * q| ≤ (r : ℤ)) →
      (∀ d (k : Fin r), c₀ / (r : ℝ) ^ 2 ≤
        outcomeProb q (fun a => (x : ZMod N) ^ a) (c d) ((x : ZMod N) ^ (k : ℕ))) →
      c₀ * (r.totient : ℝ) / r ≤
        ∑ p ∈ Finset.univ.filter (fun p : Fin q × ZMod N =>
          ∃ d : ℤ, r.Coprime d.natAbs ∧ 2 * |(r : ℤ) * (p.1 : ℕ) - d * q| ≤ (r : ℤ)),
          outcomeProb q (fun a => (x : ZMod N) ^ a) p.1 p.2 := by
  intro r q ds hq _hqUpper c hnear hprob
  have hr : 0 < r := orderOf_pos x
  have hrq : (r : ℤ) < q := by
    exact_mod_cast (show r < q from calc
      r ≤ Fintype.card (ZMod N)ˣ := orderOf_le_card_univ
      _ ≤ Fintype.card (ZMod N) := Fintype.card_le_of_injective _ Units.val_injective
      _ = N := ZMod.card N
      _ < N ^ 2 := by nlinarith
      _ ≤ q := hq)
  have hc : Function.Injective c := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have ha := hnear a
    have hb := hnear b
    rw [← hab] at hb
    have hdiff : ((a.val : ℤ) - b.val) * q =
        ((r : ℤ) * (c a : ℕ) - (b.val : ℤ) * q) -
          ((r : ℤ) * (c a : ℕ) - (a.val : ℤ) * q) := by ring
    have htriangle := abs_sub ((r : ℤ) * (c a : ℕ) - (b.val : ℤ) * q)
      ((r : ℤ) * (c a : ℕ) - (a.val : ℤ) * q)
    have hq₀ : 0 ≤ (q : ℤ) := Int.natCast_nonneg q
    rw [← hdiff, abs_mul, abs_of_nonneg hq₀] at htriangle
    have hone : (1 : ℤ) ≤ |(a.val : ℤ) - b.val| :=
      Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
    have hmul := mul_le_mul_of_nonneg_right hone hq₀
    rw [one_mul] at hmul
    omega
  let outcomes : {d // d ∈ ds} × Fin r ↪ Fin q × ZMod N :=
    ⟨fun p => (c p.1, (x : ZMod N) ^ (p.2 : ℕ)), by
      intro a b hab
      refine Prod.ext (hc (congrArg Prod.fst hab)) (Fin.ext ?_)
      apply pow_injOn_Iio_orderOf a.2.isLt b.2.isLt
      apply Units.val_injective
      simpa only [Units.val_pow_eq_pow_val] using congrArg Prod.snd hab⟩
  let s := ds.attach ×ˢ (Finset.univ : Finset (Fin r))
  have hcard : s.card = r.totient * r := by
    rw [Finset.card_product, Finset.card_attach, Finset.card_univ, Fintype.card_fin,
      Nat.totient_eq_card_coprime]
  calc
    c₀ * (r.totient : ℝ) / r = ∑ _ ∈ s, c₀ / (r : ℝ) ^ 2 := by
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul]
      have hr₀ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      field_simp
    _ ≤ ∑ p ∈ s, outcomeProb q (fun a => (x : ZMod N) ^ a) (outcomes p).1 (outcomes p).2 :=
      Finset.sum_le_sum fun p _ => hprob p.1 p.2
    _ = ∑ p ∈ s.map outcomes, outcomeProb q (fun a => (x : ZMod N) ^ a) p.1 p.2 :=
      (Finset.sum_map s outcomes (fun p => outcomeProb q (fun a => (x : ZMod N) ^ a) p.1 p.2)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (a.1.val : ℤ), ?_, hnear a.1⟩
        simpa only [Int.natAbs_natCast] using (Finset.mem_filter.mp a.1.property).2
      · intro p _ _
        exact sq_nonneg _

end Cslib.Shor
