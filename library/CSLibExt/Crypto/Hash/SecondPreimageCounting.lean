/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.SecondPreimage
import CSLibExt.Crypto.Hash.SecondPreimageLemmas
import Mathlib.Tactic.Linarith

/-!
# Few inputs lack a second preimage, and inversion is at most twice as easy

Let `H` map `n`-bit inputs to `out n`-bit digests. An input with no second preimage is alone in
its fiber, so there are at most `2 ^ out n` of them, a `2 ^ out n / 2 ^ n` fraction of the inputs.
An inverter `inv` for `H` (`invertGame`) gives the second-preimage finder that answers a uniform
target `x` with `inv`'s answer to `H x`; this finder's advantage in the second-preimage experiment
(the unit-key collision game of `SecondPreimageResistant`) is at least half the inverter's success
probability minus `2 ^ out n / 2 ^ n`.

## Main results

* `secondPreimage_counting_and_inversion`: the theorem.

## Implementation notes

Fix the inverter's coins. Its answer `a` to a digest depends only on the digest, so on a fiber in
which it succeeds the finder fails only at `x = a`. Each such pair `(a, coins)` whose input `a`
has a second preimage `x'` is matched with `(x', coins)`, at which the finder succeeds; this map
is injective, since `a` is determined by its digest. So the inverter's successes are at most
twice the finder's successes plus the pairs whose input has no second preimage.

## References

* [P. Rogaway and T. Shrimpton, *Cryptographic hash-function basics: definitions, implications,
  and separations for preimage resistance, second-preimage resistance, and collision resistance*
  (Definition 2, p. 6; Theorem 7 (1), p. 9, and its proof in Appendix B.1,
  pp. 14–15)][rogaway2004cryptographic]
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open Cslib.Probability.PMF Finset

local notation "Bits[" n "]" => (Fin n → Bool)

variable {out : ℕ → ℕ}

/-- **Few inputs lack a second preimage, and inversion is at most twice as easy as second
preimages.** Let $H$ map $n$-bit inputs to $\mathrm{out}(n)$-bit digests, at input length $n$.

1. At most a $2^{\mathrm{out}(n)} / 2^n$ fraction of the inputs $x$ have no $x' \ne x$ with
   $H(x') = H(x)$.
2. Let $A$ be an inverter, as in the inversion experiment: it receives $n$, the digest $H(x)$ and
   $k$ uniform random bits, and outputs a bit string, read as an $n$-bit input (its first $n$ bits,
   with missing bits taken to be $0$). Let $B$ be the second-preimage finder that, on a uniform
   target $x$ and the same $k$ random bits, returns $x$ together with $A$'s answer to $H(x)$. Then
   the probability, over a uniform $x$ and the random bits, that $A$'s answer has the same digest as
   $x$ is at most twice $B$'s advantage plus $2^{\mathrm{out}(n)} / 2^n$. Here $B$'s advantage is
   the probability that its answer differs from the target and has the same digest. This is the
   collision game of $H$ with a one-point key space, the experiment inside the definition of
   second-preimage resistance.

No compression is assumed: when $\mathrm{out}(n) \ge n$ both bounds are at least $1$.

Source's version: Rogaway and Shrimpton prove
$\mathrm{Adv}^{\mathrm{Pre}[m]}_H(t) \le 2\,\mathrm{Adv}^{\mathrm{Sec}[m]}_H(t') + 2^{n-m}$ for a
keyed family $H : K \times M \to \{0,1\}^n$ with $\{0,1\}^m \subseteq M$, where $t'$ adds a
constant times the time to compute $H$, by the same reduction; the counting bound appears in the
proof. Here the hash is unkeyed, the bounds are stated for each inverter and its finder, and no
running time is counted.

Source: [P. Rogaway and T. Shrimpton, *Cryptographic hash-function basics: definitions,
implications, and separations for preimage resistance, second-preimage resistance, and collision
resistance* (Theorem 7 (1), p. 9, and its proof in Appendix B.1,
pp. 14–15)][rogaway2004cryptographic]. -/
theorem secondPreimage_counting_and_inversion (H : (n : ℕ) → Bits[n] → Bits[out n]) (n : ℕ) :
    ((univ.filter fun x : Bits[n] => ∀ x', H n x' = H n x → x' = x).card : ℝ) / 2 ^ n ≤
        2 ^ out n / 2 ^ n ∧
      ∀ (inv : ℕ × List Bool × List Bool → List Bool) (k : ℕ),
        winProb (invertGame (fun n x => List.ofFn (H n x)) inv n k) ≤
          2 * collAdvantage (K := Unit) ⟨PMF.pure (), fun _ => H n⟩
              ⟨uniformOfFintype (Bits[n] × Bits[k]), fun _ p =>
                (p.1, fun i => (inv (n, List.ofFn (H n p.1), List.ofFn p.2)).getD i.val false)⟩ +
            2 ^ out n / 2 ^ n := by
  classical
  -- The inputs with no second preimage.
  set U := univ.filter fun x : Bits[n] => ∀ x', H n x' = H n x → x' = x with hU
  have hUcard : U.card ≤ 2 ^ out n := by
    have h := Finset.card_le_card_of_injOn (H n) (s := U) (t := (univ : Finset Bits[out n]))
      (fun _ _ => mem_coe.2 (mem_univ _))
      (fun x hx y _ hxy => by
        have hx' : ∀ x', H n x' = H n x → x' = x := (mem_filter.1 (mem_coe.1 hx)).2
        exact (hx' y hxy.symm).symm)
    simpa using h
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have hUreal : (U.card : ℝ) ≤ 2 ^ out n := by exact_mod_cast hUcard
  refine ⟨div_le_div_of_nonneg_right hUreal hpow.le, fun inv k => ?_⟩
  -- The finder's answer depends on the target only through its digest.
  set B : Bits[n] → Bits[k] → Bits[n] := fun x r i =>
    (inv (n, List.ofFn (H n x), List.ofFn r)).getD i.val false with hB
  have hBH (x x' : Bits[n]) (r : Bits[k]) (h : H n x = H n x') : B x r = B x' r := by
    simp only [hB, h]
  have hinvg : invertGame (fun n x => List.ofFn (H n x)) inv n k =
      (uniformOfFintype (Bits[n] × Bits[k])).map fun p =>
        decide (H n (B p.1 p.2) = H n p.1) := by
    simp only [invertGame, hB, List.ofFn_inj]
  rw [collAdvantage_uniformTarget_eq (H n) B, hinvg, winProb_map_uniform, winProb_map_uniform]
  simp only [decide_eq_true_eq]
  set I := univ.filter fun p : Bits[n] × Bits[k] => H n (B p.1 p.2) = H n p.1 with hI
  set S := univ.filter fun p : Bits[n] × Bits[k] => p.1 ≠ B p.1 p.2 ∧ H n p.1 = H n (B p.1 p.2)
    with hS
  -- The inverter's successes at which the finder fails.
  set E := I.filter fun p => p.1 = B p.1 p.2 with hE
  have hIS : I.filter (fun p => ¬ p.1 = B p.1 p.2) = S := by
    ext p
    simp only [hI, hS, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => ⟨h.2, h.1.symm⟩
    · exact fun h => ⟨h.2.symm, h.1⟩
  have hEU : (E.filter fun p => p.1 ∈ U).card ≤ U.card * 2 ^ k := by
    calc (E.filter fun p => p.1 ∈ U).card ≤ (U ×ˢ (univ : Finset Bits[k])).card :=
          card_le_card fun p hp => mem_product.2 ⟨(mem_filter.1 hp).2, mem_univ _⟩
      _ = U.card * 2 ^ k := by simp [card_product]
  -- Each failure at an input with a second preimage is matched with a success of the finder.
  have hES : (E.filter fun p => p.1 ∉ U).card ≤ S.card := by
    let sib : Bits[n] → Bits[n] := fun x =>
      if h : ∃ x', x' ≠ x ∧ H n x' = H n x then Classical.choose h else x
    have hsib (x : Bits[n]) (hx : x ∉ U) : sib x ≠ x ∧ H n (sib x) = H n x := by
      have h : ∃ x', x' ≠ x ∧ H n x' = H n x := by
        simp only [hU, mem_filter, mem_univ, true_and, not_forall] at hx
        obtain ⟨x', hx', hne⟩ := hx
        exact ⟨x', hne, hx'⟩
      simp only [sib, h, dite_true]
      exact Classical.choose_spec h
    refine card_le_card_of_injOn (fun p => (sib p.1, p.2)) (fun p hp => ?_)
      (fun p hp q hq hpq => ?_)
    · obtain ⟨hpE, hpU⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨-, hpB⟩ := mem_filter.1 hpE
      obtain ⟨hne, hH⟩ := hsib p.1 hpU
      have hB' : B (sib p.1) p.2 = p.1 := (hBH _ _ _ hH).trans hpB.symm
      simp only [coe_filter, hS, mem_univ, true_and, Set.mem_ofPred_eq, hB']
      exact ⟨hne, hH⟩
    · obtain ⟨hpE, hpU⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨hqE, hqU⟩ := mem_filter.1 (mem_coe.1 hq)
      have hpB := (mem_filter.1 hpE).2
      have hqB := (mem_filter.1 hqE).2
      simp only [Prod.mk.injEq] at hpq
      have hH : H n p.1 = H n q.1 := by
        rw [← (hsib p.1 hpU).2, ← (hsib q.1 hqU).2, hpq.1]
      have h1 : p.1 = q.1 := by rw [hpB, hqB, hpq.2, hBH _ _ _ hH]
      exact Prod.ext h1 hpq.2
  have hcount : I.card ≤ 2 * S.card + U.card * 2 ^ k := by
    have h1 := card_filter_add_card_filter_not (s := I) (fun p => p.1 = B p.1 p.2)
    have h2 := card_filter_add_card_filter_not (s := E) (fun p => p.1 ∈ U)
    rw [hIS] at h1
    rw [← hE] at h1
    omega
  have hcard : (Fintype.card (Bits[n] × Bits[k]) : ℝ) = 2 ^ n * 2 ^ k := by simp
  rw [hcard]
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hcount' : (I.card : ℝ) ≤ 2 * S.card + 2 ^ out n * 2 ^ k := by
    have : (I.card : ℝ) ≤ 2 * S.card + U.card * 2 ^ k := by exact_mod_cast hcount
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  calc (I.card : ℝ) ≤ 2 * S.card + 2 ^ out n * 2 ^ k := hcount'
    _ = (2 * (S.card / (2 ^ n * 2 ^ k)) + 2 ^ out n / 2 ^ n) * (2 ^ n * 2 ^ k) := by
      field_simp

end Cslib.Crypto.Framework
