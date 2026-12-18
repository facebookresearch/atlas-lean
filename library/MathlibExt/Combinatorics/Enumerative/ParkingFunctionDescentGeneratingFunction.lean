/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
import Mathlib.Data.Finset.Powerset
import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatistics

/-!
# Descent generating function of parking functions

For each positive length `n`, the descent polynomial counts parking functions either by number
of descents or by multiset of preferences. The middle sum includes zero descents, as required
by the two outer sums and by the computation in Example 3 of the published article.

## References

* Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton, Alex Moon,
  John O. Museus, and Eric Redmon, *On Some Discrete Statistics of Parking Functions*,
  Journal of Integer Sequences 27 (2024), Article 24.8.6, pp. 1–34. Theorem 2 (pp. 4 and 7)
  gives the generating function, and Lemma 17 (p. 15) counts the exact descent sets. The proof
  uses that count as `sum_ndpf_multisetDescent_eq` from
  `MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatistics`.
* J. F. Dillon and D. P. Roselle, *Simon Newcomb’s problem*, SIAM Journal on Applied
  Mathematics 17 (1969), pp. 1086–1093, Equation (3.7), cited by Cruz et al. for Theorem 2.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The parking functions of length `n`. -/
local notation "pfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f) Finset.univ

set_option quotPrecheck false in
/-- The nondecreasing parking functions of length `n`. -/
local notation "ndpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ Monotone f) Finset.univ

set_option quotPrecheck false in
/-- Descent set (1-based positions) of a word `w : Fin m → Fin n`. -/
local notation "desSet" w:max =>
  Finset.image (fun i => i.val + 1)
    (Finset.filter (fun i => ∃ j, j.val = i.val + 1 ∧ w j < w i) Finset.univ)

private lemma sum_X_pow_fibers {α ι : Type*} [DecidableEq ι] {s : Finset α} {t : Finset ι}
    {key : α → ι} (hkey : ∀ a ∈ s, key a ∈ t) (degree : ι → ℕ) :
    ∑ a ∈ s, (Polynomial.X : Polynomial ℕ) ^ degree (key a) =
      ∑ i ∈ t, Polynomial.C (s.filter (fun a => key a = i)).card * Polynomial.X ^ degree i := by
  simpa only [Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast, Nat.cast_id] using
    (Finset.sum_fiberwise_of_maps_to' hkey
      (fun i => (Polynomial.X : Polynomial ℕ) ^ degree i)).symm

/-- **Descent generating function of parking functions.** Write a sequence of length $n$ as
$(a_1, \dots, a_n)$; its descents are the $j \in \{1, \dots, n-1\}$ with $a_j > a_{j+1}$, and
$\operatorname{des}$ is their number. A parking function $f$ of length $n$ is read as the sequence
$a_j = f(j-1) + 1$. Let $PF_n$ be the set of parking functions of length $n$, $PF^{\uparrow}_n$
the set of nondecreasing ones, and $d(n, j)$ the number of $\alpha \in PF_n$ with
$\operatorname{des}(\alpha) = j$. For every $n \ge 1$, in the polynomial ring $\mathbb{N}[y]$,

$$\sum_{\alpha \in PF_n} y^{\operatorname{des}(\alpha)} = \sum_{j=0}^{n-1} d(n, j)\, y^j =
\sum_{\beta \in PF^{\uparrow}_n} \sum_{\pi} y^{\operatorname{des}(\pi)},$$

where, for each $\beta$, $\pi$ runs over the rearrangements of $\beta$: the sequences of length
$n$ with the same multiset of entries as $\beta$.

The paper prints the middle sum from $j = 1$; it is read from $j = 0$ (at $n = 1$ the printed
middle sum is $0$ while the other two sides are $1$). At $n = 0$ the left side is $1$ and the
middle sum is empty, so $n \ge 1$ is assumed, as in the paper.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 2 (pp. 4 and 7)
(`jis-2024-24.8.6-thm-2`; Theorem 2.1 in the preprint). -/
public theorem parkingFunction_descent_genFun (n : ℕ) (hn : 1 ≤ n) :
    ∑ f ∈ pfSet n, (Polynomial.X : Polynomial ℕ) ^ (desSet f).card =
      ∑ j ∈ Finset.range n,
        Polynomial.C ((pfSet n).filter (fun f => (desSet f).card = j)).card *
          Polynomial.X ^ j ∧
    ∑ j ∈ Finset.range n,
        Polynomial.C ((pfSet n).filter (fun f => (desSet f).card = j)).card *
          Polynomial.X ^ j =
      ∑ β ∈ ndpfSet n, ∑ w ∈ Finset.univ.filter
        (fun w : Fin n → Fin n => Finset.univ.val.map w = Finset.univ.val.map β),
          (Polynomial.X : Polynomial ℕ) ^ (desSet w).card := by
  let sets := (Finset.Ico 1 n).powerset
  have hsets (w : Fin n → Fin n) : desSet w ∈ sets := by
    apply Finset.mem_powerset.mpr
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨j, hij, _⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), hij ▸ j.isLt⟩
  have hdegrees (w : Fin n → Fin n) : (desSet w).card ∈ Finset.range n := by
    have h := Finset.card_le_card (Finset.mem_powerset.mp (hsets w))
    rw [Nat.card_Ico] at h
    exact Finset.mem_range.mpr (by omega)
  -- Group by the number of descents to obtain the middle polynomial.
  have hcount := sum_X_pow_fibers (s := pfSet n) (fun w _ => hdegrees w) id
  refine ⟨hcount, ?_⟩
  -- An exact descent set contributes the same monomial on both sides.
  calc
    _ = ∑ f ∈ pfSet n, (Polynomial.X : Polynomial ℕ) ^ (desSet f).card := hcount.symm
    _ = ∑ I ∈ sets, Polynomial.C ((pfSet n).filter (fun f => desSet f = I)).card *
          Polynomial.X ^ I.card := sum_X_pow_fibers (fun w _ => hsets w) Finset.card
    _ = ∑ I ∈ sets, ∑ β ∈ ndpfSet n, Polynomial.C (Finset.univ.filter
          (fun w : Fin n → Fin n => Finset.univ.val.map w = Finset.univ.val.map β ∧
            desSet w = I)).card * Polynomial.X ^ I.card := by
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [← sum_ndpf_multisetDescent_eq n I (Finset.mem_powerset.mp hI), map_sum, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      simpa only [Finset.filter_filter] using
        (sum_X_pow_fibers (s := Finset.univ.filter
          (fun w : Fin n → Fin n => Finset.univ.val.map w = Finset.univ.val.map β))
          (fun w _ => hsets w) Finset.card).symm

end MetaMathlibExt
