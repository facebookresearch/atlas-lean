/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vandermonde-type convolution for S-restricted weighted compositions

Source: Steffen Eger, *Restricted Weighted Integer Compositions and Extended
Binomial Coefficients*, Journal of Integer Sequences 16 (2013), Article 13.5.4:
<https://cs.uwaterloo.ca/journals/JIS/VOL16/Eger/eger6.tex>.
Primary-source SHA-256:
`5c71bf597c6a2a87343e5612aa3c1dc7d435c66305d871a41850c27803971b3b`.
Definition `d_{S,f}` (lines 278–290); Vandermonde lemma and coefficient proof
(lines 431–505); direct combinatorial split at the first `j` parts
(lines 1433–1456).

Canonical source identifiers: concept `jis_sem_2ade353e04d8b61cffa56696`,
statement `jis_b88b976b121b187052834c84`.

The statement generalizes the paper's weight function from `S → R` to `ℕ → R`;
only values on `S` occur, so this is faithful.
-/

open scoped BigOperators

namespace MathlibExt.Combinatorics.Enumerative

@[expose]
public section

/-- **Restricted weighted composition count.** Let $R$ be a commutative ring, $S$ a finite set
of natural numbers and $f \colon \mathbb{N} \to R$ a weight function. For natural numbers $n$
and $k$, $d_{S,f}(n, k)$ is the sum, over all $k$-tuples $(\pi_1, \dots, \pi_k)$ of natural
numbers with every $\pi_i \in S$ and $\pi_1 + \dots + \pi_k = n$, of the weight
$f(\pi_1) \cdots f(\pi_k)$.

Since every part of a composition of $n$ is at most $n$, the tuples range over the finite set
of maps from $\{0, \dots, k-1\}$ to $\{0, \dots, n\}$. -/
noncomputable def sRestrictedWeightedCompositionCount {R : Type*} [CommRing R]
    (S : Finset ℕ) (f : ℕ → R) (n k : ℕ) : R := by
  classical
  exact ∑ π ∈ Finset.univ.filter
    (fun π : Fin k → Fin (n + 1) => (∀ i, (π i : ℕ) ∈ S) ∧ ∑ i, (π i : ℕ) = n),
      ∏ i, f (π i)

/-- **Vandermonde convolution for restricted weighted compositions.** Let $R$ be a commutative
ring, $S$ a finite set of natural numbers and $f \colon \mathbb{N} \to R$ a weight function, and
write $d_{S,f}(n, k)$ for the weighted count of $S$-restricted $f$-weighted compositions of $n$
with $k$ parts. Then for all natural numbers $n$, $k$ and $j$ with $j \le k$,

$$d_{S,f}(n, k) = \sum_{m=0}^{n} d_{S,f}(m, j) \, d_{S,f}(n - m, k - j).$$
-/
public theorem vandermondeTypeConvolutionForSRestrictedWeightedCompositions
    {R : Type*} [CommRing R]
    (S : Finset ℕ) (f : ℕ → R) (n k j : ℕ) (hj : j ≤ k) :
    sRestrictedWeightedCompositionCount S f n k =
      ∑ m ∈ Finset.range (n + 1),
        sRestrictedWeightedCompositionCount S f m j *
          sRestrictedWeightedCompositionCount S f (n - m) (k - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  classical
  unfold sRestrictedWeightedCompositionCount
  -- The parts of a composition of `mm ≤ n` may be taken in `Fin (n + 1)` instead of `Fin (mm + 1)`.
  have hcount : ∀ kk mm : ℕ, mm ≤ n →
      (∑ τ : Fin kk → Fin (mm + 1) with (∀ i, (τ i : ℕ) ∈ S) ∧ ∑ i, (τ i : ℕ) = mm,
        ∏ i, f (τ i)) =
      ∑ σ : Fin kk → Fin (n + 1) with (∀ i, (σ i : ℕ) ∈ S) ∧ ∑ i, (σ i : ℕ) = mm,
        ∏ i, f (σ i) := by
    intro kk mm hm
    refine Finset.sum_bij (fun τ _ i => Fin.castLE (Nat.succ_le_succ hm) (τ i)) (by simp)
      (fun τ₁ _ τ₂ _ h => funext fun i => Fin.castLE_injective _ (congrFun h i)) ?_ (by simp)
    intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    have hle : ∀ i, (σ i : ℕ) < mm + 1 := fun i => Nat.lt_succ_of_le <|
      (Finset.single_le_sum (fun x _ => Nat.zero_le (σ x : ℕ)) (Finset.mem_univ i)).trans_eq hσ'.2
    exact ⟨fun i => ⟨σ i, hle i⟩, by simpa using hσ', rfl⟩
  -- Split a composition into its first `j` and last `d` parts, and group by the sum of the first.
  rw [Finset.sum_filter, ← (Fin.appendEquiv j d).sum_comp, ← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
      (g := fun p => ∑ i, (p.1 i : ℕ))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    rw [hcount j m (by omega), hcount d (n - m) (by omega), Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun p _ => by simp [Fin.prod_univ_add]
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Fin.appendEquiv_apply, Fin.forall_fin_add, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right]
    grind
  · intro p hp
    simp only [Finset.mem_filter, Fin.appendEquiv_apply, Fin.sum_univ_add, Fin.append_left] at hp
    exact Finset.mem_range.mpr (by omega)

end

end MathlibExt.Combinatorics.Enumerative
