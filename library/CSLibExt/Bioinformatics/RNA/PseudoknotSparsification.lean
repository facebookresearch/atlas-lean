/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.SparseZuker

/-!
# Candidate sparsification of canonical pseudoknot recursions

Reeder and Giegerich's algorithm for minimum free energy structures with canonical pseudoknots
adds a table `K` to Zuker's recursions: `K(i, j)` is the least energy of a canonical pseudoknot
from `i` to `j`, made of two crossing helices with outer pairs `(i, i')` and `(j', j)`,
`i < j' < i' < j`, each stacked to its maximal length. Möhl, Salari, Will, Backofen and Sahinalp
restrict the minimization over `i'` to *candidates*, the positions that no smaller position
dominates, and show that the restriction does not change `K`.

The recursion is stated here over an abstract table `W` of the energies of the fragments between
the helices, the stacking lengths `d` and a pseudoknot energy `PKE` that depends only on the left
ends of the pairs. The energies lie in a linearly ordered additive commutative monoid with top,
such as `WithTop ℝ` with `⊤` for "no structure".

## Main definitions

* `pkScore`, `pkScoreC`: the score of a canonical pseudoknot, and the score with a free right end.
* `Dominates`, `IsCandidate`: domination between positions `i'`, and candidates.
* `knotPairs`, `knot`, `sparseKnot`: the index pairs `(j', i')` of the recursion, `K(i, j)` and
  the same minimum over candidates only.

## Main results

* `pkScore_le_of_dominates`: a dominated position scores no better, for every right end `j` whose
  helix at `j'` has the stacking length `b` of the domination, with the dominated position at most
  `j - b`.
* `sparseKnot_eq_knot`: restricting the minimum to candidates gives `K(i, j)`.
* `sparseKnot_eq_knot_extW`: the same for the exterior energy table `SparseZuker.extW` of the
  loop-based minimum free energy recursions.

## Implementation notes

* Positions are natural numbers, and `W x z` is the energy on the positions `x, …, z`. The two
  hypotheses on `W` are the concatenation inequality `W x z ≤ W x y + W (y + 1) z` for
  `x ≤ y < z` and `W (x + 1) x = 0` for the empty range.
* The index pairs of `K(i, j)` follow the order of a canonical pseudoknot, `i < j' < i' < j`,
  within the pseudo-code's ranges `j' + d j' j ≤ i' ≤ j - d j' j`.
* The candidate lists of the source's algorithm and its running time are not stated.

## References

* [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA structure
  prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
  algorithm: Eqs. (1)–(2), Definition 1, Lemma 1 and the pseudo-code)][mohl2010sparsification]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.PseudoknotSparsification

variable {α : Type*} [LinearOrderedAddCommMonoidWithTop α]

/-- **Score of a canonical pseudoknot.** Let energies take values in a linearly ordered additive
commutative monoid with a top element $\top$ (for free energies, $\mathbb{R} \cup \{\top\}$, with
$\top$ for "no structure"). Let $W(x, z)$ be the energy of the positions $x, \dots, z$, let
$d_{x,y}$ be the stacking length of the helix with outer pair $(x, y)$, and let
$\mathrm{PKE}(i, a, j', b)$ be the energy of a canonical pseudoknot whose helices start at $i$ and
$j'$ with stacking lengths $a$ and $b$; it depends only on the left ends of the pairs. The
canonical pseudoknot with outer pairs $(i, i')$ and $(j', j)$ scores

$$
\mathrm{score}(i, j', i', j) = \mathrm{PKE}(i, d_{i,i'}, j', d_{j',j})
  + W(i + d_{i,i'}, j' - 1) + W(j' + d_{j',j}, i' - d_{i,i'}) + W(i' + 1, j - d_{j',j}),
$$

with subtraction of natural numbers truncated at $0$.

Source: [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA
structure prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
algorithm, Eq. (2), with the four-argument pseudoknot energy of the paragraph before
Eq. (1))][mohl2010sparsification]. -/
def pkScore (W : ℕ → ℕ → α) (d : ℕ → ℕ → ℕ) (PKE : ℕ → ℕ → ℕ → ℕ → α) (i j' i' j : ℕ) : α :=
  PKE i (d i i') j' (d j' j) + W (i + d i i') (j' - 1) + W (j' + d j' j) (i' - d i i') +
    W (i' + 1) (j - d j' j)

/-- **Score with a free right end.** For an energy table $W$, stacking lengths $d$ and a
pseudoknot energy $\mathrm{PKE}$ as in `pkScore`, with values in a linearly ordered additive
commutative monoid with top, a stacking length $b$ of the helix at $j'$ and a position $c$,

$$
\mathrm{score}_c(i, j', i') = \mathrm{PKE}(i, d_{i,i'}, j', b) + W(i + d_{i,i'}, j' - 1)
  + W(j' + b, i' - d_{i,i'}) + W(i' + 1, c),
$$

with subtraction of natural numbers truncated at $0$: the score of `pkScore` with $b$ in place of
$d_{j',j}$ and the last fragment ending at $c$.

Source: [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA
structure prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
algorithm, Definition 1)][mohl2010sparsification]. -/
def pkScoreC (W : ℕ → ℕ → α) (d : ℕ → ℕ → ℕ) (PKE : ℕ → ℕ → ℕ → ℕ → α) (i j' b i' c : ℕ) : α :=
  PKE i (d i i') j' b + W (i + d i i') (j' - 1) + W (j' + b) (i' - d i i') + W (i' + 1) c

/-- **Domination.** For an energy table $W$, stacking lengths $d$ and a pseudoknot energy
$\mathrm{PKE}$ as in `pkScore`, with values in a linearly ordered additive commutative monoid with
top, and a stacking length $b$, the position $i'_1$ dominates $i'_2$ with respect to $(i, j', b)$
when $i < j' < i'_1 < i'_2$, $j' + b \le i'_1$ and

$$
\mathrm{score}_{i'_2}(i, j', i'_1) \le \mathrm{score}_{i'_2}(i, j', i'_2),
$$

for the scores of `pkScoreC` with the stacking length $b$.

Source: [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA
structure prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
algorithm, Definition 1)][mohl2010sparsification]. -/
def Dominates (W : ℕ → ℕ → α) (d : ℕ → ℕ → ℕ) (PKE : ℕ → ℕ → ℕ → ℕ → α)
    (i j' b i₁ i₂ : ℕ) : Prop :=
  i < j' ∧ j' < i₁ ∧ i₁ < i₂ ∧ j' + b ≤ i₁ ∧
    pkScoreC W d PKE i j' b i₁ i₂ ≤ pkScoreC W d PKE i j' b i₂ i₂

instance instDecidableDominates (W : ℕ → ℕ → α) (d : ℕ → ℕ → ℕ) (PKE : ℕ → ℕ → ℕ → ℕ → α)
    (i j' b i₁ i₂ : ℕ) : Decidable (Dominates W d PKE i j' b i₁ i₂) := by
  unfold Dominates; infer_instance

/-- **Candidate.** For an energy table $W$, stacking lengths $d$ and a pseudoknot energy
$\mathrm{PKE}$ as in `pkScore`, the position $i'$ is a candidate with respect to $(i, j', b)$ when
no position dominates it (`Dominates`).

Source: [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA
structure prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
algorithm, Definition 1)][mohl2010sparsification]. -/
def IsCandidate (W : ℕ → ℕ → α) (d : ℕ → ℕ → ℕ) (PKE : ℕ → ℕ → ℕ → ℕ → α)
    (i j' b i' : ℕ) : Prop :=
  ∀ i₁ < i', ¬ Dominates W d PKE i j' b i₁ i'

instance instDecidableIsCandidate (W : ℕ → ℕ → α) (d : ℕ → ℕ → ℕ) (PKE : ℕ → ℕ → ℕ → ℕ → α)
    (i j' b i' : ℕ) : Decidable (IsCandidate W d PKE i j' b i') := by
  unfold IsCandidate; infer_instance

/-- **Index pairs of the recursion.** For stacking lengths $d$ and positions $i$, $j$, the pairs
$(j', i')$ with $i < j' < i' < j$ and $j' + d_{j',j} \le i' \le j - d_{j',j}$ (subtraction
truncated at $0$).

Source: [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA
structure prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
algorithm, the definition of canonical pseudoknots and the pseudo-code, lines 7 and
9)][mohl2010sparsification]. -/
def knotPairs (d : ℕ → ℕ → ℕ) (i j : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioo i j) ×ˢ (Finset.Ioo i j)).filter fun p =>
    p.1 < p.2 ∧ p.1 + d p.1 j ≤ p.2 ∧ p.2 ≤ j - d p.1 j

/-- **Best canonical pseudoknot.** For an energy table $W$, stacking lengths $d$ and a pseudoknot
energy $\mathrm{PKE}$ as in `pkScore`, with values in a linearly ordered additive commutative
monoid with a top element $\top$,

$$
K(i, j) = \min_{(j', i')} \mathrm{score}(i, j', i', j)
$$

over the index pairs $(j', i')$ with $i < j' < i' < j$ and $j' + d_{j',j} \le i' \le j - d_{j',j}$
(`knotPairs`), and $\top$ when there are none.

Source: [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA
structure prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
algorithm, Eq. (1), with the order of the definition of canonical pseudoknots, and the index
ranges and the initial value of the pseudo-code, lines 6, 7 and 9)][mohl2010sparsification]. -/
def knot (W : ℕ → ℕ → α) (d : ℕ → ℕ → ℕ) (PKE : ℕ → ℕ → ℕ → ℕ → α) (i j : ℕ) : α :=
  (knotPairs d i j).inf fun p => pkScore W d PKE i p.1 p.2 j

/-- **Minimum over candidates.** For an energy table $W$, stacking lengths $d$ and a pseudoknot
energy $\mathrm{PKE}$ as in `pkScore`, with values in a linearly ordered additive commutative
monoid with a top element $\top$, the minimum of $\mathrm{score}(i, j', i', j)$ over the index
pairs $(j', i')$ with $i < j' < i' < j$ and $j' + d_{j',j} \le i' \le j - d_{j',j}$ (`knotPairs`)
for which $i'$ is a candidate with respect to $(i, j', d_{j',j})$ (`IsCandidate`), and $\top$
when there are none.

Source: [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA
structure prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
algorithm, the pseudo-code, lines 16–20)][mohl2010sparsification]. -/
def sparseKnot (W : ℕ → ℕ → α) (d : ℕ → ℕ → ℕ) (PKE : ℕ → ℕ → ℕ → ℕ → α) (i j : ℕ) : α :=
  ((knotPairs d i j).filter fun p => IsCandidate W d PKE i p.1 (d p.1 j) p.2).inf
    fun p => pkScore W d PKE i p.1 p.2 j

variable {W : ℕ → ℕ → α} {d : ℕ → ℕ → ℕ} {PKE : ℕ → ℕ → ℕ → ℕ → α}

/-- **Dominated positions score no better.** Let $W(x, z)$ be energies of the positions
$x, \dots, z$, with values in a linearly ordered additive commutative monoid with top, such that
$W(x, z) \le W(x, y) + W(y + 1, z)$ for $x \le y < z$ and $W(x + 1, x) = 0$, and let $d$ and
$\mathrm{PKE}$ be as in `pkScore`. If $i'_1$ dominates $i'_2$ with respect to $(i, j', b)$, then
for every $j$ with $d_{j',j} = b$ and $i'_2 \le j - b$,

$$
\mathrm{score}(i, j', i'_1, j) \le \mathrm{score}(i, j', i'_2, j).
$$

Source: [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA
structure prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
algorithm, Lemma 1)][mohl2010sparsification]. -/
theorem pkScore_le_of_dominates (hW : ∀ x y z, x ≤ y → y < z → W x z ≤ W x y + W (y + 1) z)
    (h0 : ∀ x, W (x + 1) x = 0) {i j' b i₁ i₂ j : ℕ} (hdom : Dominates W d PKE i j' b i₁ i₂)
    (hb : d j' j = b) (hj : i₂ ≤ j - b) :
    pkScore W d PKE i j' i₁ j ≤ pkScore W d PKE i j' i₂ j := by
  obtain ⟨-, -, h12, -, hle⟩ := hdom
  have key : W (i₁ + 1) (j - b) ≤ W (i₁ + 1) i₂ + W (i₂ + 1) (j - b) := by
    rcases hj.lt_or_eq with h | h
    · exact hW _ _ _ (by omega) h
    · rw [← h, h0 i₂, add_zero]
  simp only [pkScore, hb]
  unfold pkScoreC at hle
  rw [h0 i₂, add_zero] at hle
  set P₁ := PKE i (d i i₁) j' b + W (i + d i i₁) (j' - 1) + W (j' + b) (i₁ - d i i₁)
  set P₂ := PKE i (d i i₂) j' b + W (i + d i i₂) (j' - 1) + W (j' + b) (i₂ - d i i₂)
  calc P₁ + W (i₁ + 1) (j - b) ≤ P₁ + (W (i₁ + 1) i₂ + W (i₂ + 1) (j - b)) := by gcongr
    _ = (P₁ + W (i₁ + 1) i₂) + W (i₂ + 1) (j - b) := (add_assoc _ _ _).symm
    _ ≤ P₂ + W (i₂ + 1) (j - b) := by gcongr

-- Every index pair is matched by one with a candidate that scores no worse.
private theorem exists_candidate_le (hW : ∀ x y z, x ≤ y → y < z → W x z ≤ W x y + W (y + 1) z)
    (h0 : ∀ x, W (x + 1) x = 0) (i j : ℕ) :
    ∀ (n : ℕ) (p : ℕ × ℕ), p.2 = n → p ∈ knotPairs d i j →
      ∃ q ∈ (knotPairs d i j).filter (fun p => IsCandidate W d PKE i p.1 (d p.1 j) p.2),
        pkScore W d PKE i q.1 q.2 j ≤ pkScore W d PKE i p.1 p.2 j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn hp
    by_cases hc : IsCandidate W d PKE i p.1 (d p.1 j) p.2
    · exact ⟨p, Finset.mem_filter.2 ⟨hp, hc⟩, le_rfl⟩
    · simp only [IsCandidate, not_forall, not_not] at hc
      obtain ⟨i₁, hi₁, hdom⟩ := hc
      have hp' := hp
      simp only [knotPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hp'
      have hdom' := hdom
      obtain ⟨-, hj'i₁, -, hb₁, -⟩ := hdom'
      have hmem : (p.1, i₁) ∈ knotPairs d i j := by
        simp only [knotPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
        omega
      obtain ⟨q, hq, hle⟩ := ih i₁ (by omega) (p.1, i₁) rfl hmem
      exact ⟨q, hq, hle.trans (pkScore_le_of_dominates hW h0 hdom rfl hp'.2.2.2)⟩

/-- **The minimum may be restricted to candidates.** Let $W(x, z)$ be energies of the positions
$x, \dots, z$, with values in a linearly ordered additive commutative monoid with a top element
$\top$, such that $W(x, z) \le W(x, y) + W(y + 1, z)$ for $x \le y < z$ and $W(x + 1, x) = 0$,
and let $d$ and $\mathrm{PKE}$ be as in `pkScore`. Then for all positions $i$ and $j$, the minimum
of $\mathrm{score}(i, j', i', j)$ over the index pairs $(j', i')$ with $i < j' < i' < j$ and
$j' + d_{j',j} \le i' \le j - d_{j',j}$ (`knotPairs`) with $i'$ a candidate with respect to
$(i, j', d_{j',j})$ is $K(i, j)$ (`knot`); both are $\top$ when there are no such pairs.

Source: [M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, *Sparsification of RNA
structure prediction including pseudoknots* (Methods, Sparsification of the Reeder and Giegerich
algorithm, Lemma 1 and the paragraph before it)][mohl2010sparsification]. -/
theorem sparseKnot_eq_knot (hW : ∀ x y z, x ≤ y → y < z → W x z ≤ W x y + W (y + 1) z)
    (h0 : ∀ x, W (x + 1) x = 0) (i j : ℕ) :
    sparseKnot W d PKE i j = knot W d PKE i j := by
  refine le_antisymm (Finset.le_inf fun p hp => ?_) (Finset.inf_mono (Finset.filter_subset _ _))
  obtain ⟨q, hq, hle⟩ := exists_candidate_le hW h0 i j p.2 p rfl hp
  exact (Finset.inf_le hq).trans hle

/-- **Candidates for the loop-based exterior table.** Let $V$ be a table of closed-structure
energies with values in a linearly ordered additive commutative monoid with top, and let $W(x, z)$
be the exterior energy on the positions $x, \dots, z$ of the loop-based minimum free energy
recursions (`SparseZuker.extW`). Then for all stacking lengths $d$, pseudoknot energies
$\mathrm{PKE}$ as in `pkScore` and positions $i$, $j$, the minimum over candidates (`sparseKnot`)
is $K(i, j)$ (`knot`).

Source: derived here. -/
theorem sparseKnot_eq_knot_extW (V : ℕ → ℕ → α) (d : ℕ → ℕ → ℕ) (PKE : ℕ → ℕ → ℕ → ℕ → α)
    (i j : ℕ) :
    sparseKnot (fun x z => SparseZuker.extW V x (z + 1 - x)) d PKE i j =
      knot (fun x z => SparseZuker.extW V x (z + 1 - x)) d PKE i j := by
  refine sparseKnot_eq_knot (fun x y z hxy hyz => ?_) (fun x => ?_) i j
  · have h := SparseZuker.extW_le_add V x (y + 1 - x) (z - y) (by omega) (by omega)
    have e1 : y + 1 - x + (z - y) = z + 1 - x := by omega
    have e2 : x + (y + 1 - x) = y + 1 := by omega
    have e3 : z + 1 - (y + 1) = z - y := by omega
    rw [e1, e2] at h
    simpa only [e3] using h
  · simp [SparseZuker.extW_eq]

end Cslib.Bioinformatics.RNA.PseudoknotSparsification
