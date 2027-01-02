/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Words.WordCounting

/-!
# Universal sets of words of a fixed length

Fix a window size `w` and a word length `k`. A set `U` of words of length `k` over an alphabet `α`
is universal when every word of length `w + k - 1`, which has the `w` factors of length `k`
starting at `0, …, w - 1`, has one of them in `U`. The source introduces universal sets as sets of
nodes of the de Bruijn graph of order `k` that meet every path of `w` nodes and gives this string
form as an equivalent definition. The least size of a universal set is written `β_w(D_{k,σ})` for
an alphabet of size `σ`.

A double count of the pairs (word of length `w + k - 1`, start of a factor in `U`) shows that a
universal set has at least `σ ^ k / w` elements.

## Main definitions

* `factorAt s k x h`: the factor of length `k` of a word `s` starting at position `x`.
* `IsUniversalSet w U`: every word of length `w + k - 1` has a factor of length `k` in `U`.
* `minUniversalSize α w k`: the least size `β_w(D_{k,σ})` of a universal set.

## Main results

* `card_filter_factorAt_mem`: for a set `U` of words of length `k` and a start `x` with
  `x + k ≤ n`, exactly `|U| σ ^ (n - k)` words of length `n` have their factor at `x` in `U`.
* `isUniversalSet_univ` and `exists_card_eq_minUniversalSize`: for `w ≥ 1` the set of all words
  is universal, and some universal set has size `β_w(D_{k,σ})`.
* `pow_card_le_mul_card`: for `w ≥ 1` and a nonempty finite alphabet, every universal set `U`
  satisfies `σ ^ k ≤ w |U|`.
* `pow_div_le_minUniversalSize` (Proposition 1 of the source): `β_w(D_{k,σ}) ≥ σ ^ k / w`.

## References

* G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
  *Bioinformatics* 34(13) (2018) i13–i22, Sections 2.1.1 and 2.1.5 and Proposition 1 of
  Section 3.1. https://doi.org/10.1093/bioinformatics/bty258
-/

namespace MetaMathlibExt.Words

open Finset

variable {α : Type*}

@[expose] public section

/-- **Factor of a word at a start.** For a word `s : Fin n → α` of length `n`, a length `k` and a
start `x` with `x + k ≤ n`, this is the factor `s[x..x+k)` of length `k`, the map
`j ↦ s (x + j)` on `Fin k`. Positions start at `0`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.1 (the substring `S[i, ℓ]` of length `ℓ`
starting at position `i`). https://doi.org/10.1093/bioinformatics/bty258 -/
def factorAt {n : ℕ} (s : Fin n → α) (k x : ℕ) (h : x + k ≤ n) : Fin k → α :=
  fun j => s ⟨x + j, by have := j.2; omega⟩

/-- **Universal set of words.** For a window size `w` and a finite set `U` of words of length `k`,
`U` is universal when every word `s` of length `w + k - 1` has a factor of length `k` in `U`:
there is a start `x` with `x + k ≤ w + k - 1` and `factorAt s k x _ ∈ U`. For `w ≥ 1` the starts
are `0, …, w - 1`. The length `w + k - 1` uses truncated subtraction of natural numbers.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.5 (universal sets: every string of length
`k + w − 1` contains a substring of length `k` from the set).
https://doi.org/10.1093/bioinformatics/bty258 -/
def IsUniversalSet (w : ℕ) {k : ℕ} (U : Finset (Fin k → α)) : Prop :=
  ∀ s : Fin (w + k - 1) → α, ∃ x, ∃ h : x + k ≤ w + k - 1, factorAt s k x h ∈ U

/-- **Minimum size of a universal set.** For an alphabet `α`, a window size `w` and a word length
`k`, `minUniversalSize α w k`, written `β_w(D_{k,σ})` in the source, is the least cardinality of a
universal set of words of length `k` over `α`: the `sInf` of the set of these cardinalities. When
no set is universal, Lean's convention `sInf ∅ = 0` gives `0`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 3.1 (the minimum size `β_w(G)` of a universal
set, before Proposition 1). https://doi.org/10.1093/bioinformatics/bty258 -/
noncomputable def minUniversalSize (α : Type*) (w k : ℕ) : ℕ :=
  sInf {n | ∃ U : Finset (Fin k → α), IsUniversalSet w U ∧ U.card = n}

end

/-- **Number of words with a prescribed factor.** For a finite alphabet `α` of size `σ`, a set
`U` of words of length `k` and a start `x` with `x + k ≤ n`, the number of words `s` of length `n`
whose factor `factorAt s k x _` lies in `U` is `|U| σ ^ (n - k)`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, proof of Lemma 1 in Section 3.1 (each `k`-mer occurs
`σ ^ (ℓ - k)` times). https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem card_filter_factorAt_mem [Fintype α] [DecidableEq α] {n k x : ℕ} (h : x + k ≤ n)
    (U : Finset (Fin k → α)) :
    (univ.filter fun s : Fin n → α => factorAt s k x h ∈ U).card =
      U.card * Fintype.card α ^ (n - k) := by
  let e : Fin k ↪ Fin n := ⟨fun j => ⟨x + j, by have := j.2; omega⟩, fun a b hab => by
    simp only [Fin.mk.injEq] at hab
    exact Fin.ext (by omega)⟩
  have hcount := WordCounting.sum_comp_embedding e (fun c : Fin k → α => if c ∈ U then 1 else 0)
  rw [sum_boole, sum_boole, filter_mem_eq_inter, univ_inter, mul_comm] at hcount
  exact_mod_cast hcount

/-- **The set of all words is universal.** For a finite alphabet, a window size `w ≥ 1` and a
word length `k`, the set of all words of length `k` is universal: the factor at start `0` of every
word of length `w + k - 1` belongs to it.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.5 (universal sets).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem isUniversalSet_univ [Fintype α] {w : ℕ} (hw : 0 < w) (k : ℕ) :
    IsUniversalSet w (univ : Finset (Fin k → α)) :=
  fun _ => ⟨0, by omega, Finset.mem_univ _⟩

/-- **A universal set bounds the minimum size.** For every window size `w`, word length `k` and
universal set `U` of words of length `k`, `β_w(D_{k,σ}) ≤ |U|`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 3.1 (the minimum size `β_w(G)` of a universal
set). https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem minUniversalSize_le {w k : ℕ} {U : Finset (Fin k → α)} (hU : IsUniversalSet w U) :
    minUniversalSize α w k ≤ U.card :=
  Nat.sInf_le ⟨U, hU, rfl⟩

/-- **A universal set of minimum size exists.** For a finite alphabet, a window size `w ≥ 1` and a
word length `k`, some universal set `U` of words of length `k` has `|U| = β_w(D_{k,σ})`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, proof of Proposition 1 in Section 3.1 ("let `U` be a
universal set of minimum size"). https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem exists_card_eq_minUniversalSize [Finite α] {w : ℕ} (hw : 0 < w) (k : ℕ) :
    ∃ U : Finset (Fin k → α), IsUniversalSet w U ∧ U.card = minUniversalSize α w k := by
  have := Fintype.ofFinite α
  exact Nat.sInf_mem (s := {n | ∃ U : Finset (Fin k → α), IsUniversalSet w U ∧ U.card = n})
    ⟨_, univ, isUniversalSet_univ hw k, rfl⟩

/-- **Size bound for universal sets.** For a nonempty finite alphabet of size `σ`, a window size
`w ≥ 1`, a word length `k` and a universal set `U` of words of length `k`, `σ ^ k ≤ w |U|`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Proposition 1 and its proof in Section 3.1.
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem pow_card_le_mul_card [Fintype α] [Nonempty α] {w k : ℕ} (hw : 0 < w)
    {U : Finset (Fin k → α)} (hU : IsUniversalSet w U) :
    Fintype.card α ^ k ≤ w * U.card := by
  classical
  let n := w + k - 1
  let A (x : Fin w) := univ.filter fun s : Fin n → α => factorAt s k x (by omega) ∈ U
  have hcover : univ ⊆ univ.biUnion A := by
    intro s _
    obtain ⟨x, hx, hxU⟩ := hU s
    exact mem_biUnion.mpr ⟨⟨x, by omega⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hxU⟩⟩
  have hsize : ∀ x ∈ univ, (A x).card ≤ U.card * Fintype.card α ^ (n - k) :=
    fun x _ => (card_filter_factorAt_mem (n := n) (x := x) (by omega) U).le
  have hpos : 0 < Fintype.card α ^ (n - k) := pow_pos Fintype.card_pos _
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← pow_add, Nat.add_sub_of_le (show k ≤ n by omega), mul_assoc]
  simpa only [card_univ, Fintype.card_pi_const, Fintype.card_fin] using
    (card_le_card hcover).trans (card_biUnion_le_card_mul univ A _ hsize)

/-- **Lower bound on the minimum size of a universal set.** For a nonempty finite alphabet of size
`σ`, a window size `w ≥ 1` and every word length `k`, `β_w(D_{k,σ}) ≥ σ ^ k / w`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Proposition 1 in Section 3.1, Eq. (2).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem pow_div_le_minUniversalSize [Fintype α] [Nonempty α] {w : ℕ} (hw : 0 < w)
    (k : ℕ) : (Fintype.card α : ℝ) ^ k / w ≤ minUniversalSize α w k := by
  obtain ⟨U, hU, hcard⟩ := exists_card_eq_minUniversalSize (α := α) hw k
  have h := pow_card_le_mul_card hw hU
  rw [hcard] at h
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [div_le_iff₀ hw']
  have : ((Fintype.card α ^ k : ℕ) : ℝ) ≤ ((w * minUniversalSize α w k : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at this
  linarith

end MetaMathlibExt.Words
