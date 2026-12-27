/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Vector.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Tauto
import MathlibExt.Combinatorics.BinomialPowerBounds

/-!
# Information-theoretic lower bounds for k-mer set representations

Let `S` be a set of `n` distinct `k`-mers over an alphabet of size `σ`, a subset of the
universe `Σ^k` (`kmerUniverse`) of size `σ^k`. A *membership data structure*
(`IsMembershipStructure`) answers, for every `k`-mer `x`, whether `x ∈ S`; a *navigational data
structure* (`IsNavigationalStructure`) answers, for `x ∈ S`, which of the one-character extensions
of `x` (`extensions`: `σ` forward and `σ` backward, not necessarily distinct) lie in `S`, that is,
for `k ≥ 1`, the neighbours of `x` in the node-centric de Bruijn graph of `S`
(`mem_extensions_inter_iff`, with the base `CompactedDeBruijn.deBruijnAdj`). Both consist of a
constructor mapping `S` to a bit string and a query that reads only that bit string.

## Main results

* Membership: with `L(n, k) = log₂ C(σ^k, n)` (`membershipBound`), a structure that stores every
  `n`-set in exactly `b` bits has `C(σ^k, n) ≤ 2 ^ b` and `L(n, k) ≤ b`
  (`choose_le_two_pow_of_isMembershipStructure`, `membershipBound_le_of_isMembershipStructure`);
  with variable-length bit strings and `n ≤ σ^k`, some `n`-set takes at least `⌊L(n, k)⌋` bits
  (`exists_log_choose_le_length_of_isMembershipStructure`).
* `n log₂ (σ^k / n) ≤ L(n, k) ≤ n log₂ (σ^k / n) + n log₂ e` for `n ≤ σ^k`
  (`membershipBound_bounds`), `0 ≤ log₂ (σ^k / n) ≤ k log₂ σ` for `1 ≤ n ≤ σ^k`
  (`logb_density_bounds`), and, for `σ ≥ 2`, `L(n, k) = Θ(n k)` for exponentially sparse sets,
  `n = O(σ^{k (1 - ε)})` with `ε > 0` (`membershipBound_isTheta`).
* Navigational, `σ = 4`: for every `ε > 0` there is a `k` such that every navigational structure
  stores some nonempty set `S` of `k`-mers in at least `(c - ε) |S|` bits, where
  `c = 8 - 3 log₂ 3 ≈ 3.245` (`navigationalConstant`,
  `exists_le_length_of_isNavigationalStructure`); hence `3.24 |S|` bits
  (`three_point_two_four_lt_navigationalConstant`, `exists_three_point_two_four_le_length`).
* Linear sets (`IsLinear`: the `k`-mers of a string whose `(k - 1)`-mers are pairwise
  distinct), whose de Bruijn graph, for `k ≥ 1` and a nonempty set, is a single unitig
  (`IsLinear.exists_isUnitig`, with the base `CompactedDeBruijn.IsUnitig`): for `σ ≥ 2` and
  `n ≥ 1`, a navigational structure for linear sets (`IsLinearNavigationalStructure`) stores some
  linear set of `n` `(n + 1)`-mers in at least `⌊log₂ σ^{n - 1}⌋` bits, `2n - 2` bits for
  `σ = 4`, so `2n (1 - ε)` bits once `n ε ≥ 1`, and for every `ε > 0` some `n ≥ 1` needs them
  (`exists_log_le_length_of_isLinearNavigationalStructure`,
  `exists_two_mul_sub_two_le_length_of_isLinearNavigationalStructure`,
  `exists_le_length_of_isLinearNavigationalStructure`).

All bounds are worst-case: the structure may use fewer bits on other sets. The navigational
witnesses are the forest family of Chikhi et al. (2015): for `k = 2ℓ` and `m = 4^{ℓ - 1}`,
`m` roots `A^ℓ T β` and, at each level, `m` of the `4m` forward extensions of the previous
level, `C(4m, m) ^ ℓ` sets of `m (ℓ + 1)` `k`-mers that one query on a common `k`-mer tells
apart. The linear witnesses here have `k = n + 1`.

Not covered: the upper bounds (the Conway–Bromage structure that asymptotically meets
`L(n, k)`, and the practical structures that beat the worst-case bounds on real data).

## References

* R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
  sequences*, ACM Comput. Surv. 54(1) (2022), <https://doi.org/10.1145/3445967>
  (arXiv:1903.12312v4), Sections 2, 4 and 6.
* R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the representation of
  de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352,
  <https://doi.org/10.1089/cmb.2014.0160> (arXiv:1401.5383v4), Sections 3–6.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KmerSetLowerBounds

open Finset Real Filter Asymptotics
open Cslib.Bioinformatics.Assembly.DeBruijn Cslib.Bioinformatics.Assembly.CompactedDeBruijn

section Setting

variable {α : Type*} [Fintype α]

/-- **Universe of `k`-mers.** For a finite alphabet `α` and `k : ℕ`, the finite set of all
words of length `k` over `α` (the universe `Σ^k`), as lists.

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 3. -/
def kmerUniverse (α : Type*) [Fintype α] (k : ℕ) : Finset (List α) :=
  (univ : Finset (List.Vector α k)).map ⟨List.Vector.toList, List.Vector.toList_injective⟩

theorem mem_kmerUniverse {k : ℕ} {w : List α} : w ∈ kmerUniverse α k ↔ w.length = k := by
  simp only [kmerUniverse, Finset.mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v, rfl⟩
    exact v.toList_length
  · intro h
    exact ⟨⟨w, h⟩, List.Vector.toList_mk w h⟩

theorem card_kmerUniverse (k : ℕ) : (kmerUniverse α k).card = Fintype.card α ^ k := by
  rw [kmerUniverse, Finset.card_map, Finset.card_univ, card_vector]

variable [DecidableEq α]

/-- **Forward extensions of a word.** For a word `x`, the words `x[2..] · a` for the letters
`a`: drop the first letter of `x` and append `a`. For a `k`-mer `x` with `k ≥ 1` these are the
`σ` potential out-neighbours of `x` in a node-centric de Bruijn graph.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 2 (the `forward(x, a)` operation). -/
def extForward (x : List α) : Finset (List α) :=
  univ.image fun a => x.tail ++ [a]

/-- **Backward extensions of a word.** For a word `x`, the words `a · x[..k-1]` for the letters
`a`: drop the last letter of `x` and prepend `a`. For a `k`-mer `x` with `k ≥ 1` these are the
`σ` potential in-neighbours of `x` in a node-centric de Bruijn graph.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 2 (the `backward(x, a)` operation). -/
def extBackward (x : List α) : Finset (List α) :=
  univ.image fun a => a :: x.dropLast

/-- **The one-character extensions of a word (`σ` forward and `σ` backward, not necessarily
distinct).** The union of the forward extensions `extForward x` and the backward extensions
`extBackward x` (`ext(x)` in the source).

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 3. -/
def extensions (x : List α) : Finset (List α) :=
  extForward x ∪ extBackward x

/-- **Extensions in `S` are the de Bruijn neighbours.** Let `k ≥ 1`, let `S` be a set of
`k`-mers and `x ∈ S`. A word `y` is a one-character extension of `x` lying in `S` exactly when
`y` is an out-neighbour or an in-neighbour of `x` in the node-centric de Bruijn graph of `S`
(the base `CompactedDeBruijn.deBruijnAdj`, whose edges `u → v` have `u[2..] = v[..k-1]`). -/
theorem mem_extensions_inter_iff {k : ℕ} (hk : 1 ≤ k) {S : Finset (List α)}
    (hS : S ⊆ kmerUniverse α k) {x y : List α} (hx : x ∈ S) :
    y ∈ extensions x ∩ S ↔ deBruijnAdj S x y ∨ deBruijnAdj S y x := by
  simp only [extensions, extForward, extBackward, mem_inter, mem_union, mem_image, mem_univ,
    true_and, deBruijnAdj, kmerEdge]
  constructor
  · rintro ⟨h | h, hy⟩
    · obtain ⟨a, rfl⟩ := h
      exact Or.inl ⟨hx, hy, by simp⟩
    · obtain ⟨a, rfl⟩ := h
      exact Or.inr ⟨hy, hx, by simp⟩
  · rintro (⟨-, hy, h⟩ | ⟨hy, -, h⟩)
    · have hlen : y.length = k := mem_kmerUniverse.mp (hS hy)
      have hne : y ≠ [] := by
        intro h0
        rw [h0] at hlen
        simp at hlen
        omega
      refine ⟨Or.inl ⟨y.getLast hne, ?_⟩, hy⟩
      rw [h]
      exact List.dropLast_append_getLast hne
    · have hlen : y.length = k := mem_kmerUniverse.mp (hS hy)
      have hne : y ≠ [] := by
        intro h0
        rw [h0] at hlen
        simp at hlen
        omega
      refine ⟨Or.inr ⟨y.head hne, ?_⟩, hy⟩
      rw [← h]
      exact List.cons_head_tail hne

end Setting

section Structures

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Membership data structure for `k`-mer sets.** A constructor `const`, mapping a set of
`k`-mers to a bit string, and a query `mem`, mapping a bit string and a `k`-mer to a Boolean,
such that for every set `S ⊆ Σ^k` and every `k`-mer `x ∈ Σ^k`, `mem (const S) x` is `true`
exactly when `x ∈ S` (membership is answered without errors).

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 4. -/
def IsMembershipStructure (k : ℕ) (const : Finset (List α) → List Bool)
    (mem : List Bool → List α → Bool) : Prop :=
  ∀ S ⊆ kmerUniverse α k, ∀ x ∈ kmerUniverse α k, mem (const S) x = true ↔ x ∈ S

/-- **Navigational data structure for `k`-mer sets.** A constructor `const`, mapping a set of
`k`-mers to a bit string, and a query `neighb`, mapping a bit string and a `k`-mer to a set of
`k`-mers, such that for every set `S ⊆ Σ^k` and every `x ∈ S`, `neighb (const S) x` is the set
of one-character extensions of `x` that lie in `S` (`extensions x ∩ S`, for `k ≥ 1` the neighbours
of `x` in the node-centric de Bruijn graph of `S`, by `mem_extensions_inter_iff`). Nothing is
required of `neighb (const S) x` for `x ∉ S`.

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 4. -/
def IsNavigationalStructure (k : ℕ) (const : Finset (List α) → List Bool)
    (neighb : List Bool → List α → Finset (List α)) : Prop :=
  ∀ S ⊆ kmerUniverse α k, ∀ x ∈ S, neighb (const S) x = extensions x ∩ S

/-- **Membership lower bound `L(n, k)`.** For an alphabet of size `σ`,
`L(n, k) = log₂ C(σ^k, n)`, the base-2 logarithm of the number `C(σ^k, n)` of sets of `n`
distinct `k`-mers.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 6. -/
noncomputable def membershipBound (σ n k : ℕ) : ℝ :=
  logb 2 ((σ ^ k).choose n)

end Structures

section Counting

/-- The bit strings of length less than `b`. -/
private def shortBitStrings (b : ℕ) : Finset (List Bool) :=
  (range b).biUnion fun l => kmerUniverse Bool l

private theorem mem_shortBitStrings {b : ℕ} {w : List Bool} :
    w ∈ shortBitStrings b ↔ w.length < b := by
  simp [shortBitStrings, mem_kmerUniverse]

private theorem sum_two_pow_lt (b : ℕ) : ∑ l ∈ range b, 2 ^ l < 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, pow_succ]
    omega

private theorem card_shortBitStrings_lt (b : ℕ) : (shortBitStrings b).card < 2 ^ b := by
  refine lt_of_le_of_lt (card_biUnion_le) ?_
  simp only [card_kmerUniverse, Fintype.card_bool]
  exact sum_two_pow_lt b

/-- Pigeonhole for bit strings: a map that is injective on `F` and sends `F` to bit strings of
length less than `b` forces `|F| < 2 ^ b`. -/
private theorem card_lt_two_pow_of_injOn {β : Type*} {F : Finset β} {f : β → List Bool}
    {b : ℕ} (hf : Set.InjOn f F) (hlen : ∀ S ∈ F, (f S).length < b) : F.card < 2 ^ b :=
  lt_of_le_of_lt (card_le_card_of_injOn f (fun S hS => mem_shortBitStrings.mpr (hlen S hS)) hf)
    (card_shortBitStrings_lt b)

/-- Real-valued pigeonhole: if `f` is injective on `F` and `2 ^ (L + 1) ≤ |F|`, then some
`S ∈ F` has `L ≤ |f S|`. -/
private theorem exists_le_length_of_injOn {β : Type*} {F : Finset β} {f : β → List Bool}
    (hf : Set.InjOn f F) {L : ℝ} (hF : (2 : ℝ) ^ (L + 1) ≤ F.card) :
    ∃ S ∈ F, L ≤ (f S).length := by
  have hpos : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hF
  obtain ⟨S₀, hS₀⟩ : F.Nonempty := card_pos.mp (by exact_mod_cast hpos)
  by_cases hL : L ≤ 0
  · exact ⟨S₀, hS₀, le_trans hL (Nat.cast_nonneg _)⟩
  push Not at hL
  by_contra hcon
  push Not at hcon
  have hlen : ∀ S ∈ F, (f S).length < ⌊L⌋₊ + 1 := by
    intro S hS
    have h1 : ((f S).length : ℝ) < L := hcon S hS
    have h2 : (f S).length ≤ ⌊L⌋₊ := Nat.le_floor h1.le
    omega
  have hcard := card_lt_two_pow_of_injOn hf hlen
  have h3 : ((2 : ℕ) ^ (⌊L⌋₊ + 1) : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    rw [← Real.rpow_natCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.floor_le hL.le])
  have h4 : (F.card : ℝ) < ((2 : ℕ) ^ (⌊L⌋₊ + 1) : ℕ) := by exact_mod_cast hcard
  push_cast at h3 h4
  linarith

end Counting

section Membership

variable {α : Type*} [Fintype α]

private theorem eq_of_isMembershipStructure {k : ℕ} {const : Finset (List α) → List Bool}
    {mem : List Bool → List α → Bool} (h : IsMembershipStructure k const mem)
    {S S' : Finset (List α)} (hS : S ⊆ kmerUniverse α k) (hS' : S' ⊆ kmerUniverse α k)
    (heq : const S = const S') : S = S' := by
  ext x
  by_cases hx : x ∈ kmerUniverse α k
  · rw [← h S hS x hx, ← h S' hS' x hx, heq]
  · exact iff_of_false (fun h' => hx (hS h')) (fun h' => hx (hS' h'))

private theorem injOn_of_isMembershipStructure {k n : ℕ} {const : Finset (List α) → List Bool}
    {mem : List Bool → List α → Bool} (h : IsMembershipStructure k const mem) :
    Set.InjOn const ((kmerUniverse α k).powersetCard n : Set (Finset (List α))) := by
  intro S hS S' hS' heq
  exact eq_of_isMembershipStructure h (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hS').1 heq

/-- **Membership lower bound, fixed size.** Let `(const, mem)` be a membership data structure
for `k`-mers over an alphabet of size `σ` that stores every set of `n` distinct `k`-mers in
exactly `b` bits. Then `C(σ^k, n) ≤ 2 ^ b`: the `C(σ^k, n)` sets of `n` `k`-mers need pairwise
distinct bit strings.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 6. -/
theorem choose_le_two_pow_of_isMembershipStructure {k n b : ℕ}
    {const : Finset (List α) → List Bool} {mem : List Bool → List α → Bool}
    (h : IsMembershipStructure k const mem)
    (hb : ∀ S ⊆ kmerUniverse α k, S.card = n → (const S).length = b) :
    (Fintype.card α ^ k).choose n ≤ 2 ^ b := by
  rw [← card_kmerUniverse, ← card_powersetCard]
  calc ((kmerUniverse α k).powersetCard n).card ≤ (kmerUniverse Bool b).card :=
        card_le_card_of_injOn const (fun S hS => mem_kmerUniverse.mpr
          (hb S (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hS).2))
          (injOn_of_isMembershipStructure h)
    _ = 2 ^ b := by rw [card_kmerUniverse, Fintype.card_bool]

/-- **Membership lower bound `L(n, k)` in bits, fixed size.** A membership data structure for
`k`-mers over an alphabet of size `σ` that stores every set of `n` distinct `k`-mers in exactly
`b` bits has `L(n, k) = log₂ C(σ^k, n) ≤ b`.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 6. -/
theorem membershipBound_le_of_isMembershipStructure {k n b : ℕ}
    {const : Finset (List α) → List Bool} {mem : List Bool → List α → Bool}
    (h : IsMembershipStructure k const mem)
    (hb : ∀ S ⊆ kmerUniverse α k, S.card = n → (const S).length = b) :
    membershipBound (Fintype.card α) n k ≤ b := by
  have hle := choose_le_two_pow_of_isMembershipStructure h hb
  unfold membershipBound
  rcases Nat.eq_zero_or_pos ((Fintype.card α ^ k).choose n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    exact Nat.cast_nonneg b
  · calc logb 2 ((Fintype.card α ^ k).choose n : ℝ) ≤ logb 2 ((2 : ℝ) ^ b) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hle)
      _ = b := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Membership lower bound, worst case over variable-length encodings.** Let `(const, mem)` be
a membership data structure for `k`-mers over an alphabet of size `σ` and let `n ≤ σ^k`. Some
set `S` of `n` distinct `k`-mers is stored in at least `⌊log₂ C(σ^k, n)⌋ = ⌊L(n, k)⌋` bits
(`Nat.log 2` is the floor of the base-2 logarithm): there are fewer than `2 ^ b` bit strings of
length less than `b`.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 6. -/
theorem exists_log_choose_le_length_of_isMembershipStructure {k n : ℕ}
    {const : Finset (List α) → List Bool} {mem : List Bool → List α → Bool}
    (h : IsMembershipStructure k const mem) (hn : n ≤ Fintype.card α ^ k) :
    ∃ S ⊆ kmerUniverse α k, S.card = n ∧
      Nat.log 2 ((Fintype.card α ^ k).choose n) ≤ (const S).length := by
  by_contra hcon
  push Not at hcon
  have hlen : ∀ S ∈ (kmerUniverse α k).powersetCard n,
      (const S).length < Nat.log 2 ((Fintype.card α ^ k).choose n) := fun S hS =>
    hcon S (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hS).2
  have hlt := card_lt_two_pow_of_injOn (injOn_of_isMembershipStructure h) hlen
  rw [card_powersetCard, card_kmerUniverse] at hlt
  have hpos : (Fintype.card α ^ k).choose n ≠ 0 := (Nat.choose_pos hn).ne'
  exact absurd (Nat.pow_log_le_self 2 hpos) (not_le.mpr hlt)

/-- **Two-sided estimate of `L(n, k)`.** For an alphabet of size `σ` and `n ≤ σ^k`,
`n log₂ (σ^k / n) ≤ L(n, k) ≤ n log₂ (σ^k / n) + n log₂ e`, from
`(N / n) ^ n ≤ C(N, n) ≤ (e N / n) ^ n` with `N = σ^k`.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 6. -/
theorem membershipBound_bounds {σ n k : ℕ} (hn : n ≤ σ ^ k) :
    n * logb 2 ((σ : ℝ) ^ k / n) ≤ membershipBound σ n k ∧
      membershipBound σ n k ≤ n * logb 2 ((σ : ℝ) ^ k / n) + n * logb 2 (exp 1) := by
  have h := Nat.logb_choose_bounds hn
  push_cast at h
  exact h

/-- **Density bounds.** For an alphabet of size `σ` and `1 ≤ n ≤ σ^k`, the density term
satisfies `0 ≤ log₂ (σ^k / n) ≤ k log₂ σ`.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 6. -/
theorem logb_density_bounds {σ n k : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ σ ^ k) :
    0 ≤ logb 2 ((σ : ℝ) ^ k / n) ∧ logb 2 ((σ : ℝ) ^ k / n) ≤ k * logb 2 σ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN : (n : ℝ) ≤ (σ : ℝ) ^ k := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < (σ : ℝ) ^ k := by linarith
  refine ⟨Real.logb_nonneg (by norm_num) ((one_le_div (by linarith)).mpr hN), ?_⟩
  rw [← Real.logb_pow]
  exact Real.logb_le_logb_of_le (by norm_num) (div_pos hN0 (by linarith))
    (div_le_self hN0.le hn')

/-- **Exponentially sparse sets need `Θ(n k)` bits.** Let `σ ≥ 2` and `ε > 0`, and let `n k`
be a number of `k`-mers for each `k`, with `n k ≥ 1` eventually and `n k = O(σ^{(1 - ε) k})`
(the set is exponentially sparse). Then `L(n k, k) = Θ(n k · k)` as `k → ∞`.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 6 (exponentially sparse sets as in Section 3). -/
theorem membershipBound_isTheta {σ : ℕ} (hσ : 2 ≤ σ) {ε : ℝ} (hε : 0 < ε) {n : ℕ → ℕ}
    (hn : ∀ᶠ k in atTop, 1 ≤ n k)
    (hsparse : (fun k => (n k : ℝ)) =O[atTop] fun k => (σ : ℝ) ^ ((1 - ε) * k)) :
    (fun k => membershipBound σ (n k) k) =Θ[atTop] fun k => (n k : ℝ) * k := by
  obtain ⟨C, hC⟩ := hsparse.bound
  have hσ' : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hσ0 : (0 : ℝ) < σ := by linarith
  set s := logb 2 (σ : ℝ) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hσ'
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hlogC : 0 ≤ logb 2 C' := Real.logb_nonneg (by norm_num) hC'1
  have he : 0 ≤ logb 2 (exp 1) := Real.logb_nonneg (by norm_num) (by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith)
  set K : ℕ := ⌈2 * logb 2 C' / (ε * s)⌉₊ + 1 with hK
  have key : ∀ᶠ k in atTop, 1 ≤ n k ∧ (n k : ℝ) ≤ C' * (σ : ℝ) ^ ((1 - ε) * k) ∧ K ≤ k := by
    filter_upwards [hn, hC, eventually_ge_atTop K] with k h1 h2 h3
    refine ⟨h1, ?_, h3⟩
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- the density term is at least `ε s k / 2`, so `n k ≤ σ^k`
  have dens : ∀ᶠ k in atTop, 1 ≤ n k ∧ n k ≤ σ ^ k ∧ 1 ≤ k ∧
      ε * s * k / 2 ≤ logb 2 ((σ : ℝ) ^ k / n k) := by
    filter_upwards [key] with k ⟨h1, h2, h3⟩
    have hk1 : 1 ≤ k := le_trans (by omega) h3
    have hn1 : (1 : ℝ) ≤ n k := by exact_mod_cast h1
    have hKk : 2 * logb 2 C' / (ε * s) ≤ k := by
      have := Nat.le_ceil (2 * logb 2 C' / (ε * s))
      have h3' : ((⌈2 * logb 2 C' / (ε * s)⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
      push_cast at h3'
      linarith
    have hεs : 0 < ε * s := by positivity
    have hlogC' : logb 2 C' ≤ ε * s * k / 2 := by
      rw [div_le_iff₀ hεs] at hKk
      linarith
    have hsplit : (σ : ℝ) ^ k = (σ : ℝ) ^ ((1 - ε) * k) * (σ : ℝ) ^ (ε * k) := by
      rw [← Real.rpow_add hσ0, ← Real.rpow_natCast]
      congr 1
      ring
    have hpos1 : (0 : ℝ) < (σ : ℝ) ^ ((1 - ε) * k) := by positivity
    have hpos2 : (0 : ℝ) < (σ : ℝ) ^ (ε * k) := by positivity
    have hge : (σ : ℝ) ^ (ε * k) / C' ≤ (σ : ℝ) ^ k / n k := by
      rw [hsplit, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hlog : ε * s * k / 2 ≤ logb 2 ((σ : ℝ) ^ (ε * k) / C') := by
      rw [Real.logb_div hpos2.ne' (by linarith), Real.logb_rpow_eq_mul_logb_of_pos hσ0, ← hs]
      linarith
    have hdens : ε * s * k / 2 ≤ logb 2 ((σ : ℝ) ^ k / n k) :=
      le_trans hlog (Real.logb_le_logb_of_le (by norm_num) (by positivity) hge)
    have hle : (n k : ℝ) ≤ (σ : ℝ) ^ k := by
      have h0 : 0 ≤ logb 2 ((σ : ℝ) ^ k / n k) := le_trans (by positivity) hdens
      have h1' : 1 ≤ (σ : ℝ) ^ k / n k := by
        by_contra hcon
        push Not at hcon
        have := Real.logb_neg (b := 2) (by norm_num) (by positivity) hcon
        linarith
      rwa [one_le_div (by linarith)] at h1'
    exact ⟨h1, by exact_mod_cast hle, hk1, hdens⟩
  refine ⟨IsBigO.of_bound (s + logb 2 (exp 1)) ?_, IsBigO.of_bound (2 / (ε * s)) ?_⟩
  · filter_upwards [dens] with k ⟨h1, h2, h3, h4⟩
    obtain ⟨hlo, hhi⟩ := membershipBound_bounds h2
    obtain ⟨-, hd⟩ := logb_density_bounds h1 h2
    have hn0 : (0 : ℝ) ≤ n k := Nat.cast_nonneg _
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h3
    have hεs : 0 < ε * s := by positivity
    have hd0 : 0 ≤ logb 2 ((σ : ℝ) ^ k / n k) := le_trans (by positivity) h4
    have hL0 : 0 ≤ membershipBound σ (n k) k := le_trans (mul_nonneg hn0 hd0) hlo
    rw [Real.norm_of_nonneg hL0, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · filter_upwards [dens] with k ⟨h1, h2, h3, h4⟩
    obtain ⟨hlo, -⟩ := membershipBound_bounds h2
    have hn0 : (0 : ℝ) ≤ n k := Nat.cast_nonneg _
    have hεs : 0 < ε * s := by positivity
    have hd0 : 0 ≤ logb 2 ((σ : ℝ) ^ k / n k) := le_trans (by positivity) h4
    have hL0 : 0 ≤ membershipBound σ (n k) k := le_trans (mul_nonneg hn0 hd0) hlo
    rw [Real.norm_of_nonneg hL0, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ hεs]
    nlinarith

end Membership

section Words

variable {α : Type*} [DecidableEq α]

private theorem idxOf_replicate_append_cons {a t : α} (hat : a ≠ t) (r : ℕ) (z : List α) :
    (List.replicate r a ++ t :: z).idxOf t = r := by
  have ht : t ∉ List.replicate r a := by
    simp only [List.mem_replicate, not_and]
    exact fun _ h => hat h.symm
  rw [List.idxOf_append_of_notMem ht, List.idxOf_cons_self, List.length_replicate, add_zero]

omit [DecidableEq α] in
private theorem replicate_append_cons_inj {a t : α} (hat : a ≠ t) {r r' : ℕ} {z z' : List α}
    (h : List.replicate r a ++ t :: z = List.replicate r' a ++ t :: z') : r = r' ∧ z = z' := by
  classical
  have hr : r = r' := by
    have h1 := congrArg (List.idxOf t) h
    rwa [idxOf_replicate_append_cons hat, idxOf_replicate_append_cons hat] at h1
  subst hr
  exact ⟨rfl, List.cons_injective (List.append_cancel_left h)⟩

/-- The word `a^{ℓ - |γ|} t β γ`: with `|β| = ℓ - 1`, a node of level `|γ|` of the forest. -/
private def treeNode (a t : α) (ℓ : ℕ) (β γ : List α) : List α :=
  List.replicate (ℓ - γ.length) a ++ t :: (β ++ γ)

/-- The level `ℓ - (position of the first t)` of a word. -/
private def treeLevel (t : α) (ℓ : ℕ) (w : List α) : ℕ := ℓ - w.idxOf t

private theorem treeLevel_treeNode {a t : α} (hat : a ≠ t) {ℓ : ℕ} {β γ : List α}
    (hγ : γ.length ≤ ℓ) : treeLevel t ℓ (treeNode a t ℓ β γ) = γ.length := by
  rw [treeLevel, treeNode, idxOf_replicate_append_cons hat]
  omega

omit [DecidableEq α] in
private theorem length_treeNode {a t : α} {ℓ : ℕ} {β γ : List α} (hℓ : 1 ≤ ℓ)
    (hβ : β.length = ℓ - 1) (hγ : γ.length ≤ ℓ) : (treeNode a t ℓ β γ).length = 2 * ℓ := by
  simp only [treeNode, List.length_append, List.length_replicate, List.length_cons]
  omega

omit [DecidableEq α] in
private theorem treeNode_inj {a t : α} (hat : a ≠ t) {ℓ : ℕ} {β γ β' γ' : List α}
    (hβ : β.length = β'.length) (h : treeNode a t ℓ β γ = treeNode a t ℓ β' γ') :
    β = β' ∧ γ = γ' := by
  obtain ⟨-, h2⟩ := replicate_append_cons_inj hat h
  exact List.append_inj h2 hβ

omit [DecidableEq α] in
private theorem treeNode_ext {a t : α} {ℓ : ℕ} {β γ : List α} (hγ : γ.length < ℓ) (c : α) :
    (treeNode a t ℓ β γ).tail ++ [c] = treeNode a t ℓ β (γ ++ [c]) := by
  obtain ⟨d, hd⟩ : ∃ d, ℓ - γ.length = d + 1 := ⟨ℓ - γ.length - 1, by omega⟩
  have hd' : ℓ - (γ ++ [c]).length = d := by
    rw [List.length_append, List.length_singleton]
    omega
  rw [treeNode, treeNode, hd, hd', List.replicate_succ]
  simp

end Words

section Navigational

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `S` and `S'` are told apart by one navigational query: some `u` lies in both, and some
extension `v` of `u` lies in exactly one of them. -/
private def NavSeparated (S S' : Finset (List α)) : Prop :=
  ∃ u ∈ S, u ∈ S' ∧ ∃ v ∈ extensions u, ¬(v ∈ S ↔ v ∈ S')

private theorem const_ne_of_navSeparated {const : Finset (List α) → List Bool}
    {neighb : List Bool → List α → Finset (List α)} {S S' : Finset (List α)}
    (hS : ∀ x ∈ S, neighb (const S) x = extensions x ∩ S)
    (hS' : ∀ x ∈ S', neighb (const S') x = extensions x ∩ S')
    (h : NavSeparated S S') : const S ≠ const S' := by
  intro heq
  obtain ⟨u, hu, hu', v, hv, hne⟩ := h
  have h1 := hS u hu
  rw [heq, hS' u hu'] at h1
  have h2 := Finset.ext_iff.mp h1 v
  simp only [mem_inter] at h2
  exact hne ⟨fun hvS => (h2.mpr ⟨hv, hvS⟩).2, fun hvS' => (h2.mp ⟨hv, hvS'⟩).2⟩

/-- Pigeonhole for navigational structures: on a family of pairwise separated sets on which
the structure answers correctly, some set needs at least `L` bits once `2 ^ (L + 1) ≤ |F|`. -/
private theorem exists_le_length_of_navSeparated {const : Finset (List α) → List Bool}
    {neighb : List Bool → List α → Finset (List α)} {F : Finset (Finset (List α))}
    (hcorr : ∀ S ∈ F, ∀ x ∈ S, neighb (const S) x = extensions x ∩ S)
    (hsep : ∀ S ∈ F, ∀ S' ∈ F, S ≠ S' → NavSeparated S S') {L : ℝ}
    (hF : (2 : ℝ) ^ (L + 1) ≤ F.card) : ∃ S ∈ F, L ≤ (const S).length := by
  refine exists_le_length_of_injOn (fun S hS S' hS' heq => ?_) hF
  by_contra hne
  exact const_ne_of_navSeparated (hcorr S hS) (hcorr S' hS') (hsep S hS S' hS' hne) heq

/-- The roots `a^ℓ t β`, `|β| = ℓ - 1`, of the forest. -/
private def treeRoots (a t : α) (ℓ : ℕ) : Finset (List α) :=
  (kmerUniverse α (ℓ - 1)).image fun β => treeNode a t ℓ β []

/-- The elements of level `i` of a set. -/
private def topLevel (t : α) (ℓ i : ℕ) (S : Finset (List α)) : Finset (List α) :=
  S.filter fun x => treeLevel t ℓ x = i

/-- The sets of levels `0, …, i`: all roots, and at each level `j + 1`, `σ^{ℓ - 1}` of the
forward extensions of the level-`j` elements. -/
private def treeChains (a t : α) (ℓ : ℕ) : ℕ → Finset (Finset (List α))
  | 0 => {treeRoots a t ℓ}
  | i + 1 => (treeChains a t ℓ i).biUnion fun S =>
      (((topLevel t ℓ i S).biUnion extForward).powersetCard (Fintype.card α ^ (ℓ - 1))).image
        fun Y => S ∪ Y

/-- The invariant of the sets in `treeChains a t ℓ i`. -/
private def IsTreeSet (a t : α) (ℓ i : ℕ) (S : Finset (List α)) : Prop :=
  (∀ x ∈ S, ∃ β γ, β.length = ℓ - 1 ∧ γ.length ≤ i ∧ x = treeNode a t ℓ β γ) ∧
    (topLevel t ℓ i S).card = Fintype.card α ^ (ℓ - 1) ∧
    S.card = Fintype.card α ^ (ℓ - 1) * (i + 1)

private theorem IsTreeSet.level_le {a t : α} (hat : a ≠ t) {ℓ i : ℕ} (hi : i ≤ ℓ)
    {S : Finset (List α)} (hS : IsTreeSet a t ℓ i S) {x : List α} (hx : x ∈ S) :
    treeLevel t ℓ x ≤ i := by
  obtain ⟨β, γ, -, hγ, rfl⟩ := hS.1 x hx
  rw [treeLevel_treeNode hat (le_trans hγ hi)]
  exact hγ

private theorem mem_fwd {a t : α} (hat : a ≠ t) {ℓ i : ℕ} (hi : i < ℓ) {S : Finset (List α)}
    (hS : IsTreeSet a t ℓ i S) {v : List α} (hv : v ∈ (topLevel t ℓ i S).biUnion extForward) :
    ∃ β γ, β.length = ℓ - 1 ∧ γ.length = i + 1 ∧ v = treeNode a t ℓ β γ := by
  simp only [mem_biUnion, topLevel, mem_filter, extForward, mem_image, mem_univ,
    true_and] at hv
  obtain ⟨x, ⟨hx, hlev⟩, c, rfl⟩ := hv
  obtain ⟨β, γ, hβ, hγ, rfl⟩ := hS.1 x hx
  rw [treeLevel_treeNode hat (by omega)] at hlev
  refine ⟨β, γ ++ [c], hβ, by simp [hlev], ?_⟩
  exact treeNode_ext (by omega) c

private theorem level_of_mem_fwd {a t : α} (hat : a ≠ t) {ℓ i : ℕ} (hi : i < ℓ)
    {S : Finset (List α)} (hS : IsTreeSet a t ℓ i S) {v : List α}
    (hv : v ∈ (topLevel t ℓ i S).biUnion extForward) : treeLevel t ℓ v = i + 1 := by
  obtain ⟨β, γ, -, hγ, rfl⟩ := mem_fwd hat hi hS hv
  rw [treeLevel_treeNode hat (by omega), hγ]

private theorem card_extForward (x : List α) : (extForward x).card = Fintype.card α := by
  rw [extForward, card_image_of_injective, card_univ]
  intro c c' h
  have := List.append_inj' h rfl
  simpa using this.2

private theorem card_fwd {a t : α} (hat : a ≠ t) {ℓ i : ℕ} (hi : i < ℓ) {S : Finset (List α)}
    (hS : IsTreeSet a t ℓ i S) :
    ((topLevel t ℓ i S).biUnion extForward).card =
      Fintype.card α * Fintype.card α ^ (ℓ - 1) := by
  rw [card_biUnion]
  · simp only [card_extForward, sum_const, smul_eq_mul, hS.2.1]
    ring
  · intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvx hvy
    rw [Finset.mem_coe, topLevel, mem_filter] at hx hy
    obtain ⟨β, γ, hβ, hγ, rfl⟩ := hS.1 _ hx.1
    obtain ⟨β', γ', hβ', hγ', rfl⟩ := hS.1 _ hy.1
    rw [treeLevel_treeNode hat (by omega)] at hx hy
    simp only [extForward, mem_image, mem_univ, true_and] at hvx hvy
    obtain ⟨c, rfl⟩ := hvx
    obtain ⟨c', hc'⟩ := hvy
    rw [treeNode_ext (by omega), treeNode_ext (by omega)] at hc'
    obtain ⟨h1, h2⟩ := treeNode_inj hat (by rw [hβ, hβ']) hc'
    obtain ⟨h3, -⟩ := List.append_inj' h2 rfl
    exact hxy (by rw [h1, h3])

private theorem isTreeSet_union {a t : α} (hat : a ≠ t) {ℓ i : ℕ} (hi : i < ℓ)
    {S Y : Finset (List α)} (hS : IsTreeSet a t ℓ i S)
    (hY : Y ∈ ((topLevel t ℓ i S).biUnion extForward).powersetCard
      (Fintype.card α ^ (ℓ - 1))) :
    IsTreeSet a t ℓ (i + 1) (S ∪ Y) ∧ topLevel t ℓ (i + 1) (S ∪ Y) = Y ∧
      (S ∪ Y).filter (fun x => treeLevel t ℓ x ≤ i) = S := by
  obtain ⟨hYsub, hYcard⟩ := mem_powersetCard.mp hY
  have hYlev : ∀ y ∈ Y, treeLevel t ℓ y = i + 1 := fun y hy =>
    level_of_mem_fwd hat hi hS (hYsub hy)
  have hSlev : ∀ x ∈ S, treeLevel t ℓ x ≤ i := fun x hx => hS.level_le hat hi.le hx
  have hdisj : Disjoint S Y := by
    rw [Finset.disjoint_left]
    intro x hxS hxY
    have h1 := hSlev x hxS
    have h2 := hYlev x hxY
    omega
  have htop : topLevel t ℓ (i + 1) (S ∪ Y) = Y := by
    ext x
    simp only [topLevel, mem_filter, mem_union]
    constructor
    · rintro ⟨hx | hx, hlev⟩
      · have := hSlev x hx
        omega
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hYlev x hx⟩
  have hlow : (S ∪ Y).filter (fun x => treeLevel t ℓ x ≤ i) = S := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx | hx, hlev⟩
      · exact hx
      · have := hYlev x hx
        omega
    · intro hx
      exact ⟨Or.inl hx, hSlev x hx⟩
  refine ⟨⟨?_, ?_, ?_⟩, htop, hlow⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨β, γ, hβ, hγ, rfl⟩ := hS.1 x hx
      exact ⟨β, γ, hβ, by omega, rfl⟩
    · obtain ⟨β, γ, hβ, hγ, rfl⟩ := mem_fwd hat hi hS (hYsub hx)
      exact ⟨β, γ, hβ, by omega, rfl⟩
  · rw [htop, hYcard]
  · rw [card_union_of_disjoint hdisj, hS.2.2, hYcard]
    ring

private theorem isTreeSet_treeRoots {a t : α} (hat : a ≠ t) (ℓ : ℕ) :
    IsTreeSet a t ℓ 0 (treeRoots a t ℓ) := by
  have hinj : Set.InjOn (fun β => treeNode a t ℓ β []) (kmerUniverse α (ℓ - 1) : Set _) := by
    intro β hβ β' hβ' h
    exact (treeNode_inj hat (by rw [mem_kmerUniverse.mp hβ, mem_kmerUniverse.mp hβ']) h).1
  have hcard : (treeRoots a t ℓ).card = Fintype.card α ^ (ℓ - 1) := by
    rw [treeRoots, card_image_of_injOn hinj, card_kmerUniverse]
  have htop : topLevel t ℓ 0 (treeRoots a t ℓ) = treeRoots a t ℓ := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.mp hx
    rw [treeLevel_treeNode hat (by simp)]
    rfl
  refine ⟨fun x hx => ?_, by rw [htop, hcard], by rw [hcard, zero_add, mul_one]⟩
  obtain ⟨β, hβ, rfl⟩ := mem_image.mp hx
  exact ⟨β, [], mem_kmerUniverse.mp hβ, le_rfl, rfl⟩

private theorem isTreeSet_of_mem_treeChains {a t : α} (hat : a ≠ t) {ℓ : ℕ} :
    ∀ {i : ℕ}, i ≤ ℓ → ∀ {S : Finset (List α)}, S ∈ treeChains a t ℓ i →
      IsTreeSet a t ℓ i S
  | 0, _, S, hS => by
    rw [treeChains, mem_singleton] at hS
    subst hS
    exact isTreeSet_treeRoots hat ℓ
  | i + 1, hi, S, hS => by
    simp only [treeChains, mem_biUnion, mem_image] at hS
    obtain ⟨S₀, hS₀, Y, hY, rfl⟩ := hS
    exact (isTreeSet_union hat (by omega)
      (isTreeSet_of_mem_treeChains hat (by omega) hS₀) hY).1

private theorem card_treeChains {a t : α} (hat : a ≠ t) {ℓ : ℕ} :
    ∀ {i : ℕ}, i ≤ ℓ → (treeChains a t ℓ i).card =
      ((Fintype.card α * Fintype.card α ^ (ℓ - 1)).choose (Fintype.card α ^ (ℓ - 1))) ^ i
  | 0, _ => by simp [treeChains]
  | i + 1, hi => by
    have hi' : i < ℓ := by omega
    rw [treeChains, card_biUnion, pow_succ, ← card_treeChains hat hi'.le, card_eq_sum_ones,
      sum_mul, one_mul]
    · refine sum_congr rfl fun S hS => ?_
      have hT := isTreeSet_of_mem_treeChains hat hi'.le hS
      rw [card_image_of_injOn, card_powersetCard, card_fwd hat hi' hT]
      intro Y hY Y' hY' h
      have h1 := (isTreeSet_union hat hi' hT hY).2.1
      have h2 := (isTreeSet_union hat hi' hT hY').2.1
      simp only at h
      rw [← h1, ← h2, h]
    · intro S hS S' hS' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro W hW hW'
      simp only [mem_image] at hW hW'
      obtain ⟨Y, hY, rfl⟩ := hW
      obtain ⟨Y', hY', h⟩ := hW'
      have hT := isTreeSet_of_mem_treeChains hat hi'.le hS
      have hT' := isTreeSet_of_mem_treeChains hat hi'.le hS'
      have h1 := (isTreeSet_union hat hi' hT hY).2.2
      have h2 := (isTreeSet_union hat hi' hT' hY').2.2
      apply hne
      rw [← h1, ← h2, h]

private theorem separated_of_mem_treeChains {a t : α} (hat : a ≠ t) {ℓ : ℕ} :
    ∀ {i : ℕ}, i ≤ ℓ → ∀ {S S' : Finset (List α)}, S ∈ treeChains a t ℓ i →
      S' ∈ treeChains a t ℓ i → S ≠ S' →
        ∃ u ∈ S, u ∈ S' ∧ ∃ v ∈ extForward u, ¬(v ∈ S ↔ v ∈ S')
  | 0, _, S, S', hS, hS', hne => by
    rw [treeChains, mem_singleton] at hS hS'
    exact absurd (hS.trans hS'.symm) hne
  | i + 1, hi, S₁, S₁', hS₁, hS₁', hne => by
    have hi' : i < ℓ := by omega
    simp only [treeChains, mem_biUnion, mem_image] at hS₁ hS₁'
    obtain ⟨S, hS, Y, hY, rfl⟩ := hS₁
    obtain ⟨S', hS', Y', hY', rfl⟩ := hS₁'
    have hT := isTreeSet_of_mem_treeChains hat hi'.le hS
    have hT' := isTreeSet_of_mem_treeChains hat hi'.le hS'
    have hYlev : ∀ y ∈ Y, treeLevel t ℓ y = i + 1 := fun y hy =>
      level_of_mem_fwd hat hi' hT ((mem_powersetCard.mp hY).1 hy)
    have hYlev' : ∀ y ∈ Y', treeLevel t ℓ y = i + 1 := fun y hy =>
      level_of_mem_fwd hat hi' hT' ((mem_powersetCard.mp hY').1 hy)
    by_cases hSS : S = S'
    · subst hSS
      have hYY : Y ≠ Y' := fun h => hne (by rw [h])
      obtain ⟨v, hv⟩ : ∃ v, ¬(v ∈ Y ↔ v ∈ Y') := by
        by_contra hcon
        push Not at hcon
        exact hYY (Finset.ext hcon)
      have hvfwd : v ∈ (topLevel t ℓ i S).biUnion extForward := by
        by_cases hvY : v ∈ Y
        · exact (mem_powersetCard.mp hY).1 hvY
        · have hvY' : v ∈ Y' := by tauto
          exact (mem_powersetCard.mp hY').1 hvY'
      have hvS : v ∉ S := fun h => by
        have h1 := hT.level_le hat hi'.le h
        have h2 := level_of_mem_fwd hat hi' hT hvfwd
        omega
      obtain ⟨u, hu, hvu⟩ := mem_biUnion.mp hvfwd
      have huS : u ∈ S := (mem_filter.mp hu).1
      refine ⟨u, mem_union_left _ huS, mem_union_left _ huS, v, hvu, ?_⟩
      simp only [mem_union, hvS, false_or]
      exact hv
    · obtain ⟨u, hu, hu', v, hvu, hv⟩ :=
        separated_of_mem_treeChains hat hi'.le hS hS' hSS
      have hvlev : treeLevel t ℓ v ≤ i := by
        by_cases hvS : v ∈ S
        · exact hT.level_le hat hi'.le hvS
        · have hvS' : v ∈ S' := by tauto
          exact hT'.level_le hat hi'.le hvS'
      have hvY : v ∉ Y := fun h => by
        have := hYlev v h
        omega
      have hvY' : v ∉ Y' := fun h => by
        have := hYlev' v h
        omega
      refine ⟨u, mem_union_left _ hu, mem_union_left _ hu', v, hvu, ?_⟩
      simp only [mem_union, hvY, hvY', or_false]
      exact hv

end Navigational

section NavigationalBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The constant `c = 8 - 3 log₂ 3 ≈ 3.245` of the navigational lower bound.** It is
`log₂ (256 / 27) = 4 h(1/4)`, where `h` is the binary entropy in bits: choosing `m` of `4m`
candidate `k`-mers carries about `c m` bits.

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 5, Theorem 1. -/
noncomputable def navigationalConstant : ℝ := 8 - 3 * logb 2 3

private theorem logb_two_three_bounds : 4 / 3 ≤ logb 2 (3 : ℝ) ∧ logb 2 (3 : ℝ) < 119 / 75 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, le_div_iff₀ h2, div_lt_iff₀ h2]
  constructor
  · have h := Real.log_le_log (by norm_num) (show ((2 : ℝ) ^ 4) ≤ 3 ^ 3 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  · have h := Real.log_lt_log (by norm_num) (show ((3 : ℝ) ^ 75) < 2 ^ 119 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith

/-- **`3.24 < c`.** The navigational constant `c = 8 - 3 log₂ 3` exceeds `3.24`, because
`3 ^ 75 < 2 ^ 119`, so the `3.24 n` bits of the survey follow from Theorem 1 of the source.

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 6. -/
theorem three_point_two_four_lt_navigationalConstant : (3.24 : ℝ) < navigationalConstant := by
  have := logb_two_three_bounds.2
  rw [navigationalConstant]
  linarith

private theorem two_mul_sq_add_le_four_pow (ℓ : ℕ) : 2 * ℓ ^ 2 + ℓ + 1 ≤ 4 ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have h : 2 * (ℓ + 1) ^ 2 + (ℓ + 1) + 1 ≤ 4 * (2 * ℓ ^ 2 + ℓ + 1) := by nlinarith
    rw [show 4 ^ (ℓ + 1) = 4 ^ ℓ * 4 from pow_succ 4 ℓ]
    omega

/-- **Navigational lower bound `(c - ε) n`.** Let the alphabet have `4` letters, let
`c = 8 - 3 log₂ 3 ≈ 3.245` and `ε > 0`. There is a `k` such that every navigational data
structure for `k`-mers stores some nonempty set `S` of `n = |S|` `k`-mers in at least
`(c - ε) n` bits.

The witnesses are the forest family of the source: for `k = 2ℓ` and `m = 4^{ℓ - 1}`, the
`k`-mers `A^{ℓ - i} T α` (`|α| = ℓ + i - 1`) of levels `0 ≤ i ≤ ℓ`, all `m` roots of level `0`
and, at each level `i ≥ 1`, `m` of the `4m` forward extensions of the previous level. These
`C(4m, m) ^ ℓ` sets of `m (ℓ + 1)` `k`-mers are pairwise told apart by the forward neighbours
of a common `k`-mer. Here `A` and `T` are any two distinct letters.

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 5, Theorem 1 (here `k` does not depend on the structure). -/
theorem exists_le_length_of_isNavigationalStructure (hα : Fintype.card α = 4) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k, ∀ (const : Finset (List α) → List Bool) (neighb : List Bool → List α → Finset (List α)),
      IsNavigationalStructure k const neighb →
        ∃ S ⊆ kmerUniverse α k, S.Nonempty ∧
          (navigationalConstant - ε) * S.card ≤ (const S).length := by
  obtain ⟨a, t, hat⟩ := Fintype.exists_pair_of_one_lt_card (by rw [hα]; norm_num)
  set ℓ : ℕ := ⌈8 / ε⌉₊ + 1 with hℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  have hεℓ : 8 ≤ ε * ℓ := by
    have h1 := Nat.le_ceil (8 / ε)
    have h2 : ((⌈8 / ε⌉₊ + 1 : ℕ) : ℝ) = ⌈8 / ε⌉₊ + 1 := by push_cast; ring
    rw [div_le_iff₀ hε] at h1
    rw [hℓ, h2]
    nlinarith
  set m : ℕ := 4 ^ (ℓ - 1) with hm
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by norm_num)
  have h4m : 4 * m = 4 ^ ℓ := by
    rw [hm, ← pow_succ']
    congr 1
  refine ⟨2 * ℓ, fun const neighb h => ?_⟩
  set F := treeChains a t ℓ ℓ with hFdef
  have hT : ∀ S ∈ F, IsTreeSet a t ℓ ℓ S := fun S hS =>
    isTreeSet_of_mem_treeChains hat le_rfl hS
  have hsub : ∀ S ∈ F, S ⊆ kmerUniverse α (2 * ℓ) := by
    intro S hS x hx
    obtain ⟨β, γ, hβ, hγ, rfl⟩ := (hT S hS).1 x hx
    exact mem_kmerUniverse.mpr (length_treeNode hℓ1 hβ hγ)
  have hcardS : ∀ S ∈ F, S.card = m * (ℓ + 1) := by
    intro S hS
    rw [(hT S hS).2.2, hα]
  have hcardF : F.card = ((4 * m).choose m) ^ ℓ := by
    rw [hFdef, card_treeChains hat le_rfl, hα]
  have hsep : ∀ S ∈ F, ∀ S' ∈ F, S ≠ S' → NavSeparated S S' := by
    intro S hS S' hS' hne
    obtain ⟨u, hu, hu', v, hv, hvv⟩ := separated_of_mem_treeChains hat le_rfl hS hS' hne
    exact ⟨u, hu, hu', v, mem_union_left _ hv, hvv⟩
  have hcorr : ∀ S ∈ F, ∀ x ∈ S, neighb (const S) x = extensions x ∩ S := fun S hS =>
    h S (hsub S hS)
  -- the counting inequality `2 ^ ((c - ε) n + 1) ≤ C(4m, m) ^ ℓ`
  set B : ℕ := (4 * m).choose m with hB
  have hBpos : (0 : ℝ) < B := by exact_mod_cast Nat.choose_pos (by omega)
  have hlogB := Nat.logb_choose_four_mul_ge m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hlog4m : logb 2 (4 * (m : ℝ) + 1) ≤ 2 * ℓ + 1 := by
    have h8 : 4 * (m : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * ℓ + 1) := by
      have : ((2 : ℕ) ^ (2 * ℓ + 1) : ℕ) = 2 * 4 ^ ℓ := by
        rw [pow_succ, pow_mul]
        norm_num
        ring
      have h' : (4 * (m : ℝ) + 1) ≤ ((2 * 4 ^ ℓ : ℕ) : ℝ) := by
        push_cast
        have : (4 : ℝ) * m = 4 ^ ℓ := by exact_mod_cast h4m
        have h4 : (1 : ℝ) ≤ 4 ^ ℓ := one_le_pow₀ (by norm_num)
        linarith
      rw [← this] at h'
      exact_mod_cast h'
    calc logb 2 (4 * (m : ℝ) + 1) ≤ logb 2 ((2 : ℝ) ^ (2 * ℓ + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h8
      _ = 2 * ℓ + 1 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          push_cast
          ring
  have hc4 : navigationalConstant ≤ 4 := by
    have := logb_two_three_bounds.1
    rw [navigationalConstant]
    linarith
  have hpow : (2 * (ℓ : ℝ) ^ 2 + ℓ + 1) ≤ 4 * m := by
    have h := two_mul_sq_add_le_four_pow ℓ
    rw [← h4m] at h
    exact_mod_cast h
  have hexp : (navigationalConstant - ε) * ((m * (ℓ + 1) : ℕ) : ℝ) + 1 ≤ logb 2 B * ℓ := by
    push_cast
    have hc : navigationalConstant * m ≤ logb 2 B + logb 2 (4 * m + 1) := hlogB
    have hεm : 8 * (m : ℝ) ≤ ε * ℓ * m := by nlinarith
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    nlinarith
  have hF : (2 : ℝ) ^ ((navigationalConstant - ε) * ((m * (ℓ + 1) : ℕ) : ℝ) + 1) ≤ F.card := by
    rw [hcardF]
    calc (2 : ℝ) ^ ((navigationalConstant - ε) * ((m * (ℓ + 1) : ℕ) : ℝ) + 1)
        ≤ (2 : ℝ) ^ (logb 2 B * ℓ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((B ^ ℓ : ℕ) : ℝ) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hBpos,
            Real.rpow_natCast]
          push_cast
          ring
  obtain ⟨S, hS, hlen⟩ := exists_le_length_of_navSeparated hcorr hsep hF
  refine ⟨S, hsub S hS, ?_, ?_⟩
  · rw [← card_pos, hcardS S hS]
    positivity
  · rw [hcardS S hS]
    exact hlen

/-- **Navigational lower bound `3.24 n` (`σ = 4`).** Over a `4`-letter alphabet there is a `k`
such that every navigational data structure for `k`-mers stores some nonempty set `S` of
`n = |S|` `k`-mers in at least `3.24 n` bits (`exists_le_length_of_isNavigationalStructure`
with `ε = c - 3.24 > 0`).

Source: R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA
sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4),
Section 6, after Chikhi et al. (2015). -/
theorem exists_three_point_two_four_le_length (hα : Fintype.card α = 4) :
    ∃ k, ∀ (const : Finset (List α) → List Bool) (neighb : List Bool → List α → Finset (List α)),
      IsNavigationalStructure k const neighb →
        ∃ S ⊆ kmerUniverse α k, S.Nonempty ∧ (3.24 : ℝ) * S.card ≤ (const S).length := by
  obtain ⟨k, hk⟩ := exists_le_length_of_isNavigationalStructure hα
    (sub_pos.mpr three_point_two_four_lt_navigationalConstant)
  refine ⟨k, fun const neighb h => ?_⟩
  obtain ⟨S, hS, hne, hlen⟩ := hk const neighb h
  exact ⟨S, hS, hne, by simpa using hlen⟩

end NavigationalBound

section Linear

variable {α : Type*} [DecidableEq α]

/-- **Linear set of `k`-mers.** A set `S` of `k`-mers is linear when there is a string `x`
whose `(k - 1)`-mers are pairwise distinct and whose `k`-mers (the base `DeBruijn.kmers`) form
`S`. For `k ≥ 1` the node-centric de Bruijn graph of a nonempty linear set is a single unitig
(`IsLinear.exists_isUnitig`).

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 3. -/
def IsLinear (k : ℕ) (S : Finset (List α)) : Prop :=
  ∃ x : List α, (kmers (k - 1) x).Nodup ∧ S = (kmers k x).toFinset

/-- **A linear set is a single unitig.** Let `k ≥ 1` and let `S` be a nonempty linear set of
`k`-mers (`IsLinear k S`). Then the node-centric de Bruijn graph of `S` (the base
`CompactedDeBruijn.deBruijnAdj`) is a single unitig: some unitig `p` of the graph
(`IsUnitig S p`), not circular, has exactly the elements of `S`.

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 3 (a linear set's graph is a simple path). -/
theorem IsLinear.exists_isUnitig {k : ℕ} (hk : 1 ≤ k) {S : Finset (List α)}
    (hS : IsLinear k S) (hne : S.Nonempty) :
    ∃ p, IsUnitig S p ∧ ¬IsCircular S p ∧ ∀ v, v ∈ p ↔ v ∈ S := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨x, hnd, rfl⟩ := hS
  rw [Nat.add_sub_cancel] at hnd
  set n := x.length + 1 - (j + 1) with hn
  have hlenp : (kmers (j + 1) x).length = n := by simp [kmers, hn]
  have hn1 : 1 ≤ n := by
    obtain ⟨v, hv⟩ := hne
    have : 0 < (kmers (j + 1) x).length := List.length_pos_of_mem (List.mem_toFinset.mp hv)
    omega
  have hjx : j + 1 ≤ x.length := by omega
  -- the `k`-mers `u i` and the `(k - 1)`-mers `W i`
  have hgetu : ∀ i (hi : i < (kmers (j + 1) x).length),
      (kmers (j + 1) x)[i] = (x.drop i).take (j + 1) := by
    intro i hi
    simp [kmers]
  have hlenW : (kmers j x).length = n + 1 := by simp [kmers, hn]; omega
  have hW : ∀ i i', i ≤ n → i' ≤ n → (x.drop i).take j = (x.drop i').take j → i = i' := by
    intro i i' hi hi' h
    have h1 : (kmers j x)[i]'(by omega) = (kmers j x)[i']'(by omega) := by
      simpa [kmers] using h
    exact (hnd.getElem_inj_iff).mp h1
  have hdrop : ∀ i, i < n → ((x.drop i).take (j + 1)).dropLast = (x.drop i).take j := by
    intro i hi
    rw [List.dropLast_take (by simp; omega), Nat.add_sub_cancel]
  have htail : ∀ i, i < n → ((x.drop i).take (j + 1)).tail = (x.drop (i + 1)).take j := by
    intro i hi
    obtain ⟨c, r, hcr⟩ : ∃ c r, x.drop i = c :: r := by
      cases h : x.drop i with
      | nil =>
        have := congrArg List.length h
        simp at this
        omega
      | cons c r => exact ⟨c, r, rfl⟩
    rw [hcr, List.take_succ_cons, List.tail_cons, ← List.tail_drop, hcr, List.tail_cons]
  have hmem : ∀ v, v ∈ (kmers (j + 1) x).toFinset ↔ ∃ i, i < n ∧ v = (x.drop i).take (j + 1) := by
    intro v
    simp only [List.mem_toFinset, kmers, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩
  have hadj : ∀ i i', i < n → i' < n →
      (deBruijnAdj (kmers (j + 1) x).toFinset ((x.drop i).take (j + 1))
        ((x.drop i').take (j + 1)) ↔ i' = i + 1) := by
    intro i i' hi hi'
    simp only [deBruijnAdj, kmerEdge]
    rw [htail i hi, hdrop i' hi']
    constructor
    · rintro ⟨-, -, h⟩
      exact (hW _ _ (by omega) (by omega) h).symm
    · rintro rfl
      exact ⟨(hmem _).mpr ⟨i, hi, rfl⟩, (hmem _).mpr ⟨i + 1, hi', rfl⟩, rfl⟩
  have hout : ∀ i, i + 1 < n →
      outDeg (kmers (j + 1) x).toFinset ((x.drop i).take (j + 1)) = 1 := by
    intro i hi
    rw [outDeg, card_eq_one]
    refine ⟨(x.drop (i + 1)).take (j + 1), ?_⟩
    ext v
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, hav⟩
      obtain ⟨i', hi', rfl⟩ := (hmem v).mp hv
      rw [(hadj i i' (by omega) hi').mp hav]
    · rintro rfl
      exact ⟨(hmem _).mpr ⟨i + 1, hi, rfl⟩, (hadj i (i + 1) (by omega) hi).mpr rfl⟩
  have hin : ∀ i, i + 1 < n →
      inDeg (kmers (j + 1) x).toFinset ((x.drop (i + 1)).take (j + 1)) = 1 := by
    intro i hi
    rw [inDeg, card_eq_one]
    refine ⟨(x.drop i).take (j + 1), ?_⟩
    ext v
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, hav⟩
      obtain ⟨i', hi', rfl⟩ := (hmem v).mp hv
      have := (hadj i' (i + 1) hi' hi).mp hav
      rw [show i' = i by omega]
    · rintro rfl
      exact ⟨(hmem _).mpr ⟨i, by omega, rfl⟩, (hadj i (i + 1) (by omega) hi).mpr rfl⟩
  have hpnb : IsNonBranching (kmers (j + 1) x).toFinset (kmers (j + 1) x) := by
    refine ⟨?_, fun v hv => List.mem_toFinset.mpr hv, ?_, ?_⟩
    · intro h
      rw [h] at hlenp
      simp at hlenp
      omega
    · refine List.Nodup.of_map List.dropLast ?_
      rw [List.nodup_iff_injective_get]
      intro a b hab
      simp only [List.get_eq_getElem, List.getElem_map] at hab
      have ha := a.2
      have hb := b.2
      simp only [List.length_map] at ha hb
      rw [hgetu, hgetu, hdrop _ (by omega), hdrop _ (by omega)] at hab
      have := hW _ _ (by omega) (by omega) hab
      exact Fin.ext this
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [hgetu, hgetu]
      refine ⟨(hadj i (i + 1) (by omega) (by omega)).mpr rfl, hout i (by omega), hin i (by omega)⟩
  refine ⟨kmers (j + 1) x, ⟨hpnb, fun u hu => ⟨?_, ?_⟩⟩, ?_, fun v => List.mem_toFinset.symm⟩
  · intro h
    have h1 := (List.isChain_iff_getElem.mp h.2.2.2) 0 (by simp; omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
    obtain ⟨i', hi', rfl⟩ := (hmem u).mp hu
    rw [hgetu] at h1
    have := (hadj i' 0 hi' (by omega)).mp h1.1
    omega
  · intro h
    have h1 := (List.isChain_iff_getElem.mp h.2.2.2) (n - 1) (by simp; omega)
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
    simp only [hlenp, show n - 1 + 1 - n = 0 by omega, List.getElem_cons_zero] at h1
    obtain ⟨i', hi', rfl⟩ := (hmem u).mp hu
    rw [hgetu] at h1
    have := (hadj (n - 1) i' (by omega) hi').mp h1.1
    omega
  · rintro ⟨u, hu, v, hv, hf⟩
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hu
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hv
    simp only [Option.mem_def, Option.some.injEq] at hu hv
    rw [← hu, ← hv, hgetu, hgetu, hlenp] at hf
    have := (hadj (n - 1) 0 (by omega) (by omega)).mp hf.1
    omega

variable [Fintype α]

/-- **Navigational data structure for linear sets.** A constructor `const` and a query
`neighb` such that for every linear set `S` of `k`-mers (`IsLinear k S`) and every `x ∈ S`,
`neighb (const S) x = extensions x ∩ S`; nothing is required on sets that are not linear.

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 6. -/
def IsLinearNavigationalStructure (k : ℕ) (const : Finset (List α) → List Bool)
    (neighb : List Bool → List α → Finset (List α)) : Prop :=
  ∀ S, IsLinear k S → ∀ x ∈ S, neighb (const S) x = extensions x ∩ S

/-- The string `a^n t y`. -/
private def linWord (a t : α) (n : ℕ) (y : List α) : List α :=
  List.replicate n a ++ t :: y

/-- Its set of `(n + 1)`-mers `a^{n - i} t y[..i]`, `i < n`. -/
private def linSet (a t : α) (n : ℕ) (y : List α) : Finset (List α) :=
  (range n).image fun i => treeNode a t n [] (y.take i)

omit [Fintype α] [DecidableEq α] in
private theorem drop_linWord {a t : α} {n i : ℕ} (hi : i ≤ n) (y : List α) :
    (linWord a t n y).drop i = List.replicate (n - i) a ++ t :: y := by
  rw [linWord, List.drop_append_of_le_length (by simpa using hi), List.drop_replicate]

omit [Fintype α] [DecidableEq α] in
private theorem kmers_linWord {a t : α} {n : ℕ} (hn : 1 ≤ n) {y : List α}
    (hy : y.length = n - 1) :
    kmers (n + 1) (linWord a t n y) = (List.range n).map fun i => treeNode a t n [] (y.take i) := by
  have hlen : (linWord a t n y).length + 1 - (n + 1) = n := by
    simp only [linWord, List.length_append, List.length_replicate, List.length_cons]
    omega
  rw [kmers, hlen]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n := List.mem_range.mp hi
  rw [drop_linWord hi.le, List.take_append, List.take_of_length_le (by simp; omega)]
  simp only [List.length_replicate, treeNode, List.nil_append, List.length_take, hy]
  rw [show n + 1 - (n - i) = i + 1 by omega, List.take_succ_cons,
    show n - min i (n - 1) = n - i by omega]

omit [Fintype α] [DecidableEq α] in
private theorem kmers_pred_linWord_nodup {a t : α} (hat : a ≠ t) {n : ℕ} (hn : 1 ≤ n)
    {y : List α} (hy : y.length = n - 1) : (kmers (n + 1 - 1) (linWord a t n y)).Nodup := by
  classical
  rw [Nat.add_sub_cancel, kmers]
  have hlen : (linWord a t n y).length + 1 - n = n + 1 := by
    simp only [linWord, List.length_append, List.length_replicate, List.length_cons]
    omega
  rw [hlen]
  refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
  have hi : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have hj : j ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  have key : ∀ l, l ≤ n → ((linWord a t n y).drop l).take n =
      List.replicate (n - l) a ++ (t :: y).take l := by
    intro l hl
    rw [drop_linWord hl, List.take_append, List.take_of_length_le (by simp)]
    simp only [List.length_replicate]
    rw [show n - (n - l) = l by omega]
  rw [key i hi, key j hj] at hij
  have hidx : ∀ l, l ≤ n → (List.replicate (n - l) a ++ (t :: y).take l).idxOf t =
      if l = 0 then n else n - l := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp only [Nat.sub_zero, List.take_zero, List.append_nil, ↓reduceIte]
      rw [List.idxOf_eq_length (by simp [List.mem_replicate, hat.symm]), List.length_replicate]
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [List.take_succ_cons, idxOf_replicate_append_cons hat]
      simp
  have h1 := congrArg (List.idxOf t) hij
  rw [hidx i hi, hidx j hj] at h1
  split_ifs at h1 <;> omega

omit [Fintype α] in
private theorem linSet_eq {a t : α} {n : ℕ} (hn : 1 ≤ n) {y : List α} (hy : y.length = n - 1) :
    linSet a t n y = (kmers (n + 1) (linWord a t n y)).toFinset := by
  rw [kmers_linWord hn hy, linSet]
  ext x
  simp

omit [Fintype α] in
private theorem isLinear_linSet {a t : α} (hat : a ≠ t) {n : ℕ} (hn : 1 ≤ n) {y : List α}
    (hy : y.length = n - 1) : IsLinear (n + 1) (linSet a t n y) :=
  ⟨linWord a t n y, kmers_pred_linWord_nodup hat hn hy, linSet_eq hn hy⟩

private theorem linSet_subset {a t : α} {n : ℕ} {y : List α} (hy : y.length = n - 1) :
    linSet a t n y ⊆ kmerUniverse α (n + 1) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have hi : i < n := mem_range.mp hi
  rw [mem_kmerUniverse]
  simp only [treeNode, List.length_append, List.length_replicate, List.length_cons,
    List.nil_append, List.length_take, hy]
  omega

omit [Fintype α] in
private theorem card_linSet {a t : α} (hat : a ≠ t) {n : ℕ} {y : List α}
    (hy : y.length = n - 1) : (linSet a t n y).card = n := by
  rw [linSet, card_image_of_injOn, card_range]
  intro i hi j hj h
  have hi : i < n := mem_range.mp hi
  have hj : j < n := mem_range.mp hj
  obtain ⟨-, h2⟩ := treeNode_inj hat rfl h
  have := congrArg List.length h2
  simp only [List.length_take, hy] at this
  omega

private theorem separated_linSet {a t : α} (hat : a ≠ t) {n : ℕ} {y y' : List α}
    (hy : y.length = n - 1) (hy' : y'.length = n - 1) (hne : y ≠ y') :
    ∃ u ∈ linSet a t n y, u ∈ linSet a t n y' ∧ ∃ v ∈ extForward u,
      ¬(v ∈ linSet a t n y ↔ v ∈ linSet a t n y') := by
  classical
  have hex : ∃ q, y.take q ≠ y'.take q :=
    ⟨n - 1, by rwa [List.take_of_length_le hy.le, List.take_of_length_le hy'.le]⟩
  set q := Nat.find hex with hq
  have hq1 : y.take q ≠ y'.take q := Nat.find_spec hex
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0] at hq1
    simp at hq1
  obtain ⟨p, hp⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hp1 : y.take p = y'.take p := by
    by_contra hcon
    have := Nat.find_min' hex hcon
    omega
  have hqle : q ≤ n - 1 := Nat.find_min' hex
    (by rwa [List.take_of_length_le hy.le, List.take_of_length_le hy'.le])
  have hpn : p < n := by omega
  have hpy : p < y.length := by omega
  refine ⟨treeNode a t n [] (y.take p), mem_image.mpr ⟨p, mem_range.mpr hpn, rfl⟩,
    mem_image.mpr ⟨p, mem_range.mpr hpn, by rw [hp1]⟩, treeNode a t n [] (y.take (p + 1)),
    ?_, ?_⟩
  · simp only [extForward, mem_image, mem_univ, true_and]
    refine ⟨y[p], ?_⟩
    rw [treeNode_ext (by simp; omega), List.take_succ_eq_append_getElem hpy]
  · have hmem : treeNode a t n [] (y.take (p + 1)) ∈ linSet a t n y :=
      mem_image.mpr ⟨p + 1, mem_range.mpr (by omega), rfl⟩
    have hnot : treeNode a t n [] (y.take (p + 1)) ∉ linSet a t n y' := by
      intro h
      obtain ⟨j, hj, hjeq⟩ := mem_image.mp h
      have hj : j < n := mem_range.mp hj
      obtain ⟨-, h2⟩ := treeNode_inj hat rfl hjeq
      have hlen := congrArg List.length h2
      simp only [List.length_take, hy, hy'] at hlen
      have hj' : j = p + 1 := by omega
      rw [hj', ← hp] at h2
      exact hq1 h2.symm
    tauto

/-- **Navigational lower bound for linear sets, `⌊log₂ σ^{n - 1}⌋` bits.** Let the alphabet have
`σ ≥ 2` letters and `n ≥ 1`. Every navigational data structure for linear sets of
`(n + 1)`-mers stores some linear set `S` of exactly `n` `(n + 1)`-mers in at least
`⌊log₂ σ^{n - 1}⌋` bits (`Nat.log 2` is the floor of the base-2 logarithm). The witnesses are
the `σ^{n - 1}` sets of `(n + 1)`-mers of the strings `A^n T y`, `|y| = n - 1`, whose `n`-mers
are pairwise distinct; two of them are told apart by the forward neighbour of the `k`-mer where
the strings first differ. Here `A` and `T` are any two distinct letters.

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 6 (with other witnesses). -/
theorem exists_log_le_length_of_isLinearNavigationalStructure (hα : 2 ≤ Fintype.card α)
    {n : ℕ} (hn : 1 ≤ n) {const : Finset (List α) → List Bool}
    {neighb : List Bool → List α → Finset (List α)}
    (h : IsLinearNavigationalStructure (n + 1) const neighb) :
    ∃ S ⊆ kmerUniverse α (n + 1), IsLinear (n + 1) S ∧ S.card = n ∧
      Nat.log 2 (Fintype.card α ^ (n - 1)) ≤ (const S).length := by
  obtain ⟨a, t, hat⟩ := Fintype.exists_pair_of_one_lt_card (α := α) (by omega)
  set F := (kmerUniverse α (n - 1)).image (linSet a t n) with hF
  have hsep : ∀ y ∈ kmerUniverse α (n - 1), ∀ y' ∈ kmerUniverse α (n - 1), y ≠ y' →
      NavSeparated (linSet a t n y) (linSet a t n y') := by
    intro y hy y' hy' hne
    obtain ⟨u, hu, hu', v, hv, hvv⟩ :=
      separated_linSet hat (mem_kmerUniverse.mp hy) (mem_kmerUniverse.mp hy') hne
    exact ⟨u, hu, hu', v, mem_union_left _ hv, hvv⟩
  have hinjy : Set.InjOn (linSet a t n) (kmerUniverse α (n - 1) : Set (List α)) := by
    intro y hy y' hy' heq
    by_contra hne
    obtain ⟨-, -, -, v, -, hv⟩ := hsep y hy y' hy' hne
    exact hv (by rw [heq])
  have hcardF : F.card = Fintype.card α ^ (n - 1) := by
    rw [hF, card_image_of_injOn hinjy, card_kmerUniverse]
  have hcorr : ∀ y ∈ kmerUniverse α (n - 1), ∀ x ∈ linSet a t n y,
      neighb (const (linSet a t n y)) x = extensions x ∩ linSet a t n y := fun y hy =>
    h _ (isLinear_linSet hat hn (mem_kmerUniverse.mp hy))
  have hinj : Set.InjOn const (F : Set (Finset (List α))) := by
    intro S hS S' hS' heq
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hS
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hS'
    by_contra hne
    have hyy : y ≠ y' := fun h' => hne (by rw [h'])
    exact const_ne_of_navSeparated (hcorr y hy) (hcorr y' hy') (hsep y hy y' hy' hyy) heq
  by_contra hcon
  push Not at hcon
  have hlen : ∀ S ∈ F, (const S).length < Nat.log 2 (Fintype.card α ^ (n - 1)) := by
    intro S hS
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hS
    have hy' := mem_kmerUniverse.mp hy
    exact hcon _ (linSet_subset hy') (isLinear_linSet hat hn hy') (card_linSet hat hy')
  have hlt := card_lt_two_pow_of_injOn hinj hlen
  rw [hcardF] at hlt
  have hpos : Fintype.card α ^ (n - 1) ≠ 0 := pow_ne_zero _ (by omega)
  exact absurd (Nat.pow_log_le_self 2 hpos) (not_le.mpr hlt)

/-- **Linear sets need `2n - 2` bits (`σ = 4`).** Over a `4`-letter alphabet and for `n ≥ 1`,
every navigational data structure for linear sets of `(n + 1)`-mers stores some linear set of
exactly `n` `(n + 1)`-mers in at least `2n - 2` bits (`⌊log₂ 4^{n - 1}⌋ = 2n - 2`).

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 6. -/
theorem exists_two_mul_sub_two_le_length_of_isLinearNavigationalStructure
    (hα : Fintype.card α = 4) {n : ℕ} (hn : 1 ≤ n) {const : Finset (List α) → List Bool}
    {neighb : List Bool → List α → Finset (List α)}
    (h : IsLinearNavigationalStructure (n + 1) const neighb) :
    ∃ S ⊆ kmerUniverse α (n + 1), IsLinear (n + 1) S ∧ S.card = n ∧
      2 * n - 2 ≤ (const S).length := by
  obtain ⟨S, hS, hlin, hcard, hlen⟩ :=
    exists_log_le_length_of_isLinearNavigationalStructure (by omega) hn h
  refine ⟨S, hS, hlin, hcard, ?_⟩
  rw [hα, show (4 : ℕ) ^ (n - 1) = 2 ^ (2 * (n - 1)) by rw [pow_mul]; norm_num,
    Nat.log_pow (by norm_num)] at hlen
  omega

/-- **Linear sets need `2n (1 - ε)` bits (`σ = 4`).** Over a `4`-letter alphabet and for every
`ε > 0` there are `n ≥ 1` and `k` such that every navigational data structure for linear sets of
`k`-mers stores some linear set `S` of exactly `n` `k`-mers in at least `2n (1 - ε)` bits.

Source: R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the
representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352
(arXiv:1401.5383v4), Section 6, Theorem 2 (here `n` and `k` do not depend on the structure). -/
theorem exists_le_length_of_isLinearNavigationalStructure (hα : Fintype.card α = 4) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ n k, 1 ≤ n ∧ ∀ (const : Finset (List α) → List Bool)
      (neighb : List Bool → List α → Finset (List α)),
      IsLinearNavigationalStructure k const neighb →
        ∃ S ⊆ kmerUniverse α k, IsLinear k S ∧ S.card = n ∧
          2 * n * (1 - ε) ≤ (const S).length := by
  -- Take `k = n + 1` with `n ε ≥ 1` in
  -- `exists_two_mul_sub_two_le_length_of_isLinearNavigationalStructure`; the source builds its
  -- witnesses with `k` logarithmic in `n` instead, by a counting argument.
  set n : ℕ := ⌈1 / ε⌉₊ + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hnε : 1 ≤ n * ε := by
    have h1 := Nat.le_ceil (1 / ε)
    rw [div_le_iff₀ hε] at h1
    have h2 : (n : ℝ) = ⌈1 / ε⌉₊ + 1 := by rw [hn]; push_cast; ring
    rw [h2]
    nlinarith
  refine ⟨n, n + 1, hn1, fun const neighb h => ?_⟩
  obtain ⟨S, hS, hlin, hcard, hlen⟩ :=
    exists_two_mul_sub_two_le_length_of_isLinearNavigationalStructure hα hn1 h
  refine ⟨S, hS, hlin, hcard, ?_⟩
  have hlen' : ((2 * n - 2 : ℕ) : ℝ) ≤ (const S).length := by exact_mod_cast hlen
  rw [Nat.cast_sub (by omega)] at hlen'
  push_cast at hlen'
  nlinarith

end Linear

end Domains.Biology.ComputationalBiology.KmerSetLowerBounds
