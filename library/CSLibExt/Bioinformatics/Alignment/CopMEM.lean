/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
public import CSLibExt.Bioinformatics.Alignment.MaximalMatches
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Floor

/-!
# Coprime sampling of both genomes (copMEM)

copMEM finds the maximal exact matches (MEMs) of length at least `L` between a reference `R`, of
length `n₁`, and a query `Q`, of length `n₂`, by seed and extend. It fixes a seed length `K ≤ L`
and two steps `k₁` and `k₂`, takes the `K`-mers of `R` that start at the multiples of `k₁` and
those of `Q` that start at the multiples of `k₂`, pairs equal ones (the seed hits), and extends
each hit to the left and to the right as far as the letters agree.

Strings are lists over a type with decidable equality, with zero-based positions, and a MEM of
length at least `L` is `IsMaximalMatch [] R Q L a b ℓ`: the windows `R[a, a + ℓ)` and `Q[b, b + ℓ)`
are equal, `ℓ ≥ 1`, `ℓ ≥ L`, and the match extends by one letter neither to the left nor to the
right.

## Main definitions

* `sampledPositions n k K`: the positions `p` sampled with step `k` from a string of length `n`,
  the multiples of `k` with `p + K ≤ n`.
* `IsSeedHit R Q k₁ k₂ K p q`: `p` and `q` are sampled positions of `R` (step `k₁`) and of `Q`
  (step `k₂`) at which the `K`-mers of `R` and `Q` are equal.
* `extendSeed R Q K p q`: the `K`-letter match at `p` and `q` extended to the left and to the right
  as far as the letters agree, as a triple (start in `R`, start in `Q`, length).

## Main statements

* `copMEM_sampling_finds_long_mems`: for coprime positive `k₁` and `k₂`, `r₁ < k₁` and `r < k₂`,
  some `i k₁ + r₁` with `i < k₂` equals `j k₂ + r` for a natural number `j` (Proposition 1 of the
  source). For coprime positive steps `k₁`, `k₂` and `K ≤ L` with `k₁ k₂ ≤ L - K + 1`, every MEM
  of length at least `L` contains a seed hit at the same offset in both strings, and extending it
  gives the MEM; for `K ≥ 1`, at most `⌈n₁ / k₁⌉` positions of `R` and `⌈n₂ / k₂⌉` of `Q` are
  sampled. For `K ≤ L`, the same holds for the single-genome steps `L - K + 1` and `1`.
* `isMaximalMatch_extendSeed`: for `K ≥ 1`, extending a `K`-letter match of `R` and `Q` gives a
  MEM.

## Implementation notes

The hash table of the reference `K`-mers and the order in which the query `K`-mers are looked up
are not modelled: the seed hits are all pairs of sampled positions with equal `K`-mers, and the
`K`-mers processed are those at the sampled positions.

## References

* S. Grabowski and W. Bieniecki, *copMEM: Finding maximal exact matches via sampling both
  genomes*, arXiv:1805.08816 (2018), section Methods and Proposition 1,
  <https://doi.org/10.48550/arXiv.1805.08816>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Alignment.CopMEM

open Cslib.Algorithms.Lean.SuffixArray Cslib.Bioinformatics.Alignment.MaximalMatches

variable {α : Type*}

-- The positions that copMEM samples with step `k` from a string of length `n`, for the seed length
-- `K`: the multiples `p` of `k` with `p + K ≤ n`, at which a `K`-mer of the string starts.
def sampledPositions (n k K : ℕ) : Finset ℕ :=
  (Finset.range (n + 1 - K)).filter (k ∣ ·)

theorem mem_sampledPositions {n k K p : ℕ} :
    p ∈ sampledPositions n k K ↔ k ∣ p ∧ p + K ≤ n := by
  rw [sampledPositions, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hk⟩
    exact ⟨hk, by omega⟩
  · rintro ⟨hk, hp⟩
    exact ⟨by omega, hk⟩

-- For `K ≥ 1`, at most `⌈n / k⌉` positions are sampled: `p ↦ p / k` maps them injectively into
-- `[0, ⌈n / k⌉)`.
theorem card_sampledPositions_le {n k K : ℕ} (hk : 0 < k) (hK : 0 < K) :
    (sampledPositions n k K).card ≤ ⌈(n : ℚ) / k⌉₊ := by
  calc (sampledPositions n k K).card ≤ (Finset.range ⌈(n : ℚ) / k⌉₊).card := by
        apply Finset.card_le_card_of_injOn (· / k)
        · intro p hp
          obtain ⟨⟨m, rfl⟩, hpn⟩ := mem_sampledPositions.mp (Finset.mem_coe.mp hp)
          rw [Finset.mem_coe, Finset.mem_range]
          change k * m / k < ⌈(n : ℚ) / k⌉₊
          rw [Nat.mul_div_cancel_left m hk, Nat.lt_ceil, lt_div_iff₀ (by exact_mod_cast hk)]
          have hmk : m * k < n := by
            rw [Nat.mul_comm]
            omega
          exact_mod_cast hmk
        · intro p hp p' hp' h
          obtain ⟨⟨m, rfl⟩, -⟩ := mem_sampledPositions.mp (Finset.mem_coe.mp hp)
          obtain ⟨⟨m', rfl⟩, -⟩ := mem_sampledPositions.mp (Finset.mem_coe.mp hp')
          simp only [Nat.mul_div_cancel_left _ hk] at h
          rw [h]
    _ = ⌈(n : ℚ) / k⌉₊ := Finset.card_range _

-- The number-theoretic core (Proposition 1 of copMEM), from the Chinese remainder theorem.
theorem exists_mul_add_eq_mul_add {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hco : k₁.Coprime k₂) {r₁ r : ℕ} (hr₁ : r₁ < k₁) (hr : r < k₂) :
    ∃ i < k₂, ∃ j, i * k₁ + r₁ = j * k₂ + r := by
  set c : ℕ := (Nat.chineseRemainder hco r₁ r).1
  have hlt : c < k₁ * k₂ := Nat.chineseRemainder_lt_mul hco r₁ r hk₁.ne' hk₂.ne'
  have hc₁ : c % k₁ = r₁ := by
    have h := (Nat.chineseRemainder hco r₁ r).2.1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁] at h
    exact h
  have hc₂ : c % k₂ = r := by
    have h := (Nat.chineseRemainder hco r₁ r).2.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at h
    exact h
  refine ⟨c / k₁, Nat.div_lt_of_lt_mul hlt, c / k₂, ?_⟩
  have e₁ := Nat.div_add_mod c k₁
  have e₂ := Nat.div_add_mod c k₂
  rw [hc₁] at e₁
  rw [hc₂] at e₂
  rw [Nat.mul_comm (c / k₁), Nat.mul_comm (c / k₂)]
  omega

-- `(k - a % k) % k` is the residue of `-a` modulo `k`.
private theorem dvd_add_sub_mod {k : ℕ} (hk : 0 < k) (a : ℕ) : k ∣ a + (k - a % k) % k := by
  rcases Nat.eq_zero_or_pos (a % k) with h | h
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact Nat.dvd_of_mod_eq_zero h
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt hk h)]
    have hmod := Nat.mod_lt a hk
    have hdm := Nat.div_add_mod a k
    exact ⟨a / k + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

-- Equal windows have equal subwindows at the same offset.
private theorem take_drop_add_eq {R Q : List α} {a b ℓ u m : ℕ}
    (h : (R.drop a).take ℓ = (Q.drop b).take ℓ) (hum : u + m ≤ ℓ) :
    (R.drop (a + u)).take m = (Q.drop (b + u)).take m := by
  have key (S : List α) (c : ℕ) :
      (S.drop (c + u)).take m = (((S.drop c).take ℓ).drop u).take m := by
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rw [key R a, key Q b, h]

private theorem getElem?_eq_of_take_eq {x y : List α} {n i : ℕ} (h : x.take n = y.take n)
    (hi : i < n) : x[i]? = y[i]? := by
  rw [← List.getElem?_take_of_lt hi, h, List.getElem?_take_of_lt hi]

/-- For `s ≤ p ≤ R.length`, the first `s` letters of the reversed prefix `R[0, p)` are the window
`R[p - s, p)` reversed. -/
private theorem take_reverse_take {R : List α} {s p : ℕ} (hsp : s ≤ p) (hp : p ≤ R.length) :
    (R.take p).reverse.take s = ((R.drop (p - s)).take s).reverse := by
  rw [List.take_reverse, List.length_take, Nat.min_eq_left hp, List.drop_take,
    Nat.sub_sub_self hsp]

/-- For `i < p ≤ R.length`, the letter at position `i` of the reversed prefix `R[0, p)` is
`R[p - 1 - i]`. -/
private theorem getElem?_reverse_take {R : List α} {i p : ℕ} (hi : i < p) (hp : p ≤ R.length) :
    (R.take p).reverse[i]? = R[p - 1 - i]? := by
  rw [List.getElem?_reverse (by rw [List.length_take]; omega), List.length_take,
    Nat.min_eq_left hp, List.getElem?_take_of_lt (by omega)]

section DecidableEq

variable [DecidableEq α]

-- A seed hit of copMEM with steps `k₁` and `k₂` and seed length `K`: sampled positions `p` of `R`
-- and `q` of `Q` at which the `K`-mers `R[p, p + K)` and `Q[q, q + K)` are equal.
def IsSeedHit (R Q : List α) (k₁ k₂ K p q : ℕ) : Prop :=
  p ∈ sampledPositions R.length k₁ K ∧ q ∈ sampledPositions Q.length k₂ K ∧
    (R.drop p).take K = (Q.drop q).take K

-- Whether a pair of positions is a seed hit is decidable.
instance decidableIsSeedHit (R Q : List α) (k₁ k₂ K p q : ℕ) :
    Decidable (IsSeedHit R Q k₁ k₂ K p q) := by
  unfold IsSeedHit
  infer_instance

-- The extension of the `K`-letter match of `R` and `Q` at `p` and `q`: to the left over the longest
-- common suffix of `R[0, p)` and `Q[0, q)`, of length `s`, and to the right over the longest common
-- prefix of the suffixes of `R` at `p + K` and of `Q` at `q + K`, of length `e`. The result
-- `(p - s, q - s, s + K + e)` is the start in `R`, the start in `Q` and the length.
def extendSeed (R Q : List α) (K p q : ℕ) : ℕ × ℕ × ℕ :=
  let s := lcp (R.take p).reverse (Q.take q).reverse
  let e := lcp (R.drop (p + K)) (Q.drop (q + K))
  (p - s, q - s, s + K + e)

-- The longest common prefix of `x` and `y` has length `n` when `x` and `y` agree on their first
-- `n` letters and differ at position `n`, or one of them ends there.
private theorem lcp_eq_of {x y : List α} {n : ℕ} (hx : n ≤ x.length) (hy : n ≤ y.length)
    (h : x.take n = y.take n) (hstop : n < x.length → n < y.length → x[n]? ≠ y[n]?) :
    lcp x y = n := by
  apply le_antisymm
  · by_contra hlt
    obtain ⟨hmin, htake⟩ := le_lcp_iff.mp (Nat.succ_le_of_lt (not_le.mp hlt))
    have h₁ := hmin.trans (Nat.min_le_left _ _)
    have h₂ := hmin.trans (Nat.min_le_right _ _)
    exact hstop h₁ h₂ (getElem?_eq_of_take_eq htake (Nat.lt_succ_self n))
  · exact le_lcp_iff.mpr ⟨Nat.le_min.mpr ⟨hx, hy⟩, h⟩

-- Extending a `K`-letter match that lies inside a maximal exact match, at the same offset `t` in
-- both strings, gives back the maximal exact match.
theorem extendSeed_eq_of_isMaximalMatch {U : List (List α)} {R Q : List α} {L a b ℓ K t : ℕ}
    (hmem : IsMaximalMatch U R Q L a b ℓ) (htK : t + K ≤ ℓ) :
    extendSeed R Q K (a + t) (b + t) = (a, b, ℓ) := by
  obtain ⟨-, ha, hb, hw, hleft, hright, -, -⟩ := hmem
  have hs : lcp (R.take (a + t)).reverse (Q.take (b + t)).reverse = t := by
    apply lcp_eq_of
    · rw [List.length_reverse, List.length_take]
      omega
    · rw [List.length_reverse, List.length_take]
      omega
    · have hwt : (R.drop a).take t = (Q.drop b).take t := by
        simpa only [Nat.add_zero] using take_drop_add_eq (u := 0) (m := t) hw (by omega)
      rw [take_reverse_take (by omega) (by omega), take_reverse_take (by omega) (by omega),
        Nat.add_sub_cancel, Nat.add_sub_cancel, hwt]
    · rw [List.length_reverse, List.length_take, List.length_reverse, List.length_take]
      intro h₁ h₂
      rw [getElem?_reverse_take (by omega) (by omega), getElem?_reverse_take (by omega) (by omega)]
      have ha1 : a + t - 1 - t = a - 1 := by omega
      have hb1 : b + t - 1 - t = b - 1 := by omega
      rw [ha1, hb1]
      rcases hleft with h | h | h
      · omega
      · omega
      · exact h
  have he : lcp (R.drop (a + t + K)) (Q.drop (b + t + K)) = ℓ - (t + K) := by
    apply lcp_eq_of
    · rw [List.length_drop]
      omega
    · rw [List.length_drop]
      omega
    · rw [Nat.add_assoc a, Nat.add_assoc b]
      exact take_drop_add_eq hw (by omega)
    · rw [List.length_drop, List.length_drop]
      intro h₁ h₂
      rw [List.getElem?_drop, List.getElem?_drop]
      have ha1 : a + t + K + (ℓ - (t + K)) = a + ℓ := by omega
      have hb1 : b + t + K + (ℓ - (t + K)) = b + ℓ := by omega
      rw [ha1, hb1]
      rcases hright with h | h | h
      · omega
      · omega
      · exact h
  simp only [extendSeed, hs, he, Prod.mk.injEq]
  omega

-- Past the longest common prefix of `x` and `y`, both lists continue with different letters, or one
-- of them ends.
private theorem getElem?_lcp_ne {x y : List α} (hx : lcp x y < x.length) (hy : lcp x y < y.length) :
    x[lcp x y]? ≠ y[lcp x y]? := by
  intro h
  have hle : lcp x y + 1 ≤ lcp x y := le_lcp_iff.mpr ⟨Nat.le_min.mpr ⟨hx, hy⟩, by
    rw [List.take_add_one, List.take_add_one, take_lcp_eq, h]⟩
  omega

-- Conversely, extending a `K`-letter match of `R` and `Q` with `K ≥ 1` gives a maximal exact match,
-- of length at least `L` for every `L` up to its length.
theorem isMaximalMatch_extendSeed {R Q : List α} {K p q L : ℕ} (hK : 0 < K)
    (hp : p + K ≤ R.length) (hq : q + K ≤ Q.length) (hw : (R.drop p).take K = (Q.drop q).take K)
    (hL : L ≤ (extendSeed R Q K p q).2.2) :
    IsMaximalMatch [] R Q L (extendSeed R Q K p q).1 (extendSeed R Q K p q).2.1
      (extendSeed R Q K p q).2.2 := by
  simp only [extendSeed] at hL ⊢
  set s := lcp (R.take p).reverse (Q.take q).reverse with hs
  set e := lcp (R.drop (p + K)) (Q.drop (q + K)) with he
  have hRl : ((R.take p).reverse).length = p := by
    rw [List.length_reverse, List.length_take]
    omega
  have hQl : ((Q.take q).reverse).length = q := by
    rw [List.length_reverse, List.length_take]
    omega
  have hsmin := Nat.le_min.mpr
    ⟨lcp_le_left (R.take p).reverse (Q.take q).reverse,
      lcp_le_right (R.take p).reverse (Q.take q).reverse⟩
  have hemin := Nat.le_min.mpr
    ⟨lcp_le_left (R.drop (p + K)) (Q.drop (q + K)),
      lcp_le_right (R.drop (p + K)) (Q.drop (q + K))⟩
  rw [← hs, hRl, hQl] at hsmin
  rw [← he, List.length_drop, List.length_drop] at hemin
  have hsp : s ≤ p := hsmin.trans (Nat.min_le_left _ _)
  have hsq : s ≤ q := hsmin.trans (Nat.min_le_right _ _)
  have heR : e ≤ R.length - (p + K) := hemin.trans (Nat.min_le_left _ _)
  have heQ : e ≤ Q.length - (q + K) := hemin.trans (Nat.min_le_right _ _)
  -- The three pieces of the extended windows agree: the left extension, the seed and the right
  -- extension.
  have hleftw : (R.drop (p - s)).take s = (Q.drop (q - s)).take s := by
    have h := take_lcp_eq (R.take p).reverse (Q.take q).reverse
    rw [← hs, take_reverse_take hsp (by omega), take_reverse_take hsq (by omega),
      List.reverse_inj] at h
    exact h
  have hrightw : (R.drop (p + K)).take e = (Q.drop (q + K)).take e := take_lcp_eq _ _
  have hsplit (S : List α) (c : ℕ) (hc : s ≤ c) :
      (S.drop (c - s)).take (s + K + e) =
        (S.drop (c - s)).take s ++ ((S.drop c).take K ++ (S.drop (c + K)).take e) := by
    rw [Nat.add_assoc, List.take_add, List.drop_drop, Nat.sub_add_cancel hc, List.take_add,
      List.drop_drop]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, hL, by simp⟩
  · rw [hsplit R p hsp, hsplit Q q hsq, hleftw, hw, hrightw]
  · by_cases hps : s < p
    · by_cases hqs : s < q
      · right
        right
        have hne := getElem?_lcp_ne (x := (R.take p).reverse) (y := (Q.take q).reverse)
          (by rw [← hs, hRl]; exact hps) (by rw [← hs, hQl]; exact hqs)
        rw [← hs, getElem?_reverse_take hps (by omega),
          getElem?_reverse_take hqs (by omega)] at hne
        rwa [show p - s - 1 = p - 1 - s by omega, show q - s - 1 = q - 1 - s by omega]
      · right
        left
        omega
    · left
      omega
  · by_cases hRe : e < R.length - (p + K)
    · by_cases hQe : e < Q.length - (q + K)
      · right
        right
        have hne := getElem?_lcp_ne (x := R.drop (p + K)) (y := Q.drop (q + K))
          (by rw [← he, List.length_drop]; exact hRe) (by rw [← he, List.length_drop]; exact hQe)
        rw [← he, List.getElem?_drop, List.getElem?_drop] at hne
        rwa [show p - s + (s + K + e) = p + K + e by omega,
          show q - s + (s + K + e) = q + K + e by omega]
      · right
        left
        omega
    · left
      omega

-- The correctness of copMEM sampling: a maximal exact match of length at least `L` contains a seed
-- hit at the same offset `t` in both strings.
theorem exists_isSeedHit_of_isMaximalMatch {U : List (List α)} {R Q : List α}
    {k₁ k₂ K L a b ℓ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hco : k₁.Coprime k₂) (hKL : K ≤ L)
    (hk : k₁ * k₂ ≤ L - K + 1) (hmem : IsMaximalMatch U R Q L a b ℓ) :
    ∃ t, t + K ≤ ℓ ∧ IsSeedHit R Q k₁ k₂ K (a + t) (b + t) := by
  obtain ⟨-, ha, hb, hw, -, -, hLℓ, -⟩ := hmem
  obtain ⟨i, hi, j, hij⟩ := exists_mul_add_eq_mul_add hk₁ hk₂ hco
    (Nat.mod_lt (k₁ - a % k₁) hk₁) (Nat.mod_lt (k₂ - b % k₂) hk₂)
  set r₁ := (k₁ - a % k₁) % k₁ with hr₁
  set r := (k₂ - b % k₂) % k₂ with hr
  -- The offset `t = i k₁ + r₁ = j k₂ + r` is below `k₁ k₂`.
  have hr₁lt : r₁ < k₁ := Nat.mod_lt _ hk₁
  have hik : (i + 1) * k₁ ≤ k₂ * k₁ := Nat.mul_le_mul_right _ hi
  have hsucc : (i + 1) * k₁ = i * k₁ + k₁ := Nat.succ_mul i k₁
  have hcomm : k₂ * k₁ = k₁ * k₂ := Nat.mul_comm k₂ k₁
  refine ⟨i * k₁ + r₁, by omega, ?_, ?_, ?_⟩
  · rw [mem_sampledPositions]
    refine ⟨?_, by omega⟩
    have h := dvd_add_sub_mod hk₁ a
    rw [← hr₁] at h
    rw [show a + (i * k₁ + r₁) = a + r₁ + i * k₁ by omega]
    exact Nat.dvd_add h (Nat.dvd_mul_left k₁ i)
  · rw [mem_sampledPositions]
    refine ⟨?_, by omega⟩
    have h := dvd_add_sub_mod hk₂ b
    rw [← hr] at h
    rw [hij, show b + (j * k₂ + r) = b + r + j * k₂ by omega]
    exact Nat.dvd_add h (Nat.dvd_mul_left k₂ j)
  · exact take_drop_add_eq hw (by omega)

/-- **copMEM: coprime sampling of both genomes finds every long maximal exact match.**
(Grabowski and Bieniecki 2018.) Strings are lists over a type with decidable equality, with
zero-based positions. Let $R$ (the reference, of length $n_1$) and $Q$ (the query, of length $n_2$)
be such lists. A *maximal exact match* (MEM) of length at least $L$ is a triple $(a, b, \ell)$ of
natural numbers with $\ell \ge 1$, $\ell \ge L$, $a + \ell \le n_1$, $b + \ell \le n_2$ and
$R[a, a + \ell) = Q[b, b + \ell)$ that extends by one letter neither to the left ($a = 0$, or
$b = 0$, or $R[a - 1] \ne Q[b - 1]$) nor to the right ($a + \ell = n_1$, or $b + \ell = n_2$, or
$R[a + \ell] \ne Q[b + \ell]$), that is, `IsMaximalMatch` with no uniqueness condition. For a seed
length $K$ and steps $k_1$ and $k_2$, the sampled positions of $R$ are the multiples $p$ of $k_1$
with $p + K \le n_1$, and those of $Q$ the multiples $q$ of $k_2$ with $q + K \le n_2$. A *seed
hit* is a pair $(p, q)$ of sampled positions of $R$ and of $Q$ with $R[p, p + K) = Q[q, q + K)$.
Extending it means extending this match to the left over the longest common suffix of $R[0, p)$
and $Q[0, q)$, of length $s$, and to the right over the longest common prefix of the suffixes of
$R$ at $p + K$ and of $Q$ at $q + K$, of length $e$, which gives the triple
$(p - s, q - s, s + K + e)$. Then:

1. (Number-theoretic core.) Let $k_1$ and $k_2$ be coprime positive integers and
   $r_1 \in \{0, \dots, k_1 - 1\}$. For every $r \in \{0, \dots, k_2 - 1\}$ there are
   $i \in \{0, \dots, k_2 - 1\}$ and a natural number $j$ with $i k_1 + r_1 = j k_2 + r$.
2. (Correctness of copMEM sampling.) Let $k_1$ and $k_2$ be positive integers with
   $\gcd(k_1, k_2) = 1$, and let $K \le L$ with $k_1 k_2 \le L - K + 1$. Every MEM
   $(a, b, \ell)$ of length at least $L$ has an offset $t$ with $t + K \le \ell$ such that
   $(a + t, b + t)$ is a seed hit, so that $k_1$ divides $a + t$ and $k_2$ divides $b + t$, and
   extending this seed hit gives $(a, b, \ell)$. Moreover, if $K \ge 1$, at most
   $\lceil n_1 / k_1 \rceil$ positions of $R$ and at most $\lceil n_2 / k_2 \rceil$ positions of
   $Q$ are sampled.
3. (The single-genome scheme, the case $k_2 = 1$.) Let $K \le L$. With the steps
   $k_1 = L - K + 1$ and $k_2 = 1$, every MEM $(a, b, \ell)$ of length at least $L$ has an offset
   $t$ with $t + K \le \ell$ such that $(a + t, b + t)$ is a seed hit, and extending this seed hit
   gives $(a, b, \ell)$.

Source: S. Grabowski and W. Bieniecki, *copMEM: Finding maximal exact matches via sampling both
genomes*, arXiv:1805.08816 (2018), section Methods and Proposition 1. -/
theorem copMEM_sampling_finds_long_mems :
    (∀ k₁ k₂ : ℕ, 0 < k₁ → 0 < k₂ → k₁.Coprime k₂ → ∀ r₁ < k₁, ∀ r < k₂,
      ∃ i < k₂, ∃ j, i * k₁ + r₁ = j * k₂ + r) ∧
    (∀ (R Q : List α) (k₁ k₂ K L : ℕ), 0 < k₁ → 0 < k₂ → k₁.Coprime k₂ → K ≤ L →
      k₁ * k₂ ≤ L - K + 1 →
      (∀ a b ℓ, IsMaximalMatch [] R Q L a b ℓ → ∃ t, t + K ≤ ℓ ∧
        IsSeedHit R Q k₁ k₂ K (a + t) (b + t) ∧ extendSeed R Q K (a + t) (b + t) = (a, b, ℓ)) ∧
      (0 < K → (sampledPositions R.length k₁ K).card ≤ ⌈(R.length : ℚ) / k₁⌉₊ ∧
        (sampledPositions Q.length k₂ K).card ≤ ⌈(Q.length : ℚ) / k₂⌉₊)) ∧
    (∀ (R Q : List α) (K L : ℕ), K ≤ L → ∀ a b ℓ, IsMaximalMatch [] R Q L a b ℓ →
      ∃ t, t + K ≤ ℓ ∧ IsSeedHit R Q (L - K + 1) 1 K (a + t) (b + t) ∧
        extendSeed R Q K (a + t) (b + t) = (a, b, ℓ)) := by
  have corollary (R Q : List α) (k₁ k₂ K L : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
      (hco : k₁.Coprime k₂) (hKL : K ≤ L) (hk : k₁ * k₂ ≤ L - K + 1) (a b ℓ : ℕ)
      (hmem : IsMaximalMatch [] R Q L a b ℓ) : ∃ t, t + K ≤ ℓ ∧
        IsSeedHit R Q k₁ k₂ K (a + t) (b + t) ∧ extendSeed R Q K (a + t) (b + t) = (a, b, ℓ) := by
    obtain ⟨t, htK, hhit⟩ := exists_isSeedHit_of_isMaximalMatch hk₁ hk₂ hco hKL hk hmem
    exact ⟨t, htK, hhit, extendSeed_eq_of_isMaximalMatch hmem htK⟩
  refine ⟨fun k₁ k₂ hk₁ hk₂ hco r₁ hr₁ r hr => exists_mul_add_eq_mul_add hk₁ hk₂ hco hr₁ hr,
    fun R Q k₁ k₂ K L hk₁ hk₂ hco hKL hk => ⟨corollary R Q k₁ k₂ K L hk₁ hk₂ hco hKL hk,
      fun hK => ⟨card_sampledPositions_le hk₁ hK, card_sampledPositions_le hk₂ hK⟩⟩,
    fun R Q K L hKL => corollary R Q (L - K + 1) 1 K L (Nat.succ_pos _) Nat.one_pos
      (Nat.coprime_one_right _) hKL (Nat.mul_one _).le⟩

end DecidableEq

end Cslib.Bioinformatics.Alignment.CopMEM
