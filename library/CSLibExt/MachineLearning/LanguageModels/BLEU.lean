/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# BLEU with one reference: clipped precisions and the brevity penalty

BLEU compares a candidate sentence with a reference through the windows of $k$ consecutive tokens,
the $k$-grams. The clipped precision $p_k$ counts each $k$-gram of the candidate at most as often as
it occurs in the reference: repetitions beyond that number do not count, while a candidate that
repeats a token of the reference up to that number can still raise it. The score multiplies a
brevity penalty, $1$ for a candidate longer than the reference and $\exp(1 - |r|/|c|)$ otherwise, by
the weighted geometric mean of $p_1, \dots, p_N$, for weights $w_k > 0$ of sum $1$, which force
$N \ge 1$. The source defines BLEU for a corpus of sentences with several references each; this file
treats one sentence and one reference. The score lies in $[0, 1]$; it is $1$ exactly when the
candidate has at least $N$ tokens, is at least as long as the reference, and no $k$-gram with
$k \le N$ occurs more often in it than in the reference; with unigrams only, exactly when the
candidate is a nonempty rearrangement of the reference.

* `ngrams`, `precision`, `brevity`, `bleu`: $k$-grams, clipped precisions, the brevity penalty and
  the score.
* `precision_mem_Icc`, `precision_eq_one_iff`, `precision_replicate`: precisions lie in $[0, 1]$,
  when they are $1$, and clipping.
* `bleu_mem_Icc`, `bleu_eq_one_iff`, `bleu_one_eq_one_iff`: the score lies in $[0, 1]$, and when it
  is $1$.

A candidate with fewer than $k$ tokens has no $k$-gram; Lean's $0/0 = 0$ then gives $p_k = 0$, and
for $k \le N$ and weights $w_k > 0$ the product is $0$.

**Reading.** For the reference "the cat sat" the candidate "the the the" has the unigram precision
$1/3$, and the candidate "sat the cat" has the unigram score $1$ though its word order differs
(tests).

## References

* K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic evaluation of
  machine translation*, Proceedings of ACL 2002, 311–318.
-/

@[expose] public section

namespace Cslib.MachineLearning.BLEU

variable {α : Type*} [DecidableEq α]

/-- **The $k$-grams of a list.** For a natural number $k$ and a list $l$ of tokens, the multiset of
the windows of $k$ consecutive tokens of $l$: a list of $\ell$ tokens has $\ell + 1 - k$ of them,
none when $\ell < k$.

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
def ngrams (k : ℕ) (l : List α) : Multiset (List α) :=
  ((List.range (l.length + 1 - k)).map fun i => (l.drop i).take k : List (List α))

/-- **The clipped precision.** For a candidate $c$ and a reference $r$, lists of tokens, and a
natural number $k$, the number of $k$-grams of $c$, each counted at most as often as it occurs in
$r$, divided by the number of $k$-grams of $c$: $|C_k \cap R_k| / |C_k|$ for the multisets $C_k$ and
$R_k$ of the $k$-grams. When $c$ has fewer than $k$ tokens, Lean's $0/0 = 0$ gives the precision
$0$.

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
noncomputable def precision (k : ℕ) (c r : List α) : ℝ :=
  ((ngrams k c ∩ ngrams k r).card : ℝ) / (ngrams k c).card

/-- **The brevity penalty.** For a candidate $c$ and a reference $r$, lists of tokens, $1$ if $c$ is
longer than $r$, and $\exp(1 - |r|/|c|)$ otherwise. For the empty candidate Lean's division gives
$|r|/0 = 0$ and the value $e$; for $N \ge 1$ and weights $w_k > 0$ the score is $0$ then, since
every precision is $0$.

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
noncomputable def brevity (c r : List α) : ℝ :=
  if r.length < c.length then 1 else Real.exp (1 - (r.length : ℝ) / c.length)

/-- **The BLEU score with one reference.** For a candidate $c$ and a reference $r$, lists of tokens,
a natural number $N$ and weights $w_1, \dots, w_N$, the brevity penalty times
$\prod_{k=1}^{N} p_k^{w_k}$, with $p_k$ the clipped precision and real powers. For weights $w_k > 0$
of sum $1$, which force $N \ge 1$, the product is the weighted geometric mean of the precisions; a
precision $0$ makes it $0$, since $0^w = 0$ for $w > 0$.

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
noncomputable def bleu (N : ℕ) (w : ℕ → ℝ) (c r : List α) : ℝ :=
  brevity c r * ∏ k ∈ Finset.Icc 1 N, precision k c r ^ w k

omit [DecidableEq α] in
-- A list of `ℓ` tokens has `ℓ + 1 - k` windows of `k` tokens.
private theorem card_ngrams (k : ℕ) (l : List α) : (ngrams k l).card = l.length + 1 - k := by
  simp [ngrams]

omit [DecidableEq α] in
-- The unigrams of a list are its tokens, each as a one-token list.
private theorem ngrams_one (l : List α) : ngrams 1 l = ((l.map fun x => [x] : List (List α)) :
    Multiset (List α)) := by
  rw [ngrams, Multiset.coe_eq_coe]
  refine List.Perm.of_eq (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  have hi : i < l.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.take_one_drop_eq_of_lt_length hi]
  rfl

/-- **Clipped precisions lie in $[0, 1]$.** For a candidate $c$ and a reference $r$, lists of
tokens, and every natural number $k$, $0 \le p_k \le 1$.

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
theorem precision_mem_Icc (k : ℕ) (c r : List α) : precision k c r ∈ Set.Icc 0 1 := by
  refine ⟨by unfold precision; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Multiset.card_le_card Multiset.inter_le_left

/-- **The clipped precision is $1$ exactly when no $k$-gram occurs more often in the candidate than
in the reference.** For a candidate $c$ and a reference $r$, lists of tokens, and a natural number
$k$ at most the length of $c$, $p_k = 1$ if and only if every $k$-gram occurs in $c$ at most as
often as in $r$.

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
theorem precision_eq_one_iff {k : ℕ} {c : List α} (hk : k ≤ c.length) (r : List α) :
    precision k c r = 1 ↔ ngrams k c ≤ ngrams k r := by
  have hpos : (0 : ℝ) < (ngrams k c).card := by
    rw [card_ngrams]; exact_mod_cast (by omega : 0 < c.length + 1 - k)
  rw [precision, div_eq_one_iff_eq hpos.ne', Nat.cast_inj]
  constructor
  · intro h
    have := Multiset.eq_of_le_of_card_le Multiset.inter_le_left h.ge
    rw [← this]
    exact Multiset.inter_le_right
  · intro h
    rw [le_antisymm Multiset.inter_le_left (Multiset.le_inter le_rfl h)]

/-- **Clipping counts a repeated token at most as often as the reference has it.** For a token $t$,
a natural number $m$ and a reference $r$, the candidate made of $m$ copies of $t$ has the unigram
precision $\min(m, \#_r t)/m$, with $\#_r t$ the number of occurrences of $t$ in $r$ ($0$ for
$m = 0$).

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
theorem precision_replicate (t : α) (m : ℕ) (r : List α) :
    precision 1 (List.replicate m t) r = (min m (r.count t) : ℕ) / m := by
  have h1 : ngrams 1 (List.replicate m t) = Multiset.replicate m [t] := by
    rw [ngrams_one, List.map_replicate]
    rfl
  have h2 : Multiset.count [t] (ngrams 1 r) = r.count t := by
    rw [ngrams_one, ← Multiset.map_coe, Multiset.count_map_eq_count' _ _
      (fun x y h => List.singleton_injective h), Multiset.coe_count]
  rw [precision, h1, Multiset.replicate_inter, Multiset.card_replicate, Multiset.card_replicate, h2]

-- A candidate with fewer than `k` tokens has the precision `0` at `k`.
private theorem precision_of_lt {k : ℕ} {c : List α} (hk : c.length < k) (r : List α) :
    precision k c r = 0 := by
  have : (ngrams k c).card = 0 := by rw [card_ngrams]; omega
  rw [precision, this, Nat.cast_zero, div_zero]

-- The weights of sum `1` force `N ≥ 1`.
private theorem one_le_of_sum {N : ℕ} {w : ℕ → ℝ} (hsum : ∑ k ∈ Finset.Icc 1 N, w k = 1) :
    1 ≤ N := by
  by_contra h
  rw [show N = 0 by omega] at hsum
  simp at hsum

-- The empty candidate has the score `0`.
private theorem bleu_nil {N : ℕ} {w : ℕ → ℝ} (hw : ∀ k ∈ Finset.Icc 1 N, 0 < w k)
    (hsum : ∑ k ∈ Finset.Icc 1 N, w k = 1) (r : List α) : bleu N w [] r = 0 := by
  have hN := one_le_of_sum hsum
  rw [bleu, Finset.prod_eq_zero (i := 1) (Finset.mem_Icc.2 ⟨le_rfl, hN⟩), mul_zero]
  rw [precision_of_lt (by simp) r, Real.zero_rpow (hw 1 (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)).ne']

omit [DecidableEq α] in
-- For a nonempty candidate the brevity penalty lies in `[0, 1]`, and it is `1` exactly when the
-- candidate is at least as long as the reference.
private theorem brevity_spec {c : List α} (hc : c ≠ []) (r : List α) :
    0 ≤ brevity c r ∧ brevity c r ≤ 1 ∧ (brevity c r = 1 ↔ r.length ≤ c.length) := by
  have hcpos : (0 : ℝ) < c.length := by exact_mod_cast List.length_pos_iff.2 hc
  unfold brevity
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl, by simp only [true_iff]; omega⟩
  · have hle : (c.length : ℝ) ≤ r.length := by exact_mod_cast (by omega : c.length ≤ r.length)
    have hdiv : 1 ≤ (r.length : ℝ) / c.length := (one_le_div hcpos).2 hle
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith), ?_⟩
    rw [Real.exp_eq_one_iff]
    constructor
    · intro h0
      have : (r.length : ℝ) / c.length = 1 := by linarith
      rw [div_eq_one_iff_eq hcpos.ne'] at this
      exact_mod_cast this.le
    · intro h'
      have : (r.length : ℝ) = c.length := by exact_mod_cast (by omega : r.length = c.length)
      rw [this, div_self hcpos.ne', sub_self]

-- Each factor of the product lies in `[0, 1]`.
private theorem factor_mem {k : ℕ} {wk : ℝ} (hwk : 0 ≤ wk) (c r : List α) :
    0 ≤ precision k c r ^ wk ∧ precision k c r ^ wk ≤ 1 := by
  obtain ⟨h0, h1⟩ := precision_mem_Icc k c r
  exact ⟨Real.rpow_nonneg h0 _, Real.rpow_le_one h0 h1 hwk⟩

/-- **BLEU lies in $[0, 1]$.** For a candidate $c$ and a reference $r$, lists of tokens, a natural
number $N$ and weights $w_k > 0$ of sum $1$ over $k = 1, \dots, N$, the score lies in $[0, 1]$.

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
theorem bleu_mem_Icc {N : ℕ} {w : ℕ → ℝ} (hw : ∀ k ∈ Finset.Icc 1 N, 0 < w k)
    (hsum : ∑ k ∈ Finset.Icc 1 N, w k = 1) (c r : List α) : bleu N w c r ∈ Set.Icc 0 1 := by
  rcases eq_or_ne c [] with rfl | hc
  · rw [bleu_nil hw hsum]; exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨hb0, hb1, -⟩ := brevity_spec hc r
  have hp0 : 0 ≤ ∏ k ∈ Finset.Icc 1 N, precision k c r ^ w k :=
    Finset.prod_nonneg fun k hk => (factor_mem (hw k hk).le c r).1
  have hp1 : ∏ k ∈ Finset.Icc 1 N, precision k c r ^ w k ≤ 1 :=
    Finset.prod_le_one₀ (fun k hk => (factor_mem (hw k hk).le c r).1)
      fun k hk => (factor_mem (hw k hk).le c r).2
  exact ⟨mul_nonneg hb0 hp0, by rw [bleu]; nlinarith⟩

/-- **BLEU is $1$ exactly when the candidate has at least $N$ tokens, is at least as long as the
reference, and no $k$-gram with $k \le N$ occurs more often in it than in the reference.** For a
candidate $c$ and a reference $r$, lists of tokens, a natural number $N$ and weights $w_k > 0$ of
sum $1$ over $k = 1, \dots, N$, the score is $1$ if and only if $c$ has at least $N$ tokens, $c$ is
at least as long as $r$, and for every $k \le N$ every $k$-gram occurs in $c$ at most as often as in
$r$.

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
theorem bleu_eq_one_iff {N : ℕ} {w : ℕ → ℝ} (hw : ∀ k ∈ Finset.Icc 1 N, 0 < w k)
    (hsum : ∑ k ∈ Finset.Icc 1 N, w k = 1) (c r : List α) :
    bleu N w c r = 1 ↔
      N ≤ c.length ∧ r.length ≤ c.length ∧ ∀ k ∈ Finset.Icc 1 N, ngrams k c ≤ ngrams k r := by
  have hN := one_le_of_sum hsum
  constructor
  · intro h
    rcases eq_or_ne c [] with rfl | hc
    · rw [bleu_nil hw hsum] at h; exact absurd h zero_ne_one
    obtain ⟨hb0, hb1, hbiff⟩ := brevity_spec hc r
    set p := ∏ k ∈ Finset.Icc 1 N, precision k c r ^ w k with hp
    have hp0 : 0 ≤ p := Finset.prod_nonneg fun k hk => (factor_mem (hw k hk).le c r).1
    have hp1 : p ≤ 1 := Finset.prod_le_one₀ (fun k hk => (factor_mem (hw k hk).le c r).1)
      fun k hk => (factor_mem (hw k hk).le c r).2
    rw [bleu, ← hp] at h
    have hb : brevity c r = 1 := by nlinarith
    have hpe : p = 1 := by nlinarith
    -- every factor is `1`, so every precision is `1`
    have hfac : ∀ k ∈ Finset.Icc 1 N, precision k c r = 1 := by
      intro k hk
      have hrest : ∏ j ∈ (Finset.Icc 1 N).erase k, precision j c r ^ w j ≤ 1 :=
        Finset.prod_le_one₀ (fun j hj => (factor_mem (hw j (Finset.mem_of_mem_erase hj)).le c r).1)
          fun j hj => (factor_mem (hw j (Finset.mem_of_mem_erase hj)).le c r).2
      have hrest0 : 0 ≤ ∏ j ∈ (Finset.Icc 1 N).erase k, precision j c r ^ w j :=
        Finset.prod_nonneg fun j hj => (factor_mem (hw j (Finset.mem_of_mem_erase hj)).le c r).1
      have hsplit := Finset.mul_prod_erase (Finset.Icc 1 N) (fun j => precision j c r ^ w j) hk
      rw [← hp, hpe] at hsplit
      obtain ⟨hk0, hk1⟩ := factor_mem (k := k) (hw k hk).le c r
      have hone : precision k c r ^ w k = 1 := by nlinarith
      obtain ⟨hq0, hq1⟩ := precision_mem_Icc k c r
      by_contra hne
      have := Real.rpow_lt_one hq0 (lt_of_le_of_ne hq1 hne) (hw k hk)
      linarith
    have hlen : ∀ k ∈ Finset.Icc 1 N, k ≤ c.length := by
      intro k hk
      by_contra hlt
      have := hfac k hk
      rw [precision_of_lt (by omega) r] at this
      exact zero_ne_one this
    refine ⟨hlen N (Finset.mem_Icc.2 ⟨hN, le_rfl⟩), hbiff.1 hb, fun k hk => ?_⟩
    exact (precision_eq_one_iff (hlen k hk) r).1 (hfac k hk)
  · rintro ⟨hNc, hrc, hle⟩
    have hc : c ≠ [] := by rintro rfl; simp at hNc; omega
    obtain ⟨-, -, hbiff⟩ := brevity_spec hc r
    rw [bleu, hbiff.2 hrc, one_mul]
    refine Finset.prod_eq_one fun k hk => ?_
    have hk' := Finset.mem_Icc.1 hk
    rw [(precision_eq_one_iff (by omega) r).2 (hle k hk), Real.one_rpow]

/-- **With unigrams only, BLEU is $1$ exactly when the candidate is a nonempty rearrangement of the
reference.** For a candidate $c$ and a reference $r$, lists of tokens, and the weight $w_1 = 1$, the
score with $N = 1$ is $1$ if and only if $c$ is nonempty and a permutation of $r$.

Source: in substance, K. Papineni, S. Roukos, T. Ward and W.-J. Zhu, *BLEU: a method for automatic
evaluation of machine translation*, Proceedings of ACL 2002, 311–318, with one sentence and one
reference. -/
theorem bleu_one_eq_one_iff {w : ℕ → ℝ} (hw : w 1 = 1) (c r : List α) :
    bleu 1 w c r = 1 ↔ c ≠ [] ∧ c.Perm r := by
  have hw' : ∀ k ∈ Finset.Icc 1 1, 0 < w k := fun k hk => by
    rw [Finset.Icc_self, Finset.mem_singleton] at hk; rw [hk, hw]; exact one_pos
  have hsum : ∑ k ∈ Finset.Icc 1 1, w k = 1 := by simp [hw]
  rw [bleu_eq_one_iff hw' hsum, Finset.Icc_self]
  simp only [Finset.mem_singleton, forall_eq, ngrams_one]
  have hinj : Function.Injective fun x : α => [x] := fun x y h => List.singleton_injective h
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨List.ne_nil_of_length_pos h1, ?_⟩
    rw [← Multiset.map_coe, ← Multiset.map_coe] at h3
    have hcard : (Multiset.map (fun x => [x]) (r : Multiset α)).card ≤
        (Multiset.map (fun x => [x]) (c : Multiset α)).card := by simpa using h2
    have := Multiset.eq_of_le_of_card_le h3 hcard
    exact Multiset.coe_eq_coe.1 (Multiset.map_injective hinj this)
  · rintro ⟨hc, hp⟩
    refine ⟨List.length_pos_iff.2 hc, hp.length_eq.symm.le, ?_⟩
    rw [Multiset.coe_eq_coe.2 (hp.map _)]

end Cslib.MachineLearning.BLEU
