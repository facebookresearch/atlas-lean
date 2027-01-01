/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Infix
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.List.FinRange

/-!
# Greedy longest-match tokenization against the fewest tokens

A vocabulary is a finite set of strings over an alphabet that contains every single symbol, so that
every string can be written as a sequence of tokens. Greedy tokenization is the rule of longest
match from the left: it takes the longest token that is a prefix of what is left, until nothing is
left. It never uses fewer tokens than the fewest possible, and never more than the length of the
string, which is at most $L$ times the fewest when tokens have length at most $L$. If every nonempty
suffix of a token is a token, greedy uses the fewest tokens on every string, whatever the prefixes
of the tokens. Without this condition greedy can use $L/2$ times the fewest tokens.

* `prefixLength`, `greedyCount`: the length of the longest token that is a prefix of a string, and
  the number of tokens of greedy tokenization.
* `IsTokenization`, `minTokens`: a sequence of tokens whose concatenation is the string, and the
  fewest tokens.
* `exists_greedy_tokenization`: for a vocabulary with every single symbol, greedy produces a
  tokenization.
* `minTokens_le_greedyCount`: for a vocabulary with every single symbol and tokens of length at most
  $L$, the fewest tokens are at most the greedy count, which is at most the length of the string,
  which is at most $L$ times the fewest tokens.
* `greedyCount_eq_minTokens`: for a vocabulary with every single symbol in which every nonempty
  suffix of a token is a token, greedy uses the fewest tokens on every string.
* `exampleVocab`, `example_ratio`: for $L \ge 2$, a vocabulary of tokens of length at most $L$ on
  which greedy uses $nL$ tokens for a string with $2n$ tokens at the fewest.

**Reading.** With the symbols $a$, $b$, $c_1$, $c_2$, $c_3$ and the tokens $ab$ and $b c_1 c_2 c_3$
besides the single symbols, the string of ten blocks $a b c_1 c_2 c_3$ takes $40$ tokens greedily
and $20$ at the fewest (tests).

## References

* Y. Wu et al., *Google's Neural Machine Translation System: Bridging the Gap between Human and
  Machine Translation*, 2016.
* C. W. Schmidt et al., *Tokenization Is More Than Compression*, EMNLP, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.GreedyTokenization

variable {A : Type*} [DecidableEq A]

/-- **The length of the longest token that is a prefix of a string.** For a finite set $V$ of
strings and a string $s$, the largest length of a string of $V$ that is a prefix of $s$, and $0$ if
there is none.

Source: introduced here, as notation. -/
def prefixLength (V : Finset (List A)) (s : List A) : ℕ :=
  (V.filter (· <+: s)).sup List.length

/-- **The number of tokens of greedy tokenization.** For a finite set $V$ of strings, the empty
string takes $0$ tokens, and a nonempty string $s$ takes one token more than what is left after
removing its first $k$ symbols, where $k$ is the length of the longest token that is a prefix of
$s$. When $V$ contains no single symbol that is a prefix of $s$, $k$ is replaced by $1$ so that the
count is defined; with every single symbol in $V$ this never happens.

Source: introduced here, as notation, for the greedy longest-match rule of WordPiece, Y. Wu et al.,
*Google's Neural Machine Translation System: Bridging the Gap between Human and Machine
Translation*, 2016, in substance. -/
def greedyCount (V : Finset (List A)) : List A → ℕ
  | [] => 0
  | a :: s => 1 + greedyCount V ((a :: s).drop (max 1 (prefixLength V (a :: s))))
termination_by s => s.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- **A tokenization of a string.** For a finite set $V$ of strings and a string $s$, a sequence of
strings of $V$ whose concatenation is $s$.

Source: introduced here, as notation. -/
def IsTokenization (V : Finset (List A)) (s : List A) (ts : List (List A)) : Prop :=
  ts.flatten = s ∧ ∀ t ∈ ts, t ∈ V

/-- **The fewest tokens of a string.** For a finite set $V$ of strings and a string $s$, the least
length of a tokenization of $s$ by $V$; it is $0$ by Lean's convention when no tokenization exists,
and with every single symbol in $V$ some tokenization exists.

Source: introduced here, as notation. -/
noncomputable def minTokens (V : Finset (List A)) (s : List A) : ℕ :=
  sInf {n | ∃ ts, IsTokenization V s ts ∧ ts.length = n}


-- the first symbol of a nonempty string is a token prefix, so the longest one has length ≥ 1
private theorem one_le_prefixLength {V : Finset (List A)} (hV : ∀ a, [a] ∈ V) (a : A)
    (s : List A) : 1 ≤ prefixLength V (a :: s) :=
  Finset.le_sup (f := List.length) (Finset.mem_filter.2 ⟨hV a, by simp⟩)

-- a token prefix is at most as long as the longest one
private theorem length_le_prefixLength {V : Finset (List A)} {s t : List A} (ht : t ∈ V)
    (hts : t <+: s) : t.length ≤ prefixLength V s :=
  Finset.le_sup (f := List.length) (Finset.mem_filter.2 ⟨ht, hts⟩)

-- the longest token prefix of a nonempty string is a token
private theorem take_prefixLength_mem {V : Finset (List A)} (hV : ∀ a, [a] ∈ V) (a : A)
    (s : List A) : (a :: s).take (prefixLength V (a :: s)) ∈ V := by
  obtain ⟨t, ht, hlen⟩ := Finset.exists_mem_eq_sup (V.filter (· <+: (a :: s)))
    ⟨[a], Finset.mem_filter.2 ⟨hV a, by simp⟩⟩ List.length
  rw [Finset.mem_filter] at ht
  have : t = (a :: s).take t.length := List.prefix_iff_eq_take.1 ht.2
  rw [prefixLength, hlen, ← this]
  exact ht.1

-- the greedy step for a nonempty string
private theorem greedyCount_cons {V : Finset (List A)} (hV : ∀ a, [a] ∈ V) (a : A) (s : List A) :
    greedyCount V (a :: s) = 1 + greedyCount V ((a :: s).drop (prefixLength V (a :: s))) := by
  rw [greedyCount.eq_2, max_eq_right (one_le_prefixLength hV a s)]

/-- **For a vocabulary with every single symbol, greedy produces a tokenization.** For a finite set
$V$ of strings that contains every single symbol and a string $s$, some tokenization of $s$ by $V$
has exactly as many tokens as greedy tokenization counts.

Source: derived here. -/
theorem exists_greedy_tokenization {V : Finset (List A)} (hV : ∀ a, [a] ∈ V) (s : List A) :
    ∃ ts, IsTokenization V s ts ∧ ts.length = greedyCount V s := by
  induction h : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    match s with
    | [] => exact ⟨[], ⟨rfl, by simp⟩, by simp [greedyCount]⟩
    | a :: s' =>
      have hk := one_le_prefixLength hV a s'
      obtain ⟨ts, hts, hlen⟩ := ih ((a :: s').drop (prefixLength V (a :: s')) |>.length)
        (by simp only [List.length_drop, List.length_cons] at h ⊢; omega) _ rfl
      refine ⟨(a :: s').take (prefixLength V (a :: s')) :: ts,
        ⟨by rw [List.flatten_cons, hts.1, List.take_append_drop], fun t ht => ?_⟩, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact take_prefixLength_mem hV a s'
        · exact hts.2 t ht
      · rw [List.length_cons, hlen, greedyCount_cons hV]; omega

omit [DecidableEq A] in
-- a sum over the tokens of values at most `L`
private theorem sum_map_le_mul {L : ℕ} (f : List A → ℕ) :
    ∀ ts : List (List A), (∀ t ∈ ts, f t ≤ L) → (ts.map f).sum ≤ L * ts.length
  | [], _ => by simp
  | t :: ts, h => by
    have h1 := sum_map_le_mul f ts fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h2 := h t List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- **For a vocabulary with every single symbol and tokens of length at most $L$, the fewest tokens
are at most the greedy count, which is at most the length of the string, which is at most $L$ times
the fewest tokens.** For a finite set $V$ of strings that contains every single symbol and whose
strings have length at most $L$, and a string $s$: the fewest tokens of $s$ are at most the greedy
count, the greedy count is at most the length of $s$, and the length of $s$ is at most $L$ times the
fewest tokens.

Source: derived here. -/
theorem minTokens_le_greedyCount {V : Finset (List A)} (hV : ∀ a, [a] ∈ V) {L : ℕ}
    (hL : ∀ t ∈ V, t.length ≤ L) (s : List A) :
    minTokens V s ≤ greedyCount V s ∧ greedyCount V s ≤ s.length ∧
      s.length ≤ L * minTokens V s := by
  obtain ⟨ts, hts, hlen⟩ := exists_greedy_tokenization hV s
  have hne : {n | ∃ ts, IsTokenization V s ts ∧ ts.length = n}.Nonempty := ⟨_, ts, hts, rfl⟩
  refine ⟨Nat.sInf_le ⟨ts, hts, hlen⟩, ?_, ?_⟩
  · -- every greedy step takes at least one symbol
    clear hts hlen ts hne
    induction h : s.length using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      match s with
      | [] => simp [greedyCount]
      | a :: s' =>
        rw [greedyCount.eq_2]
        have h1 := le_max_left 1 (prefixLength V (a :: s'))
        have := ih ((a :: s').drop (max 1 (prefixLength V (a :: s')))).length
          (by simp only [List.length_drop, List.length_cons] at h ⊢; omega) _ rfl
        simp only [List.length_drop, List.length_cons] at this h ⊢
        omega
  · obtain ⟨ts', hts', hlen'⟩ := Nat.sInf_mem hne
    unfold minTokens
    rw [← hlen', ← hts'.1, List.length_flatten]
    exact sum_map_le_mul List.length ts' fun t ht => hL t (hts'.2 t ht)

omit [DecidableEq A] in
-- cutting a tokenization at any position, with suffix-closed tokens, needs no more tokens
private theorem drop_tokenization {V : Finset (List A)}
    (hsuf : ∀ t ∈ V, ∀ u, u ≠ [] → u <:+ t → u ∈ V) :
    ∀ (ts : List (List A)) (m : ℕ), (∀ t ∈ ts, t ∈ V) →
      ∃ ts', IsTokenization V (ts.flatten.drop m) ts' ∧ ts'.length ≤ ts.length
  | [], m, _ => ⟨[], ⟨by simp, by simp⟩, le_rfl⟩
  | t :: rest, m, hV => by
    have hrest : ∀ u ∈ rest, u ∈ V := fun u hu => hV u (List.mem_cons_of_mem _ hu)
    rcases lt_trichotomy m t.length with hm | hm | hm
    · refine ⟨t.drop m :: rest, ⟨?_, fun u hu => ?_⟩, by simp⟩
      · rw [List.flatten_cons, List.flatten_cons, List.drop_append_of_le_length hm.le]
      · rcases List.mem_cons.1 hu with rfl | hu
        · refine hsuf t (hV t List.mem_cons_self) _ ?_ (List.drop_suffix m t)
          intro h
          have := congrArg List.length h
          simp at this; omega
        · exact hrest u hu
    · refine ⟨rest, ⟨?_, hrest⟩, by simp⟩
      rw [List.flatten_cons, hm, List.drop_left]
    · obtain ⟨ts', hts', hlen⟩ := drop_tokenization hsuf rest (m - t.length) hrest
      refine ⟨ts', ⟨?_, hts'.2⟩, by simp; omega⟩
      rw [hts'.1, List.flatten_cons, List.drop_append,
        List.drop_eq_nil_of_le (show t.length ≤ m by omega), List.nil_append]

-- with suffix-closed tokens, greedy uses at most as many tokens as any tokenization
private theorem greedyCount_le {V : Finset (List A)} (hV : ∀ a, [a] ∈ V)
    (hsuf : ∀ t ∈ V, ∀ u, u ≠ [] → u <:+ t → u ∈ V) (s : List A) (ts : List (List A))
    (hts : IsTokenization V s ts) : greedyCount V s ≤ ts.length := by
  induction h : s.length using Nat.strong_induction_on generalizing s ts with
  | _ n ih =>
    match s, ts with
    | [], _ => simp [greedyCount]
    | a :: s', [] => simp [IsTokenization] at hts
    | a :: s', t :: rest =>
      have hk := one_le_prefixLength hV a s'
      have htV : t ∈ V := hts.2 t List.mem_cons_self
      have htp : t <+: a :: s' := by
        rw [← hts.1, List.flatten_cons]; exact List.prefix_append _ _
      have htk := length_le_prefixLength htV htp
      have hrest : ∀ u ∈ rest, u ∈ V := fun u hu => hts.2 u (List.mem_cons_of_mem _ hu)
      obtain ⟨ts', hts', hlen'⟩ := drop_tokenization hsuf rest
        (prefixLength V (a :: s') - t.length) hrest
      set k := prefixLength V (a :: s') with hkdef
      have hdrop : (a :: s').drop k = rest.flatten.drop (k - t.length) := by
        rw [← hts.1, List.flatten_cons, List.drop_append, List.drop_eq_nil_of_le htk,
          List.nil_append]
      have hle := ih ((a :: s').drop k).length
        (by simp only [List.length_drop, List.length_cons] at h ⊢; omega) _ ts'
        (by rw [hdrop]; exact hts') rfl
      rw [greedyCount_cons hV, ← hkdef, List.length_cons]
      omega

/-- **For a vocabulary with every single symbol in which every nonempty suffix of a token is a
token, greedy uses the fewest tokens on every string.** For a finite set $V$ of strings that
contains every single symbol and every nonempty suffix of each of its strings, the greedy count of
every string is its fewest number of tokens. Nothing is assumed about the prefixes of the tokens.

Source: derived here. -/
theorem greedyCount_eq_minTokens {V : Finset (List A)} (hV : ∀ a, [a] ∈ V)
    (hsuf : ∀ t ∈ V, ∀ u, u ≠ [] → u <:+ t → u ∈ V) (s : List A) :
    greedyCount V s = minTokens V s := by
  obtain ⟨ts, hts, hlen⟩ := exists_greedy_tokenization hV s
  have hne : {n | ∃ ts, IsTokenization V s ts ∧ ts.length = n}.Nonempty := ⟨_, ts, hts, rfl⟩
  obtain ⟨ts', hts', hlen'⟩ := Nat.sInf_mem hne
  refine le_antisymm ?_ (Nat.sInf_le ⟨ts, hts, hlen⟩)
  rw [minTokens, ← hlen']
  exact greedyCount_le hV hsuf s ts' hts'

/-- **The vocabulary of the example.** For $L \ge 2$ and the symbols $a = 0$, $b = 1$ and
$c_1, \dots, c_{L-1} = 2, \dots, L$, the single symbols, the token $ab$ and the token
$b c_1 \dots c_{L-1}$.

Source: introduced here, as notation. -/
def exampleVocab (L : ℕ) : Finset (List (Fin (L + 1))) :=
  (Finset.univ.image fun a => [a]) ∪ {[0, 1], (List.finRange (L + 1)).tail}


-- the tokens of the example
private theorem mem_exampleVocab {L : ℕ} (t : List (Fin (L + 1))) :
    t ∈ exampleVocab L ↔ (∃ a, t = [a]) ∨ t = [0, 1] ∨ t = (List.finRange (L + 1)).tail := by
  simp only [exampleVocab, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨a, rfl⟩ | h | h)
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨a, rfl⟩ | h | h)
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

-- the block of the example as `a b c₁ … c_{L−1}`
private theorem finRange_eq (m : ℕ) :
    List.finRange (m + 3) = 0 :: 1 :: (List.finRange (m + 1)).map (fun i => i.succ.succ) := by
  rw [List.finRange_succ, List.finRange_succ, List.map_cons, List.map_map]
  rfl

-- the symbols `c₁, …, c_{L−1}` are neither `a` nor `b`
private theorem succ_succ_ne {m : ℕ} (i : Fin (m + 1)) :
    (i.succ.succ : Fin (m + 3)) ≠ 0 ∧ (i.succ.succ : Fin (m + 3)) ≠ 1 := by
  refine ⟨Fin.succ_ne_zero _, fun h => ?_⟩
  have : (i.succ : Fin (m + 2)) = 0 := Fin.succ_injective _ (by simpa using h)
  exact Fin.succ_ne_zero _ this

-- the longest token prefix at the start of a block has length 2
private theorem prefixLength_block {m : ℕ} (r : List (Fin (m + 3))) :
    prefixLength (exampleVocab (m + 2)) (0 :: 1 :: r) = 2 := by
  refine le_antisymm (Finset.sup_le fun t ht => ?_) ?_
  · rw [Finset.mem_filter, mem_exampleVocab] at ht
    obtain ⟨hmem, hpre⟩ := ht
    rcases hmem with ⟨a, rfl⟩ | rfl | rfl
    · simp
    · simp
    · rw [finRange_eq] at hpre
      simp at hpre
  · exact length_le_prefixLength ((mem_exampleVocab _).2 (Or.inr (Or.inl rfl))) (by simp)

-- the longest token prefix starting with another symbol is that symbol
private theorem prefixLength_other {m : ℕ} {c : Fin (m + 3)} (h0 : c ≠ 0) (h1 : c ≠ 1)
    (r : List (Fin (m + 3))) : prefixLength (exampleVocab (m + 2)) (c :: r) = 1 := by
  refine le_antisymm (Finset.sup_le fun t ht => ?_)
    (one_le_prefixLength (fun a => (mem_exampleVocab _).2 (Or.inl ⟨a, rfl⟩)) c r)
  rw [Finset.mem_filter, mem_exampleVocab] at ht
  obtain ⟨hmem, hpre⟩ := ht
  rcases hmem with ⟨a, rfl⟩ | rfl | rfl
  · simp
  · simp only [List.cons_prefix_cons] at hpre; exact absurd hpre.1.symm h0
  · rw [finRange_eq] at hpre
    simp only [List.tail_cons, List.cons_prefix_cons] at hpre; exact absurd hpre.1.symm h1

-- greedy writes the symbols `c₁, …, c_{L−1}` one by one
private theorem greedyCount_mids {m : ℕ} (rest : List (Fin (m + 3))) :
    ∀ l : List (Fin (m + 3)), (∀ c ∈ l, c ≠ 0 ∧ c ≠ 1) →
      greedyCount (exampleVocab (m + 2)) (l ++ rest) =
        l.length + greedyCount (exampleVocab (m + 2)) rest
  | [], _ => by simp
  | c :: l, h => by
    have hc := h c List.mem_cons_self
    rw [List.cons_append, greedyCount_cons (fun a => (mem_exampleVocab _).2 (Or.inl ⟨a, rfl⟩)),
      prefixLength_other hc.1 hc.2, List.drop_one, List.tail_cons,
      greedyCount_mids rest l fun d hd => h d (List.mem_cons_of_mem _ hd), List.length_cons]
    omega

-- greedy writes `ab` and then `L − 1` single symbols in every block
private theorem greedyCount_block {m : ℕ} (rest : List (Fin (m + 3))) :
    greedyCount (exampleVocab (m + 2)) (List.finRange (m + 3) ++ rest) =
      (m + 2) + greedyCount (exampleVocab (m + 2)) rest := by
  rw [finRange_eq, List.cons_append, List.cons_append,
    greedyCount_cons (fun a => (mem_exampleVocab _).2 (Or.inl ⟨a, rfl⟩)), prefixLength_block,
    show List.drop 2 (0 :: 1 :: (((List.finRange (m + 1)).map fun i => i.succ.succ) ++ rest)) =
      ((List.finRange (m + 1)).map fun i => i.succ.succ) ++ rest from rfl,
    greedyCount_mids rest _ (fun c hc => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc; exact succ_succ_ne i),
    List.length_map, List.length_finRange]
  omega

-- every token of the example holds at most one `a` or `c_{L−1}`
private theorem count_le_one {m : ℕ} (t : List (Fin (m + 3))) (ht : t ∈ exampleVocab (m + 2)) :
    t.count 0 + t.count (Fin.last (m + 2)) ≤ 1 := by
  have hl0 : (Fin.last (m + 2) : Fin (m + 3)) ≠ 0 := Fin.last_pos.ne'
  have hl1 : (Fin.last (m + 2) : Fin (m + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [mem_exampleVocab] at ht
  rcases ht with ⟨a, rfl⟩ | rfl | rfl
  · by_cases h1 : a = 0
    · subst h1; simp [hl0.symm]
    · by_cases h2 : a = Fin.last (m + 2)
      · subst h2; simp [hl0]
      · simp [h1, h2]
  · simp [hl0.symm, hl1.symm]
  · have hnd := (List.nodup_finRange (m + 3)).sublist (List.tail_sublist _)
    have h0 : (0 : Fin (m + 3)) ∉ (List.finRange (m + 3)).tail := by
      have := List.nodup_finRange (m + 3)
      rw [finRange_eq] at this ⊢
      exact (List.nodup_cons.1 this).1
    rw [List.count_eq_zero_of_not_mem h0, zero_add]
    exact List.nodup_iff_count_le_one.1 hnd _

/-- **For $L \ge 2$, with the single symbols, the token $ab$ and the token $b c_1 \dots c_{L-1}$,
greedy uses $nL$ tokens on the string of $n$ blocks $a b c_1 \dots c_{L-1}$, which takes $2n$ tokens
at the fewest.** For $L \ge 2$ and $n \in \mathbb{N}$, the vocabulary of the example contains every
single symbol and has tokens of length at most $L$; on the string made of $n$ blocks
$a b c_1 \dots c_{L-1}$, greedy tokenization uses $nL$ tokens, writing $ab$ and then $L - 1$ single
symbols in every block, while the fewest tokens are $2n$, those of $a$ and $b c_1 \dots c_{L-1}$ in
every block.

Source: derived here. -/
theorem example_ratio {L : ℕ} (hL : 2 ≤ L) (n : ℕ) :
    (∀ a, [a] ∈ exampleVocab L) ∧ (∀ t ∈ exampleVocab L, t.length ≤ L) ∧
    greedyCount (exampleVocab L) (List.flatten (List.replicate n (List.finRange (L + 1)))) =
      n * L ∧
    minTokens (exampleVocab L) (List.flatten (List.replicate n (List.finRange (L + 1)))) =
      2 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  have hV : ∀ a, [a] ∈ exampleVocab (m + 2) := fun a => (mem_exampleVocab _).2 (Or.inl ⟨a, rfl⟩)
  -- the strings of `n` blocks
  have hsucc : ∀ n, (List.replicate (n + 1) (List.finRange (m + 3))).flatten =
      List.finRange (m + 3) ++ (List.replicate n (List.finRange (m + 3))).flatten := fun n => by
    rw [List.replicate_succ, List.flatten_cons]
  refine ⟨hV, fun t ht => ?_, ?_, ?_⟩
  · rw [mem_exampleVocab] at ht
    rcases ht with ⟨a, rfl⟩ | rfl | rfl <;> simp
  · induction n with
    | zero => simp [greedyCount]
    | succ n ih => rw [hsucc, greedyCount_block, ih, Nat.succ_mul]; omega
  · -- the tokenization by `a` and the long token in every block
    set tok : ℕ → List (List (Fin (m + 3))) :=
      fun n => (List.replicate n [[0], (List.finRange (m + 3)).tail]).flatten with htok
    have htok_tok : ∀ n, IsTokenization (exampleVocab (m + 2))
        (List.replicate n (List.finRange (m + 3))).flatten (tok n) ∧ (tok n).length = 2 * n := by
      intro n
      induction n with
      | zero => exact ⟨⟨by simp [htok], by simp [htok]⟩, by simp [htok]⟩
      | succ n ih =>
        obtain ⟨⟨h1, h2⟩, h3⟩ := ih
        have e : tok (n + 1) = [0] :: (List.finRange (m + 3)).tail :: tok n := by
          simp only [htok, List.replicate_succ, List.flatten_cons, List.cons_append,
            List.nil_append]
        refine ⟨⟨?_, fun t ht => ?_⟩, ?_⟩
        · rw [e, List.flatten_cons, List.flatten_cons, h1, hsucc, ← List.append_assoc]
          congr 1
          rw [finRange_eq]; rfl
        · rw [e] at ht
          rcases List.mem_cons.1 ht with rfl | ht
          · exact hV 0
          rcases List.mem_cons.1 ht with rfl | ht
          · exact (mem_exampleVocab _).2 (Or.inr (Or.inr rfl))
          · exact h2 t ht
        · rw [e, List.length_cons, List.length_cons, h3]; omega
    obtain ⟨htk, htkl⟩ := htok_tok n
    have hne : {k | ∃ ts, IsTokenization (exampleVocab (m + 2))
        (List.replicate n (List.finRange (m + 3))).flatten ts ∧ ts.length = k}.Nonempty :=
      ⟨_, _, htk, rfl⟩
    refine le_antisymm (htkl ▸ Nat.sInf_le ⟨_, htk, rfl⟩) ?_
    obtain ⟨ts, hts, hlen⟩ := Nat.sInf_mem hne
    unfold minTokens
    rw [← hlen]
    -- every block holds one `a` and one `c_{L−1}`, and no token holds both
    have hcount : ∀ x : Fin (m + 3),
        ((List.replicate n (List.finRange (m + 3))).flatten).count x = n := fun x => by
      rw [List.count_flatten, List.map_replicate, List.sum_replicate,
        List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange x)]
      simp
    have hsum := sum_map_le_mul (L := 1) (fun t => t.count 0 + t.count (Fin.last (m + 2))) ts
      fun t ht => count_le_one t (hts.2 t ht)
    rw [List.sum_map_add, ← List.count_flatten, ← List.count_flatten, hts.1, hcount, hcount]
      at hsum
    omega

end Cslib.MachineLearning.LanguageModels.GreedyTokenization
