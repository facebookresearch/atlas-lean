/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.ChomskyNormalForm
public import Mathlib.Data.Fintype.Card

/-! # Short word certificates for grammars in Chomsky normal form -/

@[expose] public section

namespace Cslib.Language

variable {T N : Type*}

/-- **Word certificates after a bounded number of rounds.** Given a production list over
terminals $T$ and nonterminals $N$ with decidable equality on $N$, round zero assigns no word.
Each later round keeps old words and tries the productions in list order for every remaining
left-hand side. An empty output supplies the empty word; a terminal supplies its singleton;
two nonterminals supply the concatenation of their previous words if both exist. Other
right-hand sides supply nothing. Neither alphabet needs an enumeration for this computation.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The iteration producing a candidate word for
each nonterminal is defined here. -/
def cnfWitness? [DecidableEq N] (rules : List (ContextFreeRule T N)) : ℕ → N → Option (List T)
  | 0 => fun _ => none
  | k + 1 =>
    let prev := cnfWitness? rules k
    fun A => (prev A).or (rules.findSome? (proposal prev A))
where
  /-- **A word proposed by one production.** Over any terminal type $T$ and nonterminal type $N$
  with decidable equality, a table stores an optional terminal word for each nonterminal. For a
  requested left-hand side, a matching rule supplies the empty word, a one-letter word, or the
  concatenated entries of its two nonterminal children, according to its output. An absent child,
  a different left-hand side, or any other output gives no proposal. No finiteness is required.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The certificate proposed by one production
is defined here. -/
  proposal (prev : N → Option (List T)) (A : N) (r : ContextFreeRule T N) : Option (List T) :=
    if r.input = A then match r.output with
      | [] => some []
      | [.terminal a] => some [a]
      | [.nonterminal B, .nonterminal C] => return (← prev B) ++ (← prev C)
      | _ => none
    else none

open cnfWitness? (proposal)

private theorem next [DecidableEq N] (R : List (ContextFreeRule T N)) (k : ℕ) (A : N) :
    cnfWitness? R (k + 1) A = (cnfWitness? R k A).or
      (R.findSome? (proposal (cnfWitness? R k) A)) := rfl

variable {g : ContextFreeGrammar T} [DecidableEq g.NT] {R : List (ContextFreeRule T g.NT)}

/-- **Derivation and length of an intermediate certificate.** Let $g$ have arbitrary terminals
and nonterminals with decidable equality; neither type need be finite. Each rule has two
nonterminal children, one terminal, or empty output at the start only, and an empty rule
requires the start to be absent from all outputs. Use any list of rules drawn from $g$. If
round $k$ returns $w$ for nonterminal $A$, then $A$ yields the terminal word $w$ in $g$ and
$2|w|\le 2^k$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Derivability and the length bound at each
round of this particular algorithm are proved here. -/
theorem IsChomskyNormalForm.cnfWitness_yields (hg : IsChomskyNormalForm g)
    (hR : ∀ r ∈ R, r ∈ g.rules)
    {k : ℕ} {A w} (hw : cnfWitness? R k A = some w) :
    Yields g [.nonterminal A] w ∧ 2 * w.length ≤ 2 ^ k := by
  induction k generalizing A w with
  | zero => contradiction
  | succ k ih =>
    rw [next, Option.or_eq_some_iff] at hw
    rw [pow_succ]
    rcases hw with h | ⟨-, h⟩
    · obtain ⟨hy, hb⟩ := ih h
      exact ⟨hy, by omega⟩
    obtain ⟨l, r, s, he, hp, -⟩ := List.findSome?_eq_some_iff.mp h
    have hr := hR r (by simp [he])
    unfold proposal at hp
    split at hp <;> rename_i ha
    · subst A
      rcases hg.1 r hr with ⟨B, C, he⟩ | ⟨a, he⟩ | ⟨he, -⟩ <;> rw [he] at hp
      · obtain ⟨x, hx, y, hy, rfl⟩ : ∃ x, cnfWitness? R k B = some x ∧
            ∃ y, cnfWitness? R k C = some y ∧ x ++ y = w := by
          simpa [Option.bind_eq_some_iff] using hp
        obtain ⟨hY, hlen⟩ := ih hx
        obtain ⟨hZ, hlen'⟩ := ih hy
        exact ⟨yields_of_rule hr (he ▸ hY.append hZ), by rw [List.length_append]; omega⟩
      · obtain rfl : [a] = w := Option.some.inj hp
        exact ⟨yields_of_rule hr (he ▸ Yields.terminal a .nil), by
          have := Nat.two_pow_pos k; simp; omega⟩
      · obtain rfl : [] = w := Option.some.inj hp
        exact ⟨yields_of_rule hr (he ▸ Yields.nil), by simp⟩
    · contradiction

private abbrev Seen (R : List (ContextFreeRule T g.NT)) (k : ℕ) (A : g.NT) : Prop :=
  (cnfWitness? R k A).isSome = true

private theorem seen_next {k A} (h : Seen (g := g) R k A) : Seen (g := g) R (k + 1) A := by
  simp [Seen, next, Option.isSome_or, show (cnfWitness? R k A).isSome = true from h]

private theorem seen_rule (hg : IsChomskyNormalForm g) (hR : ∀ r ∈ g.rules, r ∈ R)
    {r} (hr : r ∈ g.rules) {k} (h : ∀ B, Symbol.nonterminal B ∈ r.output → Seen R k B) :
    Seen R (k + 1) r.input := by
  rw [Seen, next, Option.isSome_or, Bool.or_eq_true_iff]
  apply Or.inr
  rw [List.isSome_findSome?, List.any_eq_true]
  refine ⟨r, hR r hr, ?_⟩
  rcases hg.1 r hr with ⟨B, C, he⟩ | ⟨a, he⟩ | ⟨he, -⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h B (by simp [he]))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h C (by simp [he]))
    simp [proposal, he, hx, hy]
  · simp [proposal, he]
  · simp [proposal, he]

private theorem seen_of_closed (hg : IsChomskyNormalForm g) (hR : ∀ r ∈ g.rules, r ∈ R)
    {k} (hc : ∀ A, Seen R (k + 1) A → Seen R k A) {u w} (h : Yields g u w) :
    ∀ A, Symbol.nonterminal A ∈ u → Seen R k A := by
  induction h with
  | nil => simp
  | terminal a _ ih => simpa using ih
  | @nonterminal r hr _ _ _ _ _ ih₁ ih₂ =>
    intro A ha
    rcases List.mem_cons.mp ha with he | ht
    · obtain rfl := Symbol.nonterminal.inj he
      exact hc _ (seen_rule hg hR hr ih₁)
    · exact ih₂ A ht

private theorem start_seen [Fintype g.NT] (hg : IsChomskyNormalForm g)
    (hR : ∀ r ∈ g.rules, r ∈ R) {w} (hw : w ∈ g.language) :
    Seen R (Fintype.card g.NT) g.initial := by
  classical
  let M (n : ℕ) := Finset.univ.filter (fun A : g.NT => Seen R n A)
  have mem (n A) : A ∈ M n ↔ Seen R n A := by simp [M]
  have mono : Monotone M := monotone_nat_of_le_succ fun n A h =>
    (mem _ _).mpr (seen_next ((mem _ _).mp h))
  let N := Fintype.card g.NT
  by_contra hno
  have grow (k : ℕ) (hk : k ≤ N) : M k ⊂ M (k + 1) := by
    apply Finset.ssubset_iff_subset_ne.mpr ⟨mono (by omega), ?_⟩
    intro he
    have hc (A) (h : Seen R (k + 1) A) : Seen R k A := (mem k A).mp (he ▸ (mem _ _).mpr h)
    have hs := seen_of_closed hg hR hc (mem_language_iff_yields.mp hw) g.initial (by simp)
    exact hno ((mem _ _).mp (mono hk ((mem _ _).mpr hs)))
  have lower (k : ℕ) (hk : k ≤ N + 1) : k ≤ (M k).card := by
    induction k with
    | zero => omega
    | succ k ih =>
      have := Finset.card_lt_card (grow k (by omega))
      have := ih (by omega)
      omega
  have := lower (N + 1) le_rfl
  have := Finset.card_le_univ (M (N + 1))
  omega

/-- **Bounded certificate from productive marking.** Let $g$ be a context-free grammar over
any terminal alphabet, with an enumerated finite nonterminal type of size $N$ and decidable
nonterminal equality. Its rules have the forms $A\to BC$, $A\to a$, or $S\to\varepsilon$,
where $S$ is initial and $a$ is a terminal; if there is an empty production, $S$ occurs on
no right-hand side. Suppose the supplied list contains exactly the grammar's rules and at least
one terminal word is generated. At round $N$ the initial symbol has a word certificate in the
language of length at most $2^{\max\{N-1,0\}}$, with natural subtraction truncated at zero.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Correctness and the size bound for the
finite-round marking certificate are proved here. -/
theorem IsChomskyNormalForm.cnfWitness_spec [Fintype g.NT] (hg : IsChomskyNormalForm g)
    (hR : ∀ r, r ∈ R ↔ r ∈ g.rules) (hne : ∃ w, w ∈ g.language) :
    ∃ w, cnfWitness? R (Fintype.card g.NT) g.initial = some w ∧ w ∈ g.language ∧
      w.length ≤ 2 ^ (Fintype.card g.NT - 1) := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (start_seen hg (fun r => (hR r).mpr) hv)
  obtain ⟨hy, hb⟩ := hg.cnfWitness_yields (fun r => (hR r).mp) hw
  refine ⟨w, hw, mem_language_iff_yields.mpr hy, ?_⟩
  have hN := Fintype.card_pos_iff.mpr (show Nonempty g.NT from ⟨g.initial⟩)
  rw [← Nat.sub_add_cancel (show 1 ≤ Fintype.card g.NT by omega), pow_succ] at hb
  omega

omit [DecidableEq g.NT] in
/-- **A short word in every nonempty CNF language.** Suppose a grammar over any terminal
alphabet has a finite nonterminal type of cardinality $N$. Its productions are binary pairs of
nonterminals, single terminals, or an empty output from the start symbol only; when the empty
production
exists, the start symbol is absent from all outputs. If the language contains a word, it
contains one of length at most $2^{\max\{N-1,0\}}$ (subtraction on naturals stops at zero).

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
A. Maheshwari and M. Smid, *Introduction to
Theory of Computation*, 29 August 2024, Lemma 3.8.2, p. 125,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. For a nonempty word derived
in Chomsky normal form, the authors bound its length by $2^{h-1}$ for a parse tree of edge height
$h$. The bounded witness in terms of the number of nonterminals, including the empty-word case, is
proved here. -/
theorem IsChomskyNormalForm.exists_short_word [Fintype g.NT] (hg : IsChomskyNormalForm g)
    (hne : ∃ w, w ∈ g.language) : ∃ w ∈ g.language, w.length ≤ 2 ^ (Fintype.card g.NT - 1) := by
  classical
  obtain ⟨w, -, hw, hl⟩ := hg.cnfWitness_spec (R := g.rules.toList)
    (fun _ => Finset.mem_toList) hne
  exact ⟨w, hw, hl⟩

local notation "branch(" i ")" => ContextFreeRule.mk (Fin.succ i)
  [Symbol.nonterminal (T := Unit) (Fin.castSucc i), Symbol.nonterminal (Fin.castSucc i)]

/-- **Unary doubling grammars.** For $k\ge0$ use the one-letter terminal alphabet $\{a\}$
and $k+1$ nonterminals numbered from $0$ through $k$, starting at $k$. The productions
are $0\to a$ and $i+1\to i\,i$ for $0\le i<k$. There is no empty production.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The unary grammar that doubles at each
successive nonterminal is defined here. -/
abbrev doublingCNF (k : ℕ) : ContextFreeGrammar Unit where
  NT := Fin (k + 1)
  initial := Fin.last k
  rules := insert ⟨0, [.terminal ()]⟩ (Finset.univ.image fun i : Fin k => branch(i))

private theorem doubling_rules {k : ℕ} {r : ContextFreeRule Unit (Fin (k + 1))} :
    r ∈ (doublingCNF k).rules ↔ r = ⟨0, [.terminal ()]⟩ ∨ ∃ i : Fin k, branch(i) = r := by
  simp [doublingCNF]

private theorem doubling_shape (k : ℕ) : IsChomskyNormalForm (doublingCNF k) := by
  constructor
  · intro r hr
    rcases doubling_rules.mp hr with rfl | ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨(), rfl⟩)
    · exact Or.inl ⟨i.castSucc, i.castSucc, rfl⟩
  · right
    intro r hr
    rcases doubling_rules.mp hr with rfl | ⟨i, rfl⟩ <;> simp

private abbrev unary (i : ℕ) := List.replicate (2 ^ i) ()

private theorem unary_double (i : ℕ) : unary i ++ unary i = unary (i + 1) := by
  rw [unary, ← List.replicate_add, unary, pow_succ, Nat.mul_two]

private theorem doubling_yield {k : ℕ} (i : Fin (k + 1)) :
    Yields (doublingCNF k) [.nonterminal i] (unary i.val) := by
  induction i using Fin.induction with
  | zero =>
    exact yields_of_rule (g := doublingCNF k) (r := ⟨0, [.terminal ()]⟩)
      (doubling_rules.mpr (Or.inl rfl)) (.terminal () .nil)
  | succ i ih =>
    have hr : branch(i) ∈ (doublingCNF k).rules := doubling_rules.mpr (Or.inr ⟨i, rfl⟩)
    exact unary_double i.val ▸ yields_of_rule hr (ih.append ih)

private theorem doubling_sound (k : ℕ) :
    IsValuation (doublingCNF k) (fun i => {unary i.val}) := by
  intro r hr
  rcases doubling_rules.mp hr with rfl | ⟨i, rfl⟩
  · change ({[()]} : Language Unit) * 1 ≤ {unary 0}
    rw [mul_one]; exact le_rfl
  · intro w hw
    change w ∈ ({unary i.val} : Language Unit) * ({unary i.val} * 1) at hw
    rw [mul_one] at hw
    obtain ⟨_, rfl, _, rfl, rfl⟩ := Language.mem_mul.mp hw
    exact unary_double i.val

/-- **Sharpness of the CNF witness length.** For each natural $k$, the unary doubling grammar
has $k+1$ nonterminals. It is in Chomsky normal form: each rule emits a single terminal or
expands into two nonterminals, with no empty rule. Its entire language is the singleton
containing $2^k$ copies of the sole terminal.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The exact singleton language of the doubling
grammar and sharpness of the witness bound are proved here. -/
theorem doublingCNF_exact (k : ℕ) : Fintype.card (doublingCNF k).NT = k + 1 ∧
    IsChomskyNormalForm (doublingCNF k) ∧
      (doublingCNF k).language = {List.replicate (2 ^ k) ()} := by
  refine ⟨Fintype.card_fin _, doubling_shape k, le_antisymm (language_le_of_valuation
    (doubling_sound k)) ?_⟩
  rintro w (rfl : w = _)
  exact mem_language_iff_yields.mpr (doubling_yield (Fin.last k))

end Cslib.Language
