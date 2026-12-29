/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.HuffmanPrefixFree
public import MathlibExt.InformationTheory.ShannonSourceCoding
import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Kraft equality and the entropy bounds for Huffman codes

A Huffman tree is full, and fullness shows up numerically as an equality where Kraft's
inequality only gives a bound: the numbers $2^{-\ell}$ over the codeword lengths sum to
exactly one. This file proves that for the root-to-leaf path lengths of every Huffman tree
with distinct leaf symbols, and then for the codeword lengths of the tree returned by
`huffman` when there are at least two symbols.

For positive weights, the same file places the expected Huffman length between the entropy
of the normalized weights, measured in bits, and that entropy plus one. The lower bound is
Shannon's, applied to the Huffman code itself, and the upper bound comes from Huffman
optimality against Shannon's prefix-free code. Neither bound needs a new coding argument.

The one-symbol input is where the conventions have to be kept apart. Its path has length
zero, so its path Kraft sum is one and its weighted path length per unit weight is the
entropy, zero. The encoder instead spends one bit on a lone symbol, which `encodedLength`
charges for: the emitted code's Kraft sum is then $1/2$, and the strict upper bound on the
expected length becomes an equality at entropy plus one. The statements below therefore
keep the two quantities separate rather than hiding that case in a hypothesis.

## Main results

* `HuffmanTree.kraft_sum_pathLengths_eq_one` and `huffman_kraft_sum_pathLengths_eq_one`:
  Kraft's equality for path lengths.
* `huffman_kraft_sum_codeLengths_eq_one`: Kraft's equality for emitted codeword lengths,
  for inputs with at least two symbols.
* `huffman_weightedPathLength_entropy_sandwich`: for positive weights, the weighted path
  length per unit weight is at least the entropy in bits and strictly less than the entropy
  plus one.
* `huffman_encodedLength_entropy_sandwich`: the corresponding bound for `encodedLength`,
  where the upper bound is not strict because of the one-symbol input.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

set_option autoImplicit false

universe u

open scoped BigOperators
open MathlibExt.InformationTheory.ShannonSourceCodingWanted
  (shannon_source_coding_lower_bound shannon_source_coding_upper_bound)

/-- A leaf symbol really does have a path code, written in the form the induction below
uses. -/
private theorem exists_pathCode_of_mem_symbols {α : Type u} [DecidableEq α]
    {tree : HuffmanTree α} {symbol : α} (h : symbol ∈ tree.symbols) :
    ∃ bits, tree.pathCode? symbol = some bits := by
  have hne : tree.pathCode? symbol ≠ none :=
    fun hnone => HuffmanTree.pathCode?_eq_none_iff.mp hnone h
  obtain ⟨bits, hbits⟩ := Option.ne_none_iff_exists.mp hne
  exact ⟨bits, hbits.symm⟩

/-- **Kraft's equality for Huffman trees.** Let $T$ be a Huffman tree whose leaf symbols are
pairwise distinct. For a leaf symbol $s$, let $\ell(s)$ be the length of the root-to-leaf
path of $s$ in $T$, that is, the depth of that leaf with the root at depth zero. Then
$\sum 2^{-\ell(s)} = 1$, where the sum runs over the weighted leaves of $T$.

Every Huffman tree is full, and fullness is the whole content here: the two subtrees of a
fork each contribute half of one, and a lone leaf contributes $2^0$. -/
theorem HuffmanTree.kraft_sum_pathLengths_eq_one {α : Type u} [DecidableEq α]
    {tree : HuffmanTree α} (hnd : tree.symbols.Nodup) :
    (tree.weightedLeaves.map
        fun pair => (1 : ℝ) / (2 : ℝ) ^
          ((tree.pathCode? pair.1).map List.length).getD 0).sum = 1 := by
  induction tree with
  | leaf symbol weight =>
      simp [HuffmanTree.weightedLeaves, HuffmanTree.pathCode?]
  | fork left right ihl ihr =>
      have hsym : (HuffmanTree.fork left right).symbols =
          left.symbols ++ right.symbols := by
        simp [HuffmanTree.symbols, HuffmanTree.weightedLeaves]
      rw [hsym] at hnd
      obtain ⟨hleft, hright, hdisj⟩ := List.nodup_append.mp hnd
      have hfork_left : ∀ pair ∈ left.weightedLeaves,
          (1 : ℝ) / (2 : ℝ) ^
              (((HuffmanTree.fork left right).pathCode? pair.1).map List.length).getD 0 =
            1 / 2 * ((1 : ℝ) / (2 : ℝ) ^
              ((left.pathCode? pair.1).map List.length).getD 0) := by
        intro pair hpair
        have hmem : pair.1 ∈ left.symbols := List.mem_map.mpr ⟨pair, hpair, rfl⟩
        obtain ⟨bits, hbits⟩ := exists_pathCode_of_mem_symbols hmem
        simp only [HuffmanTree.pathCode?, hbits, Option.map_some, Option.getD_some,
          List.length_cons]
        rw [pow_succ]
        ring
      have hfork_right : ∀ pair ∈ right.weightedLeaves,
          (1 : ℝ) / (2 : ℝ) ^
              (((HuffmanTree.fork left right).pathCode? pair.1).map List.length).getD 0 =
            1 / 2 * ((1 : ℝ) / (2 : ℝ) ^
              ((right.pathCode? pair.1).map List.length).getD 0) := by
        intro pair hpair
        have hmem : pair.1 ∈ right.symbols := List.mem_map.mpr ⟨pair, hpair, rfl⟩
        have hnotmem : pair.1 ∉ left.symbols :=
          fun hleft' => hdisj pair.1 hleft' pair.1 hmem rfl
        have hnone : left.pathCode? pair.1 = none :=
          HuffmanTree.pathCode?_eq_none_iff.mpr hnotmem
        obtain ⟨bits, hbits⟩ := exists_pathCode_of_mem_symbols hmem
        simp only [HuffmanTree.pathCode?, hnone, hbits, Option.map_some, Option.getD_some,
          List.length_cons]
        rw [pow_succ]
        ring
      simp only [HuffmanTree.weightedLeaves, List.map_append, List.sum_append,
        List.map_congr_left hfork_left, List.map_congr_left hfork_right,
        List.sum_map_mul_left, ihl hleft, ihr hright]
      norm_num

/-- The input of a successful Huffman construction lists each symbol once. -/
private theorem input_symbols_nodup_of_huffman {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α}
    (hresult : huffman input = some tree) : (input.map Prod.fst).Nodup := by
  by_contra hdup
  have hnone := huffman_eq_none_iff.mpr (Or.inr hdup)
  rw [hresult] at hnone
  cases hnone

/-- The tree returned by `huffman` has distinct leaf symbols. -/
private theorem tree_symbols_nodup_of_huffman {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α}
    (hresult : huffman input = some tree) : tree.symbols.Nodup := by
  have hperm := (huffman_weightedLeaves_perm hresult).map Prod.fst
  exact hperm.nodup_iff.mpr (input_symbols_nodup_of_huffman hresult)

/-- A sum over the weighted leaves of the returned tree is a sum over the input, since the
leaves are a permutation of the input. -/
private theorem sum_weightedLeaves_eq_sum_input {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α}
    (hresult : huffman input = some tree) {M : Type*} [AddCommMonoid M] (f : α × Nat → M) :
    (tree.weightedLeaves.map f).sum = (input.map f).sum :=
  ((huffman_weightedLeaves_perm hresult).map f).sum_eq

/-- **Kraft's equality for the Huffman construction.** Suppose the Huffman construction
returns the tree `tree` for a list `input` of symbol–weight pairs. For an input symbol $s$,
let $\ell(s)$ be the length of the root-to-leaf path of $s$ in `tree`. Then
$\sum 2^{-\ell(s)} = 1$, where the sum runs over the pairs in `input`.

No weight need be positive. For a one-symbol input the single path is empty, so the sum is
$2^0$; the emitted codeword there is `[false]`, which is why
`huffman_kraft_sum_codeLengths_eq_one` asks for two symbols. -/
theorem huffman_kraft_sum_pathLengths_eq_one {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α}
    (hresult : huffman input = some tree) :
    (input.map
        fun pair => (1 : ℝ) / (2 : ℝ) ^
          ((tree.pathCode? pair.1).map List.length).getD 0).sum = 1 := by
  rw [← sum_weightedLeaves_eq_sum_input hresult]
  exact tree.kraft_sum_pathLengths_eq_one (tree_symbols_nodup_of_huffman hresult)

/-- An input with at least two symbols returns a fork, since a leaf has one weighted
leaf and the weighted leaves are a permutation of the input. -/
private theorem exists_fork_of_two_le_input_length {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α}
    (hresult : huffman input = some tree) (hlen : 2 ≤ input.length) :
    ∃ left right, tree = HuffmanTree.fork left right := by
  cases tree with
  | leaf symbol weight =>
      have hlength := (huffman_weightedLeaves_perm hresult).length_eq
      simp [HuffmanTree.weightedLeaves] at hlength
      omega
  | fork left right => exact ⟨left, right, rfl⟩

/-- **Kraft's equality for emitted Huffman codewords.** Suppose the Huffman construction
returns the tree `tree` for a list `input` of at least two symbol–weight pairs. For an input
symbol $s$, let $\ell(s)$ be the length of the codeword that the encoder of `tree` assigns
to $s$. Then $\sum 2^{-\ell(s)} = 1$, where the sum runs over the pairs in `input`.

The two-symbol hypothesis cannot be dropped. On a one-symbol input the encoder emits the
one-bit codeword `[false]`, so the sum is $1/2$ there, while the root-to-leaf path is empty
and `huffman_kraft_sum_pathLengths_eq_one` still gives one. No weight need be positive. -/
theorem huffman_kraft_sum_codeLengths_eq_one {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α}
    (hresult : huffman input = some tree) (hlen : 2 ≤ input.length) :
    (input.map
        fun pair => (1 : ℝ) / (2 : ℝ) ^
          ((tree.code? pair.1).map List.length).getD 0).sum = 1 := by
  obtain ⟨left, right, rfl⟩ := exists_fork_of_two_le_input_length hresult hlen
  exact huffman_kraft_sum_pathLengths_eq_one hresult

/-- The entropy in bits of the normalized weights of an input, written out in full in the
public statements below. It is only used with positive weights, where the total weight in the
denominator is nonzero. -/
private noncomputable def entropyBits {α : Type u} (input : List (α × Nat)) : ℝ :=
  -(input.map fun pair =>
      (pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ) *
        Real.log ((pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ))).sum /
    Real.log 2

/-- Dividing every term of a list sum divides the sum. -/
private theorem sum_map_div {β : Type*} (l : List β) (f : β → ℝ) (c : ℝ) :
    (l.map fun x => f x / c).sum = (l.map f).sum / c := by
  simp only [div_eq_mul_inv]
  exact List.sum_map_mul_right l f c⁻¹

/-- Distinct input symbols carry a well-defined weight function. Shannon's theorems are
stated over a type of symbols, so the proof below needs the weight of a symbol rather than
the second component of a pair that has to be found first. -/
private theorem exists_weight_of_nodup {α : Type u} {input : List (α × Nat)}
    (hnd : (input.map Prod.fst).Nodup) :
    ∃ weight : α → Nat, ∀ pair ∈ input, weight pair.1 = pair.2 := by
  have key : ∀ symbol, ∃ n, ∀ pair ∈ input, pair.1 = symbol → n = pair.2 := by
    intro symbol
    by_cases h : ∃ pair ∈ input, pair.1 = symbol
    · obtain ⟨pair, hpair, rfl⟩ := h
      refine ⟨pair.2, fun other hother hfirst => ?_⟩
      have hEq : other = pair := List.inj_on_of_nodup_map hnd hother hpair hfirst
      rw [hEq]
    · exact ⟨0, fun pair hpair hfirst => absurd ⟨pair, hpair, hfirst⟩ h⟩
  choose weight hweight using key
  exact ⟨weight, fun pair hpair => hweight pair.1 pair hpair rfl⟩

/-- A sum over the subtype of input symbols is a sum over the input. -/
private theorem sum_input_symbols {α : Type u} [DecidableEq α] {input : List (α × Nat)}
    (hnd : (input.map Prod.fst).Nodup) (f : α → ℝ) :
    ∑ symbol : {a // a ∈ input.map Prod.fst}, f symbol.1 =
      (input.map fun pair => f pair.1).sum := by
  rw [← Finset.sum_subtype (input.map Prod.fst).toFinset (fun x => List.mem_toFinset) f,
    List.sum_toFinset f hnd, List.map_map]
  rfl

/-- The expected length of a code, as a sum over the input with normalized weights, is the
natural-number cost of the code divided by the total weight. -/
private theorem sum_normalized_mul_length {α : Type u} (input : List (α × Nat))
    (length : α → Nat) (c : ℝ) :
    (input.map fun pair => (pair.2 : ℝ) / c * (length pair.1 : ℝ)).sum =
      ((input.map fun pair => pair.2 * length pair.1).sum : ℝ) / c := by
  have hterm : ∀ pair ∈ input,
      (pair.2 : ℝ) / c * (length pair.1 : ℝ) = ((pair.2 * length pair.1 : Nat) : ℝ) / c := by
    intro pair _
    push_cast
    ring
  rw [List.map_congr_left hterm, sum_map_div, Nat.cast_list_sum, List.map_map]
  rfl

/-- The encoder never emits the empty codeword for a leaf symbol, including for a lone
leaf, where it emits `[false]`. -/
private theorem code_getD_ne_nil_of_mem_symbols {α : Type u} [DecidableEq α]
    {tree : HuffmanTree α} {symbol : α} (h : symbol ∈ tree.symbols) :
    (tree.code? symbol).getD [] ≠ [] := by
  obtain ⟨bits, hbits⟩ := Option.isSome_iff_exists.mp (tree.code?_isSome_of_mem_symbols h)
  rw [hbits]
  simp only [Option.getD_some]
  cases tree with
  | leaf value weight =>
      simp only [HuffmanTree.code?] at hbits
      split at hbits
      · simp only [Option.some.injEq] at hbits
        rw [← hbits]
        exact List.cons_ne_nil _ _
      · cases hbits
  | fork left right =>
      simp only [HuffmanTree.code?] at hbits
      cases hleft : left.pathCode? symbol with
      | some leftBits =>
          simp only [hleft, Option.some.injEq] at hbits
          rw [← hbits]
          exact List.cons_ne_nil _ _
      | none =>
          cases hright : right.pathCode? symbol with
          | none => simp [hleft, hright] at hbits
          | some rightBits =>
              simp only [hleft, hright, Option.map_some, Option.some.injEq] at hbits
              rw [← hbits]
              exact List.cons_ne_nil _ _

/-- Shannon's expected length for a code on the input symbols, under the normalized input
weights, is the code's natural-number cost on the input divided by the normalizing
constant. -/
private theorem sum_symbols_normalized_length {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} (hnd : (input.map Prod.fst).Nodup)
    {weight : α → Nat} (hweight : ∀ pair ∈ input, weight pair.1 = pair.2)
    (code : α → List Bool) (c : ℝ) :
    (∑ symbol : {a // a ∈ input.map Prod.fst},
        (weight symbol.1 : ℝ) / c * ((code symbol.1).length : ℝ)) =
      ((input.map fun pair => pair.2 * (code pair.1).length).sum : ℝ) / c := by
  rw [sum_input_symbols hnd (fun a => (weight a : ℝ) / c * ((code a).length : ℝ)),
    List.map_congr_left (fun pair hpair => by rw [hweight pair hpair])]
  exact sum_normalized_mul_length input (fun a => (code a).length) c

/-- The entropy bounds, proved together because they share Shannon's two bounds and differ
only in the one-symbol case. The public statements below separate them. -/
private theorem entropy_sandwich_core {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α}
    (hresult : huffman input = some tree) (hpos : ∀ pair ∈ input, 0 < pair.2) :
    entropyBits input ≤
        (tree.weightedPathLength : ℝ) / ((input.map Prod.snd).sum : ℝ) ∧
      (tree.weightedPathLength : ℝ) / ((input.map Prod.snd).sum : ℝ) <
        entropyBits input + 1 ∧
      entropyBits input ≤
        (tree.encodedLength : ℝ) / ((input.map Prod.snd).sum : ℝ) ∧
      (tree.encodedLength : ℝ) / ((input.map Prod.snd).sum : ℝ) ≤
        entropyBits input + 1 := by
  cases tree with
  | leaf symbol weight =>
      have hinput : input = [(symbol, weight)] :=
        List.perm_singleton.mp (huffman_weightedLeaves_perm hresult).symm
      subst hinput
      have hweight : 0 < weight := hpos _ List.mem_cons_self
      have hw : (weight : ℝ) ≠ 0 := by exact_mod_cast hweight.ne'
      simp [entropyBits, HuffmanTree.weightedPathLength, HuffmanTree.encodedLength, hw]
  | fork left right =>
      have hnd := input_symbols_nodup_of_huffman hresult
      have hne : input ≠ [] := by
        rintro rfl
        simp [huffman] at hresult
      have htotalNat : 0 < (input.map Prod.snd).sum :=
        List.sum_pos _ (fun n hn => by
          obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hn
          exact hpos pair hpair) (fun h => hne (List.map_eq_nil_iff.mp h))
      set total : ℝ := ((input.map Prod.snd).sum : ℝ) with htotal
      have htotalPos : 0 < total := by
        rw [htotal]
        exact_mod_cast htotalNat
      obtain ⟨weight, hweight⟩ := exists_weight_of_nodup hnd
      have hweightPos : ∀ symbol : {a // a ∈ input.map Prod.fst}, 0 < weight symbol.1 := by
        intro symbol
        obtain ⟨pair, hpair, hfirst⟩ := List.mem_map.mp symbol.2
        rw [← hfirst, hweight pair hpair]
        exact hpos pair hpair
      have hp_pos : ∀ symbol : {a // a ∈ input.map Prod.fst},
          0 < (weight symbol.1 : ℝ) / total :=
        fun symbol => div_pos (by exact_mod_cast hweightPos symbol) htotalPos
      have hp_sum : (∑ symbol : {a // a ∈ input.map Prod.fst},
          (weight symbol.1 : ℝ) / total) = 1 := by
        have hsum : (input.map fun pair => (pair.2 : ℝ)).sum = total := by
          rw [htotal, Nat.cast_list_sum, List.map_map]
          rfl
        rw [sum_input_symbols hnd (fun a => (weight a : ℝ) / total),
          List.map_congr_left (fun pair hpair => by rw [hweight pair hpair]),
          sum_map_div, hsum]
        exact div_self htotalPos.ne'
      have hentropy : entropyBits input =
          -(∑ symbol : {a // a ∈ input.map Prod.fst},
              (weight symbol.1 : ℝ) / total * Real.log ((weight symbol.1 : ℝ) / total)) /
            Real.log 2 := by
        rw [sum_input_symbols hnd (fun a => (weight a : ℝ) / total *
              Real.log ((weight a : ℝ) / total)),
          List.map_congr_left (fun pair hpair => by rw [hweight pair hpair])]
        rfl
      -- Shannon's prefix-free code, extended off the input symbols, bounds the weighted
      -- path length by optimality.
      obtain ⟨codeSub, hpfSub, hlt⟩ :=
        shannon_source_coding_upper_bound
          (fun symbol : {a // a ∈ input.map Prod.fst} => (weight symbol.1 : ℝ) / total)
          hp_pos hp_sum (β := Bool) (by decide)
      set code : α → List Bool :=
        fun a => if h : a ∈ input.map Prod.fst then codeSub ⟨a, h⟩ else []
      have hcode : ∀ symbol : {a // a ∈ input.map Prod.fst}, code symbol.1 = codeSub symbol :=
        fun symbol => dite_eq_left symbol.2
      have hpf : MathlibExt.InformationTheory.IsPrefixFree
          fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1 := by
        intro first second hne' hprefix
        dsimp only at hprefix
        rw [hcode first, hcode second] at hprefix
        exact hpfSub hne' hprefix
      have hexpected : (∑ symbol : {a // a ∈ input.map Prod.fst},
            (weight symbol.1 : ℝ) / total * ((codeSub symbol).length : ℝ)) =
          ((input.map fun pair => pair.2 * (code pair.1).length).sum : ℝ) / total := by
        rw [Finset.sum_congr rfl (fun symbol _ => by rw [← hcode symbol])]
        exact sum_symbols_normalized_length hnd hweight code total
      rw [hexpected] at hlt
      simp only [Fintype.card_bool, Nat.cast_ofNat] at hlt
      rw [← hentropy] at hlt
      have hupper : ((HuffmanTree.fork left right).weightedPathLength : ℝ) / total <
          entropyBits input + 1 :=
        lt_of_le_of_lt
          ((div_le_div_iff_of_pos_right htotalPos).mpr
            (by exact_mod_cast huffman_optimal_prefixFree hresult hpf)) hlt
      -- Shannon's lower bound, applied to the Huffman code itself. That code is
      -- prefix-free on the input symbols and never empty, so it is uniquely decodable,
      -- and its cost on the input is the encoded length.
      set huffCode : α → List Bool :=
        fun a => ((HuffmanTree.fork left right).code? a).getD []
      have hmemTree : ∀ a ∈ input.map Prod.fst, a ∈ (HuffmanTree.fork left right).symbols :=
        fun a ha => ((huffman_weightedLeaves_perm hresult).map Prod.fst).mem_iff.mpr ha
      have hpfHuff : MathlibExt.InformationTheory.IsPrefixFree
          fun symbol : {a // a ∈ input.map Prod.fst} => huffCode symbol.1 := by
        intro first second hne' hprefix
        exact (HuffmanTree.fork left right).prefixFree
          (a₁ := ⟨first.1, hmemTree first.1 first.2⟩)
          (a₂ := ⟨second.1, hmemTree second.1 second.2⟩)
          (fun h => hne' (Subtype.ext (by injection h))) hprefix
      have hpfSet : InformationTheory.IsPrefixFree
          (Set.range fun symbol : {a // a ∈ input.map Prod.fst} => huffCode symbol.1) := by
        rintro _ ⟨first, rfl⟩ _ ⟨second, rfl⟩ hprefix
        have hEq : first = second := hpfHuff.eq_of_isPrefix hprefix
        rw [hEq]
      have hnil : [] ∉ Set.range
          fun symbol : {a // a ∈ input.map Prod.fst} => huffCode symbol.1 := by
        rintro ⟨symbol, hsymbol⟩
        exact code_getD_ne_nil_of_mem_symbols (hmemTree symbol.1 symbol.2) hsymbol
      have hud := hpfSet.isUniquelyDecodable hnil
      have hcostHuff : (input.map fun pair => pair.2 * (huffCode pair.1).length).sum =
          (HuffmanTree.fork left right).encodedLength := by
        rw [← (HuffmanTree.fork left right).encodedLength_eq_sum_codeLengths
              (tree_symbols_nodup_of_huffman hresult),
          sum_weightedLeaves_eq_sum_input hresult]
        congr 1
        refine List.map_congr_left fun pair _ => ?_
        have hhuff : huffCode pair.1 =
            ((HuffmanTree.fork left right).code? pair.1).getD [] := rfl
        rw [hhuff]
        cases (HuffmanTree.fork left right).code? pair.1 <;> simp
      have hlower := shannon_source_coding_lower_bound
        (fun symbol : {a // a ∈ input.map Prod.fst} => (weight symbol.1 : ℝ) / total)
        hp_pos hp_sum (β := Bool) (by decide)
        (fun symbol : {a // a ∈ input.map Prod.fst} => huffCode symbol.1)
        hpfHuff.injective hud
      rw [sum_symbols_normalized_length hnd hweight huffCode total, hcostHuff] at hlower
      simp only [Fintype.card_bool, Nat.cast_ofNat] at hlower
      rw [← hentropy] at hlower
      have henc : (HuffmanTree.fork left right).encodedLength =
          (HuffmanTree.fork left right).weightedPathLength :=
        HuffmanTree.encodedLength_fork left right
      rw [henc] at hlower
      exact ⟨hlower, hupper, by rw [henc]; exact hlower,
        by rw [henc]; exact hupper.le⟩

/-- **Entropy sandwich for Huffman's weighted path length.** Suppose the Huffman
construction returns the tree `tree` for a list `input` of symbol–weight pairs, every weight
in `input` is positive, $W$ is the sum of those weights, and $H$ is the entropy in bits of
the normalized weights,
$H = -\left(\sum_{(s,w) \in \mathrm{input}} (w/W) \log (w/W)\right) / \log 2$
with the natural logarithm. Then
$H \le \mathrm{weightedPathLength} / W < H + 1$.

The weighted path length measures root-to-leaf depths, so on a one-symbol input both it and
the entropy are zero and the upper bound stays strict. `encodedLength` instead charges one
bit for a lone symbol, and `huffman_encodedLength_entropy_sandwich` records the
corresponding non-strict bound. Positivity matters for the strict bound: with one symbol of
positive weight and one of weight zero, the entropy is zero and the weighted path length per
unit weight is one. -/
theorem huffman_weightedPathLength_entropy_sandwich {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α}
    (hresult : huffman input = some tree) (hpos : ∀ pair ∈ input, 0 < pair.2) :
    -(input.map fun pair =>
          (pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ) *
            Real.log ((pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ))).sum /
        Real.log 2 ≤
      (tree.weightedPathLength : ℝ) / ((input.map Prod.snd).sum : ℝ) ∧
    (tree.weightedPathLength : ℝ) / ((input.map Prod.snd).sum : ℝ) <
      -(input.map fun pair =>
            (pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ) *
              Real.log ((pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ))).sum /
          Real.log 2 + 1 := by
  have h := entropy_sandwich_core hresult hpos
  exact ⟨h.1, h.2.1⟩

/-- **Entropy sandwich for Huffman's encoded length.** Suppose the Huffman construction
returns the tree `tree` for a list `input` of symbol–weight pairs, every weight in `input`
is positive, $W$ is the sum of those weights, and $H$ is the entropy in bits of the
normalized weights,
$H = -\left(\sum_{(s,w) \in \mathrm{input}} (w/W) \log (w/W)\right) / \log 2$
with the natural logarithm. Then
$H \le \mathrm{encodedLength} / W \le H + 1$.

The upper bound cannot be made strict in general. On a one-symbol input the entropy is
zero while the encoder spends one bit, so the encoded length per unit weight equals
$H + 1$ there; with at least two symbols the encoded length is the weighted path length and
`huffman_weightedPathLength_entropy_sandwich` gives a strict bound. Inputs with weights of
zero are not covered here.
`HuffmanTree.encodedLength_eq_sum_codeLengths` states when `encodedLength` is the encoder's
emitted cost. -/
theorem huffman_encodedLength_entropy_sandwich {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α}
    (hresult : huffman input = some tree) (hpos : ∀ pair ∈ input, 0 < pair.2) :
    -(input.map fun pair =>
          (pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ) *
            Real.log ((pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ))).sum /
        Real.log 2 ≤
      (tree.encodedLength : ℝ) / ((input.map Prod.snd).sum : ℝ) ∧
    (tree.encodedLength : ℝ) / ((input.map Prod.snd).sum : ℝ) ≤
      -(input.map fun pair =>
            (pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ) *
              Real.log ((pair.2 : ℝ) / ((input.map Prod.snd).sum : ℝ))).sum /
          Real.log 2 + 1 := by
  have h := entropy_sandwich_core hresult hpos
  exact ⟨h.2.2.1, h.2.2.2⟩

end Cslib.Algorithms.Lean
