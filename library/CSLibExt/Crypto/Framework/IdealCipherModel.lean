/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.ProbabilisticOracleProgram

/-!
# Ideal cipher model

The ideal cipher on a finite set `K` of keys and a finite set `X` of blocks draws a family
`Π : K → Equiv.Perm X` of permutations uniformly. An adversary in the ideal cipher model is a
probabilistic oracle program, run with `runProbabilisticOracle`, whose queries are forward queries
`(k, x)`, answered by `Π k x`, and inverse queries `(k, y)`, answered by `(Π k).symm y`. The lazy
sampler draws the cipher while the adversary runs: it keeps one table per key of the pairs fixed so
far, answers a query that the table of its key already settles from that table, and answers any
other query uniformly among the blocks that this table has not used on the side of the answer,
recording the new pair.

## Main definitions

* `Query K X`: the forward and inverse queries.
* `Adversary Smp K X α`: the probabilistic oracle programs over these queries, with private draws
  from the family `Smp` and outputs in `α`.
* `idealCipher K X`: the uniform distribution on `K → Equiv.Perm X`.
* `cipherHandler`: the handler whose state is a family of permutations, which answers by it.
* `lazyHandler`: the lazy sampler, whose state is a family of tables `K → Table X X`. A forward
  query runs `LazySampling.lazyRP` from the table of its key on the program that asks it once. An
  inverse query is answered from the table of its key when that table records its block, and
  otherwise by `LazySampling.condUniform` on the blocks at which that table records nothing.
* `runWithTranscript h c s`: the law of the output of `c` together with its transcript, the list of
  its queries with their answers in order, when `c` runs against `h` from `s`. Private draws are
  not recorded.

## Main result

* `runWithTranscript_lazyHandler`: from the empty tables, the lazy sampler gives every adversary
  the law of output and transcript of the experiment that draws `Π` from `idealCipher K X` and
  answers by `Π`.

Two cases of `lazyHandler` rest on conventions: a forward query that its table does not settle,
when that table already uses every block as an answer, is answered uniformly on all of `X` (the
convention of `condUniform`, inherited from `lazyRP`); and an inverse query whose block its table
records at several blocks gets the choice of `Function.invFun`. The proof of
`runWithTranscript_lazyHandler` shows that along a run from the empty tables some family of
permutations agrees with every table, so neither case arises there.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
  (§4.7, pp. 154–155; proof of Theorem 4.15, Game 0, pp. 163–164)][boneh2023cryptography]
* [J. Black, P. Rogaway and T. Shrimpton, *Black-Box Analysis of the Block-Cipher-Based
  Hash-Function Constructions from PGV*, full version (§1, pp. 1–2; §2, pp. 6–8; Figure 4,
  p. 9)][black2002blackbox]
* [C. E. Shannon, *Communication Theory of Secrecy Systems*, Bell System Technical Journal 28(4)
  (1949), 656–715 (not read; unverified)][shannon1949communication]
-/

@[expose] public section

namespace Cslib.Crypto.Framework.IdealCipherModel

open Finset Cslib.Probability.PMF LazySampling

universe u v w

/-- **Queries in the ideal cipher model.** Let $K$ be a set of keys and $X$ a set of blocks. A
query is either a forward query $(k, x)$ or an inverse query $(k, y)$, with a key $k \in K$ and a
block $x \in X$, respectively $y \in X$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§4.7.1, pp. 154–155)][boneh2023cryptography]; [J. Black, P. Rogaway and T. Shrimpton,
*Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV*, full version
(§1, p. 2)][black2002blackbox]. -/
inductive Query (K X : Type u) : Type u
  | forward (k : K) (x : X)
  | inverse (k : K) (y : X)

/-- **Adversaries in the ideal cipher model.** Let $K$ be a set of keys, $X$ a set of blocks and $A$
a set of outputs, and let $(\mu_i)_{i \in I}$ be probability mass functions, $\mu_i$ on a set $O(i)$
of outcomes, the laws of the private draws. An adversary on $(K, X)$ with outputs in $A$ is a
probabilistic oracle program whose queries are the forward queries $(k, x)$ and the inverse queries
$(k, y)$, with $k \in K$ and $x, y \in X$, each answered by a block of $X$: a well-founded tree
whose leaves carry outputs in $A$ and whose inner nodes are queries, with one subtree for each block
of $X$, and private draws $i \in I$, with one subtree for each outcome in $O(i)$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§4.7.1, pp. 154–155)][boneh2023cryptography]; [J. Black, P. Rogaway and T. Shrimpton,
*Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV*, full version
(§1, p. 2)][black2002blackbox]. -/
abbrev Adversary (Smp : SampleFam.{u}) (K X : Type u) (α : Type w) : Type (max u w) :=
  (WithSample Smp (OracleSig (Query K X) X)).FreeM α

/-- **Ideal cipher.** Let $K$ be a finite set of keys and $X$ a finite set of blocks, both with
decidable equality. The ideal cipher on $(K, X)$ is the uniform probability distribution on the
finite set of all families $\Pi = (\Pi_k)_{k \in K}$ of permutations $\Pi_k$ of $X$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§4.7, p. 154; §4.7.1, p. 154)][boneh2023cryptography] draw for each key a uniformly random
permutation of the blocks, the permutations of distinct keys being independent; [J. Black,
P. Rogaway and T. Shrimpton, *Black-Box Analysis of the Block-Cipher-Based Hash-Function
Constructions from PGV*, full version (§1, p. 2; §2, p. 6)][black2002blackbox] draw uniformly
at random a block cipher on these keys and blocks, that is, a family of permutations of the blocks
indexed by the keys. They trace the model (§1, pp. 1–2) to [C. E. Shannon, *Communication Theory
of Secrecy Systems*, Bell System Technical Journal 28(4) (1949), 656–715 (not read;
unverified)][shannon1949communication]. -/
noncomputable def idealCipher (K X : Type u) [Fintype K] [DecidableEq K] [Fintype X]
    [DecidableEq X] : PMF (K → Equiv.Perm X) :=
  uniformOfFintype (K → Equiv.Perm X)

variable {K X : Type u}

/-- **Answers of a family of permutations.** Let $K$ be a set of keys and $X$ a set of blocks. This
is the stateful handler, assigning to each state and each query a probability mass function on
pairs of an answer in $X$ and a next state, whose states are the families
$\Pi = (\Pi_k)_{k \in K}$ of permutations of $X$. In the state $\Pi$ it answers the forward query
$(k, x)$ with $\Pi_k(x)$ and the inverse query $(k, y)$ with $\Pi_k^{-1}(y)$, each with probability
one, and the next state is $\Pi$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§4.7.1, pp. 154–155)][boneh2023cryptography]; [J. Black, P. Rogaway and T. Shrimpton,
*Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV*, full version
(§1, p. 2)][black2002blackbox]. -/
noncomputable def cipherHandler :
    (K → Equiv.Perm X) → Query K X → PMF (X × (K → Equiv.Perm X))
  | π, .forward k x => PMF.pure (π k x, π)
  | π, .inverse k y => PMF.pure ((π k).symm y, π)

/-- **Lazy sampler of the ideal cipher.** Let $K$ be a set of keys with decidable equality and let
$X$ be a finite nonempty set of blocks with decidable equality. The lazy sampler is the stateful
handler, assigning to each state and each query a probability mass function on pairs of an answer
in $X$ and a next state, whose states are the families $T = (T_k)_{k \in K}$ of tables: each $T_k$
records, at each block $x \in X$, either nothing or a block $T_k(x) \in X$. In the state $T$:

* the forward query $(k, x)$ is answered as the lazy random permutation answers the one query $x$
  from the table $T_k$: if $T_k$ records a block $y$ at $x$, the answer is $y$ and the next state
  is $T$; otherwise the answer $y$ is drawn uniformly from the blocks that $T_k$ records at no
  block, or uniformly from $X$ if there is no such block, and the next state records $y$ at $x$ in
  the table of $k$;
* the inverse query $(k, y)$: if $T_k$ records $y$ at some block, the answer is such a block,
  always the same choice among them when there are several, and the next state is $T$; otherwise
  the answer $x$ is drawn uniformly from the blocks at which $T_k$ records nothing, or uniformly
  from $X$ if there is no such block, and the next state records $y$ at $x$ in the table of $k$.

A next state agrees with $T$ except at the new entry.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (proof of
Theorem 4.15, Game 0, pp. 163–164)][boneh2023cryptography], in the case where each key has its own
partial permutation; [J. Black, P. Rogaway and T. Shrimpton, *Black-Box Analysis of the
Block-Cipher-Based Hash-Function Constructions from PGV*, full version (Figure 4,
p. 9)][black2002blackbox], whose simulation looks nothing up, as its adversaries never ask a query
whose answer they already know (§2, p. 8). In the proof of Theorem 4.15 each table is a partial
permutation (p. 163), which never records one block at two blocks; the uniform answer on all of
$X$ when no block is left and the fixed choice among several blocks are conventions of this
definition. -/
noncomputable def lazyHandler [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X] :
    (K → Table X X) → Query K X → PMF (X × (K → Table X X))
  | T, .forward k x =>
    (lazyRP (OracleComp.query x OracleComp.done) (T k)).map fun p =>
      (p.1, Function.update T k p.2)
  | T, .inverse k y =>
    if ∃ x, T k x = some y then PMF.pure (Function.invFun (T k) (some y), T)
    else (condUniform {x | T k x = none}).map fun x =>
      (x, Function.update T k (Function.update (T k) x (some y)))

/-- **Run of an adversary with its transcript.** Let $K$ be a set of keys, $X$ a set of blocks, $A$
a set of outputs and $\Sigma$ a set of states, and let $(\mu_i)_{i \in I}$ be probability mass
functions, $\mu_i$ on a set $O(i)$ of outcomes, the laws of the private draws. Let $h$ be a stateful
handler, assigning to each state $\sigma \in \Sigma$ and each query $q$, forward or inverse, a
probability mass function $h(\sigma, q)$ on pairs of an answer in $X$ and a next state in $\Sigma$.
Let $c$ be an adversary on $(K, X)$ with outputs in $A$: a well-founded tree whose leaves carry
outputs in $A$ and whose inner nodes are queries, with one subtree for each block of $X$, and
private draws $i \in I$, with one subtree for each outcome in $O(i)$. Let $\sigma_0 \in \Sigma$.

The run of $c$ against $h$ from $\sigma_0$ with its transcript is the probability mass function on
the pairs $(a, \tau)$ of an output $a \in A$ and a finite sequence $\tau$ of pairs of a query and a
block, obtained by running $c$ from the state $\sigma_0$ and the empty sequence: a leaf with output
$a$ ends the run with $a$ and the current sequence; a private draw $i$ draws $b$ from $\mu_i$ and
goes on with the subtree of $b$, with the same state and sequence; and a query $q$ at the state
$\sigma$ draws $(r, \sigma')$ from $h(\sigma, q)$ and goes on with the subtree of $r$ from the state
$\sigma'$, with the pair $(q, r)$ appended to the sequence. The final state is not kept.

Source: introduced here. The simulated oracles of [J. Black, P. Rogaway and T. Shrimpton,
*Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV*, full version
(Figure 4, p. 9)][black2002blackbox] return, besides the adversary's output, the key, the input and
the output of each query, in order. -/
noncomputable def runWithTranscript {Smp : SampleFam.{u}} {σ : Type v} {α : Type w}
    (h : σ → Query K X → PMF (X × σ)) (c : Adversary Smp K X α) (s : σ) :
    PMF (α × List (Query K X × X)) :=
  (runProbabilisticOracle (fun p q => (h p.1 q).map fun r => (r.1, r.2, p.2 ++ [(q, r.1)])) c
    (s, [])).map fun r => (r.1, r.2.2)

/-! ### The lazy sampler gives the law of the ideal cipher -/

section LazyEqEager

-- The answer of a family of permutations to a query.
private def replyOf (π : K → Equiv.Perm X) : Query K X → X
  | .forward k x => π k x
  | .inverse k y => (π k).symm y

private theorem cipherHandler_eq_pure (π : K → Equiv.Perm X) (q : Query K X) :
    cipherHandler π q = PMF.pure (replyOf π q, π) := by
  cases q <;> rfl

-- The handler of `runWithTranscript`: `h` acts on the first component of the state, and the query
-- and its answer are appended to the list in the second component.
private noncomputable def scribe {σ : Type v} (h : σ → Query K X → PMF (X × σ)) :
    σ × List (Query K X × X) → Query K X → PMF (X × (σ × List (Query K X × X))) :=
  fun p q => (h p.1 q).map fun r => (r.1, r.2, p.2 ++ [(q, r.1)])

variable [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]

-- The families of permutations that agree with every entry of the tables `T`, as main's
-- `consistentSet` for the uncurried tables.
private noncomputable abbrev agreeing (T : K → Table X X) : Finset (K → Equiv.Perm X) :=
  consistentSet (fun (π : K → Equiv.Perm X) (p : K × X) => π p.1 p.2) fun p => T p.1 p.2

private theorem mem_agreeing {T : K → Table X X} {π : K → Equiv.Perm X} :
    π ∈ agreeing T ↔ ∀ k x y, T k x = some y → π k x = y := by
  simp only [mem_consistentSet, Consistent, Prod.forall]

private theorem agreeing_empty : agreeing (fun _ : K => (Table.empty : Table X X)) = univ :=
  consistentSet_empty _

private theorem filter_agreeing {T : K → Table X X} {k : K} {x : X} (hx : T k x = none) (y : X) :
    {π ∈ agreeing T | π k x = y} =
      agreeing (Function.update T k (Function.update (T k) x (some y))) := by
  have hT : (fun p : K × X => Function.update T k (Function.update (T k) x (some y)) p.1 p.2) =
      Function.update (fun p : K × X => T p.1 p.2) (k, x) (some y) := by
    funext ⟨k', x'⟩
    by_cases hk : k' = k
    · subst hk
      by_cases hx' : x' = x
      · subst hx'
        simp
      · simp [hx']
    · simp [hk]
  rw [agreeing, agreeing, hT]
  exact filter_consistentSet _ (T := fun p : K × X => T p.1 p.2) (x := (k, x)) hx y

private theorem filter_agreeing_symm {T : K → Table X X} {k : K} {x : X} (hx : T k x = none)
    (y : X) :
    {π ∈ agreeing T | (π k).symm y = x} =
      agreeing (Function.update T k (Function.update (T k) x (some y))) := by
  rw [← filter_agreeing hx y]
  exact filter_congr fun π _ => by rw [Equiv.symm_apply_eq, eq_comm]

private theorem apply_mem_freshSet {T : K → Table X X} {k : K} {x : X} (hx : T k x = none)
    {π : K → Equiv.Perm X} (hπ : π ∈ agreeing T) : π k x ∈ freshSet (T k) := by
  rw [mem_freshSet]
  intro z hz
  rw [(π k).injective (mem_agreeing.1 hπ k z _ hz), hx] at hz
  cases hz

private theorem symm_apply_mem {T : K → Table X X} {k : K} {y : X}
    (hy : ¬ ∃ x, T k x = some y) {π : K → Equiv.Perm X} (hπ : π ∈ agreeing T) :
    (π k).symm y ∈ ({x | T k x = none} : Finset X) := by
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  cases hz : T k ((π k).symm y) with
  | none => rfl
  | some w =>
    have hyw := mem_agreeing.1 hπ k _ w hz
    rw [Equiv.apply_symm_apply] at hyw
    subst hyw
    exact (hy ⟨_, hz⟩).elim

-- Swapping two unused answers `a` and `b` in the permutation of key `k` exchanges the families
-- that answer `a` at `x` with those that answer `b`.
private theorem card_filter_apply {T : K → Table X X} {k : K} {x : X} :
    ∀ y ∈ freshSet (T k), ∀ y' ∈ freshSet (T k),
      #{π ∈ agreeing T | π k x = y} = #{π ∈ agreeing T | π k x = y'} := by
  have key : ∀ {a b : X}, a ∈ freshSet (T k) → b ∈ freshSet (T k) →
      ∀ π ∈ ({π ∈ agreeing T | π k x = a} : Finset _),
        Function.update π k ((π k).trans (Equiv.swap a b)) ∈
          ({π ∈ agreeing T | π k x = b} : Finset _) := by
    intro a b ha hb π hπ
    rw [mem_filter] at hπ ⊢
    refine ⟨mem_agreeing.2 fun k' z w hz => ?_, by simp [hπ.2]⟩
    have hw := mem_agreeing.1 hπ.1 k' z w hz
    by_cases hk : k' = k
    · subst hk
      have hwa : w ≠ a := by rintro rfl; exact mem_freshSet.1 ha z hz
      have hwb : w ≠ b := by rintro rfl; exact mem_freshSet.1 hb z hz
      simp [hw, Equiv.swap_apply_of_ne_of_ne hwa hwb]
    · simp [hk, hw]
  intro y hy y' hy'
  refine card_nbij' (fun π => Function.update π k ((π k).trans (Equiv.swap y y')))
    (fun π => Function.update π k ((π k).trans (Equiv.swap y y'))) (fun π hπ => key hy hy' π hπ)
    (fun π hπ => Equiv.swap_comm y y' ▸ key hy' hy π hπ) (fun π _ => ?_) (fun π _ => ?_) <;>
  · funext k'
    by_cases hk : k' = k
    · subst hk
      ext z
      simp
    · simp [hk]

-- Swapping two unrecorded blocks `a` and `b` before the permutation of key `k` exchanges the
-- families whose inverse sends `y` to `a` with those that send it to `b`.
private theorem card_filter_symm_apply {T : K → Table X X} {k : K} {y : X} :
    ∀ x ∈ ({x | T k x = none} : Finset X), ∀ x' ∈ ({x | T k x = none} : Finset X),
      #{π ∈ agreeing T | (π k).symm y = x} = #{π ∈ agreeing T | (π k).symm y = x'} := by
  have key : ∀ {a b : X}, T k a = none → T k b = none →
      ∀ π ∈ ({π ∈ agreeing T | (π k).symm y = a} : Finset _),
        Function.update π k ((Equiv.swap a b).trans (π k)) ∈
          ({π ∈ agreeing T | (π k).symm y = b} : Finset _) := by
    intro a b ha hb π hπ
    rw [mem_filter] at hπ ⊢
    refine ⟨mem_agreeing.2 fun k' z w hz => ?_, by simp [hπ.2]⟩
    have hw := mem_agreeing.1 hπ.1 k' z w hz
    by_cases hk : k' = k
    · subst hk
      have hza : z ≠ a := by rintro rfl; rw [ha] at hz; cases hz
      have hzb : z ≠ b := by rintro rfl; rw [hb] at hz; cases hz
      simp [hw, Equiv.swap_apply_of_ne_of_ne hza hzb]
    · simp [hk, hw]
  intro x hx x' hx'
  rw [mem_filter] at hx hx'
  refine card_nbij' (fun π => Function.update π k ((Equiv.swap x x').trans (π k)))
    (fun π => Function.update π k ((Equiv.swap x x').trans (π k)))
    (fun π hπ => key hx.2 hx'.2 π hπ)
    (fun π hπ => Equiv.swap_comm x x' ▸ key hx'.2 hx.2 π hπ) (fun π _ => ?_) (fun π _ => ?_) <;>
  · funext k'
    by_cases hk : k' = k
    · subst hk
      ext z
      simp
    · simp [hk]

-- A fibre over a point of `F` is nonempty when the fibres over `F` have equal sizes and some
-- point of `F` has a nonempty fibre.
private theorem filter_nonempty_of_card {Ω β : Type*} [DecidableEq β] {S : Finset Ω}
    {g : Ω → β} {F : Finset β}
    (hcard : ∀ y ∈ F, ∀ y' ∈ F, #{a ∈ S | g a = y} = #{a ∈ S | g a = y'}) {a₀ : Ω}
    (ha₀ : a₀ ∈ S) (hg : g a₀ ∈ F) {y : β} (hy : y ∈ F) :
    ({a ∈ S | g a = y} : Finset Ω).Nonempty := by
  rw [← card_pos, hcard y hy (g a₀) hg, card_pos]
  exact ⟨a₀, mem_filter.2 ⟨ha₀, rfl⟩⟩

private theorem lazyRP_query_done [Nonempty X] (T : Table X X) (x : X) :
    lazyRP (OracleComp.query x OracleComp.done) T = rpStep T x := by
  simp only [lazyRP, runState]
  exact PMF.bind_pure _

-- One step of the lazy sampler from tables that some family of permutations agrees with: the
-- uniform family consistent with the tables splits along the step, every next state is again
-- agreed with by some family, and every family consistent with a next state gives the answer.
private theorem lazy_step [Nonempty X] (T : K → Table X X) (hT : (agreeing T).Nonempty)
    (q : Query K X) :
    condUniform (agreeing T) = (lazyHandler T q).bind (fun p => condUniform (agreeing p.2)) ∧
      ∀ p ∈ (lazyHandler T q).support,
        (agreeing p.2).Nonempty ∧ ∀ π ∈ agreeing p.2, replyOf π q = p.1 := by
  obtain ⟨π₀, hπ₀⟩ := hT
  cases q with
  | forward k x =>
    change condUniform (agreeing T) =
        ((lazyRP (OracleComp.query x OracleComp.done) (T k)).map _).bind _ ∧
      ∀ p ∈ ((lazyRP (OracleComp.query x OracleComp.done) (T k)).map _).support, _
    rw [lazyRP_query_done]
    cases hx : T k x with
    | some y =>
      rw [rpStep_of_some hx, PMF.pure_map, Function.update_eq_self, PMF.pure_bind]
      refine ⟨rfl, fun p hp => ?_⟩
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact ⟨⟨π₀, hπ₀⟩, fun π hπ => mem_agreeing.1 hπ k x y hx⟩
    | none =>
      rw [rpStep, lazyStep_of_none _ hx, PMF.map_comp]
      have hF : (freshSet (T k)).Nonempty := ⟨_, apply_mem_freshSet hx hπ₀⟩
      refine ⟨?_, fun p hp => ?_⟩
      · rw [PMF.bind_map, condUniform_split (agreeing T) (fun π => π k x) (freshSet (T k)) ⟨π₀, hπ₀⟩
          (fun π hπ => apply_mem_freshSet hx hπ) card_filter_apply]
        congr 1
        funext y
        exact congrArg condUniform (filter_agreeing hx y)
      · rw [PMF.support_map] at hp
        obtain ⟨y, hy, rfl⟩ := hp
        have hyF := mem_of_mem_support_condUniform hF hy
        simp only [Function.comp_apply]
        rw [← filter_agreeing hx y]
        refine ⟨filter_nonempty_of_card card_filter_apply hπ₀ (apply_mem_freshSet hx hπ₀) hyF,
          fun π hπ => (mem_filter.1 hπ).2⟩
  | inverse k y =>
    change condUniform (agreeing T) =
        (if ∃ x, T k x = some y then PMF.pure (Function.invFun (T k) (some y), T) else _).bind _ ∧
      ∀ p ∈ (if ∃ x, T k x = some y then PMF.pure (Function.invFun (T k) (some y), T)
        else _).support, _
    split_ifs with hy
    · rw [PMF.pure_bind]
      refine ⟨rfl, fun p hp => ?_⟩
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      refine ⟨⟨π₀, hπ₀⟩, fun π hπ => ?_⟩
      change (π k).symm y = Function.invFun (T k) (some y)
      rw [Equiv.symm_apply_eq, mem_agreeing.1 hπ k _ y (Function.invFun_eq hy)]
    · have hF : ({x | T k x = none} : Finset X).Nonempty := ⟨_, symm_apply_mem hy hπ₀⟩
      refine ⟨?_, fun p hp => ?_⟩
      · rw [PMF.bind_map, condUniform_split (agreeing T) (fun π => (π k).symm y)
          ({x | T k x = none} : Finset X) ⟨π₀, hπ₀⟩ (fun π hπ => symm_apply_mem hy hπ)
          card_filter_symm_apply]
        refine bind_congr_support _ fun x hx => ?_
        have hx' := (mem_filter.1 (mem_of_mem_support_condUniform hF hx)).2
        exact congrArg condUniform (filter_agreeing_symm hx' y)
      · rw [PMF.support_map] at hp
        obtain ⟨x, hx, rfl⟩ := hp
        have hxF := mem_of_mem_support_condUniform hF hx
        simp only
        rw [← filter_agreeing_symm (mem_filter.1 hxF).2 y]
        refine ⟨filter_nonempty_of_card card_filter_symm_apply hπ₀ (symm_apply_mem hy hπ₀) hxF,
          fun π hπ => (mem_filter.1 hπ).2⟩

-- The run against the lazy sampler from tables `T` and a transcript `τ` is the run against a
-- family drawn uniformly among those that agree with `T`, by induction on the program.
private theorem run_record_lazyHandler [Nonempty X] {Smp : SampleFam.{u}} {α : Type w} :
    ∀ (c : Adversary Smp K X α) (T : K → Table X X) (τ : List (Query K X × X)),
      (agreeing T).Nonempty →
      (runProbabilisticOracle (scribe lazyHandler) c (T, τ)).map (fun r => (r.1, r.2.2)) =
        (condUniform (agreeing T)).bind fun π =>
          (runProbabilisticOracle (scribe cipherHandler) c (π, τ)).map fun r => (r.1, r.2.2)
  | .pure a, T, τ, _ => by
    simp only [runProbabilisticOracle, PMF.pure_map]
    exact (PMF.bind_const _ _).symm
  | .liftBind (.inl i) k, T, τ, hT => by
    change ((Smp.dist i).bind fun b => runProbabilisticOracle _ (k b) (T, τ)).map _ =
      (condUniform (agreeing T)).bind fun π =>
        ((Smp.dist i).bind fun b => runProbabilisticOracle _ (k b) (π, τ)).map _
    simp only [PMF.map_bind]
    rw [show (fun b => (runProbabilisticOracle (scribe lazyHandler) (k b) (T, τ)).map
        (fun r => (r.1, r.2.2))) = fun b => (condUniform (agreeing T)).bind fun π =>
          (runProbabilisticOracle (scribe cipherHandler) (k b) (π, τ)).map
            (fun r => (r.1, r.2.2)) from
        funext fun b => run_record_lazyHandler (k b) T τ hT]
    exact PMF.bind_comm _ _ _
  | .liftBind (.inr q) k, T, τ, hT => by
    change ((scribe lazyHandler (T, τ) q).bind fun p =>
        runProbabilisticOracle _ (k p.1) p.2).map _ =
      (condUniform (agreeing T)).bind fun π =>
        ((scribe cipherHandler (π, τ) q).bind fun p => runProbabilisticOracle _ (k p.1) p.2).map _
    obtain ⟨hsplit, hsupp⟩ := lazy_step T hT q
    simp only [scribe, cipherHandler_eq_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map,
      PMF.map_bind]
    calc (lazyHandler T q).bind (fun r => ((runProbabilisticOracle (scribe lazyHandler) (k r.1)
            (r.2, τ ++ [(q, r.1)])).map fun r => (r.1, r.2.2)))
        = (lazyHandler T q).bind fun r => (condUniform (agreeing r.2)).bind fun π =>
            (runProbabilisticOracle (scribe cipherHandler) (k (replyOf π q))
              (π, τ ++ [(q, replyOf π q)])).map fun r => (r.1, r.2.2) := by
          refine bind_congr_support _ fun r hr => ?_
          obtain ⟨hne, hans⟩ := hsupp r hr
          rw [run_record_lazyHandler (k r.1) r.2 _ hne]
          refine bind_congr_support _ fun π hπ => ?_
          rw [hans π (mem_of_mem_support_condUniform hne hπ)]
      _ = _ := by rw [← PMF.bind_bind, ← hsplit]

end LazyEqEager

/-- **Lazy sampling of the ideal cipher preserves outputs and transcripts.** Let $K$ be a finite set
of keys and $X$ a finite nonempty set of blocks, both with decidable equality, let $A$ be a set of
outputs, let $(\mu_i)_{i \in I}$ be probability mass functions, $\mu_i$ on a set $O(i)$ of
outcomes, the laws of the private draws, and let $c$ be an adversary on $(K, X)$ with outputs in
$A$: a well-founded tree whose leaves carry outputs in $A$ and whose inner nodes are forward queries
$(k, x)$ and inverse queries $(k, y)$, with $k \in K$ and $x, y \in X$, with one subtree for each
block of $X$, and private draws $i \in I$, with one subtree for each outcome in $O(i)$. For a
stateful handler $h$, assigning to each state and each query a probability mass function on pairs
of an answer in $X$ and a next state, and for a state $\sigma$, let $\rho_h(\sigma)$ be the law of
the pair of the output of $c$ and its transcript, the sequence of its queries with their answers in
order, when $c$ runs against $h$ from $\sigma$: a private draw $i$ draws from $\mu_i$ and is not
recorded, and a query $q$ in the state $\sigma'$ draws its answer and the next state from
$h(\sigma', q)$.

Let $\lambda$ be the lazy sampler, whose states are the families $T = (T_k)_{k \in K}$ of tables,
each $T_k$ recording at each block of $X$ either nothing or a block. In the state $T$ it answers a
forward query $(k, x)$ with $T_k(x)$, keeping the tables, if $T_k$ records a block at $x$, and
otherwise with a block $y$ drawn uniformly from those that $T_k$ records at no block, or from $X$
if there are none, and then records $y$ at $x$ in $T_k$. It answers an inverse query $(k, y)$ with
a block at which $T_k$ records $y$, keeping the tables, if there is one, always the same choice
among several, and otherwise with a block $x$ drawn uniformly from those at which $T_k$ records
nothing, or from $X$ if there are none, and then records $y$ at $x$ in $T_k$. For a family
$\Pi = (\Pi_k)_{k \in K}$ of permutations of $X$, let $h_\Pi$ be the handler whose state stays
$\Pi$ and which answers $(k, x)$ with $\Pi_k(x)$ and $(k, y)$ with $\Pi_k^{-1}(y)$. Then, with
$\varnothing$ the family of empty tables,

$$\rho_\lambda(\varnothing) = \frac{1}{N} \sum_{\Pi} \rho_{h_\Pi}(\Pi),$$

where the sum runs over the $N$ families $\Pi$ of permutations of $X$ indexed by $K$, each with
weight $1/N$ under the ideal cipher.

Source: derived here, after [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6 (proof of Theorem 4.15, Game 0, pp. 163–164)][boneh2023cryptography], which states
without proof that the game answering queries with this sampler, each key having its own partial
permutation, is equivalent to the experiment with the permutations drawn in advance, and
[J. Black, P. Rogaway and T. Shrimpton, *Black-Box Analysis of the Block-Cipher-Based
Hash-Function Constructions from PGV*, full version (Figure 4 and the proof of Lemma 3.3,
p. 9)][black2002blackbox], which states it for adversaries that never ask a query whose answer
they already know (§2, p. 8). The statement above covers every adversary, private draws included,
and the joint law of the output and the transcript. -/
theorem runWithTranscript_lazyHandler [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Nonempty X] {Smp : SampleFam.{u}} {α : Type w} (c : Adversary Smp K X α) :
    runWithTranscript lazyHandler c (fun _ => Table.empty) =
      (idealCipher K X).bind (runWithTranscript cipherHandler c) := by
  have h := run_record_lazyHandler c (fun _ => Table.empty) []
    (by rw [agreeing_empty]; exact univ_nonempty)
  rw [agreeing_empty, condUniform_univ] at h
  exact h

end Cslib.Crypto.Framework.IdealCipherModel
