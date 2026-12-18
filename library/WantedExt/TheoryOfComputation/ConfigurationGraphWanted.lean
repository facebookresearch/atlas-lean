/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.ConfigurationGraph

/-!
# Configuration graph of a space-bounded machine: wanted statements

Two statements about the configuration graphs of
`CSLibExt.Computability.Complexity.ConfigurationGraph`, for a machine that decides a language in
time `t` (`Cslib.Complexity.Classes.NTMDecidesInTime`) and in space `S`
(`Cslib.Complexity.Classes.NTMDecidesInSpace`) with `S(n) ≥ log₂ n`:

* `exists_single_acceptConfiguration`: a modification of the machine has the single accepting
  configuration `C_accept`, and accepts an input exactly when the input's configuration graph has a
  path from `C^x_start` to `C_accept`.
* `exists_bitEncoding_configGraph`: the vertices are described by `c * max (S n) 1` bits, so there
  are at most `2 ^ (c * max (S n) 1)` of them, and whether two such bitstrings describe the two ends
  of an edge is decided in space `O(S(n))`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ConfigurationGraph

open Cslib.Complexity.Classes

/-- **A single accepting configuration.** Let $M$ be a nondeterministic multi-tape Turing machine
over the boolean alphabet with finitely many states, and let $t, S : \mathbb{N} \to \mathbb{N}$ and
a set $L$ of bitstrings be such that:

* $M$ decides $L$ in time $t$ and in space $S$: for every input $x$, every computation path of $M$
  on $x$ with at least $t(|x|)$ steps ends in a halted configuration, every computation path of $M$
  on $x$ visits at most $S(|x|)$ work-tape cells in total, and $x \in L$ if and only if some
  computation path of $M$ on $x$ ends in a halted configuration with output $[\mathrm{true}]$;
* $S(n) \ge \log_2 n$ for every $n \ge 1$, that is, $\lceil \log_2 n \rceil \le S(n)$ since $S(n)$
  is a natural number; there is no condition at $n = 0$.

Then there are a nondeterministic multi-tape Turing machine $M'$ over the boolean alphabet with
finitely many states, $t' : \mathbb{N} \to \mathbb{N}$ and $c \in \mathbb{N}$ such that:

* if the transition relation of $M$ relates every state and tuple of read symbols to exactly one
  action, so does that of $M'$;
* $M'$ decides $L$ in time $t'$ and in space $n \mapsto c S(n) + c$, in the sense above;
* for every input $x$, a computation path of $M'$ on $x$ ends in a halted configuration with output
  $[\mathrm{true}]$ if and only if its last configuration, without the output tape, is the
  accepting configuration $C_{\mathrm{accept}}$: the halting state, the input head on position $0$,
  every work tape blank and every work head on cell $0$;
* for every input $x$, $x \in L$ if and only if the configuration graph $G_{M',x}$ of $M'$ for the
  space bound $n \mapsto c S(n) + c$ has vertices $C_0$ and $C_1$, where $C_0$ is the start
  configuration $C^x_{\mathrm{start}}$ of $M'$ and $C_1$ is $C_{\mathrm{accept}}$, and a directed
  path from $C_0$ to $C_1$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 modifies $M$ only to erase its work tapes before halting, and takes as vertices the
configurations reachable from $C^x_{\mathrm{start}}$. The source does not prove that the modified
machine can also move its heads to their leftmost cells, that it is deterministic when $M$ is, that
it decides $L$ in time $t'$ and in space $c S(n) + c$, or the statement for the configuration graph
whose vertices are all the configurations that use at most $c S(n) + c$ work-tape cells. -/
public theorem_wanted exists_single_acceptConfiguration
    {k : ℕ} {State : Type*} [Finite State] (M : Turing.MultiTapeNTM k Bool State)
    (t S : ℕ → ℕ) (L : Set (List Bool)) (ht : NTMDecidesInTime M t L)
    (hS : NTMDecidesInSpace M S L) (hlog : ∀ n, Nat.clog 2 n ≤ S n) :
    ∃ (k' : ℕ) (State' : Type) (_ : Finite State') (M' : Turing.MultiTapeNTM k' Bool State')
      (t' : ℕ → ℕ) (c : ℕ),
      (M.IsDeterministic → M'.IsDeterministic) ∧ NTMDecidesInTime M' t' L ∧
      NTMDecidesInSpace M' (fun n => c * S n + c) L ∧
      (∀ (x : List Bool) (p : M'.ComputationPath x),
        p.last.Halted ∧ p.last.output = [true] ↔
          p.last.core = acceptConfiguration k' Bool State' x.length) ∧
      ∀ x : List Bool, x ∈ L ↔
        ∃ C₀ C₁ : Vertex k' Bool State' x.length (c * S x.length + c),
          C₀.1 = startConfiguration M' x ∧ C₁.1 = acceptConfiguration k' Bool State' x.length ∧
          Relation.ReflTransGen (configGraph M' (fun n => c * S n + c) x).Adj C₀ C₁

open scoped Classical in
/-- **Vertices described by $c \max(S(n), 1)$ bits, with edges decided in space $O(S(n))$.** Let
$M$ be a nondeterministic multi-tape Turing machine over the boolean alphabet with finitely many
states. There is $c \in \mathbb{N}$, depending only on $M$, with the following property for all
$t, S : \mathbb{N} \to \mathbb{N}$ and every set $L$ of bitstrings such that:

* $M$ decides $L$ in time $t$ and in space $S$: for every input $x$, every computation path of $M$
  on $x$ with at least $t(|x|)$ steps ends in a halted configuration, every computation path of $M$
  on $x$ visits at most $S(|x|)$ work-tape cells in total, and $x \in L$ if and only if some
  computation path of $M$ on $x$ ends in a halted configuration with output $[\mathrm{true}]$;
* $S(n) \ge \log_2 n$ for every $n \ge 1$, that is, $\lceil \log_2 n \rceil \le S(n)$ since $S(n)$
  is a natural number; there is no condition at $n = 0$.

Write $m(n) = c \max(S(n), 1)$. There is a map sending each vertex of the configuration graphs
$G_{M,x}$ with $|x| = n$ to a bitstring of length $m(n)$, injective for each $n$, such that:

* for every input $x$, $G_{M,x}$ has at most $2^{m(|x|)}$ vertices;
* there are a deterministic multi-tape Turing machine $D$ over the boolean alphabet with finitely
  many states and $a, b \in \mathbb{N}$ such that, for every input $x$ and all bitstrings $u$ and
  $v$ of length $m(|x|)$, $D$ halts on the bitstring $\langle x, u, v \rangle$ defined below with
  output $[\mathrm{true}]$ if $u$ and $v$ are the bitstrings of vertices $C$ and $C'$ of $G_{M,x}$
  with an edge from $C$ to $C'$, and with output $[\mathrm{false}]$ otherwise, and every
  computation path of $D$ on this input visits at most $a S(|x|) + b$ work-tape cells.

Here $\langle x, u, v \rangle$ encodes the triple $(x, u, v)$ as follows. Write the bits as $1$
for true and $0$ for false, and, for a bitstring $w = w_1 \cdots w_\ell$, let
$\hat w = 1 w_1 0 \, 1 w_2 0 \cdots 1 w_\ell 0$, in which each bit $b$ becomes $1 b 0$, and
$\overline{w} = 1 w_1 \, 1 w_2 \cdots 1 w_\ell \, 0$, in which each bit is preceded by $1$ and a
final $0$ is appended (so the empty bitstring gives $0$). Then $\langle x, u, v \rangle$ is the
concatenation $\overline{\hat x} \, \overline{\hat u} \, \hat v$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4. Claim 4.4
describes each vertex of the configuration graph of the source, whose vertices are the
configurations reachable from $C^x_{\mathrm{start}}$, by $c S(n)$ bits, and gives an $O(S(n))$-size
CNF formula for its edge relation. The source does not prove the description by $c \max(S(n), 1)$
bits of all the configurations that use at most $S(n)$ work-tape cells, nor that the edge relation
is decided in space $O(S(n))$. -/
public theorem_wanted exists_bitEncoding_configGraph
    {k : ℕ} {State : Type*} [Finite State] (M : Turing.MultiTapeNTM k Bool State) :
    ∃ c : ℕ, ∀ (t S : ℕ → ℕ) (L : Set (List Bool)), NTMDecidesInTime M t L →
      NTMDecidesInSpace M S L → (∀ n, Nat.clog 2 n ≤ S n) →
      ∃ enc : (n : ℕ) → Vertex k Bool State n (S n) → Fin (c * max (S n) 1) → Bool,
        (∀ n, Function.Injective (enc n)) ∧
        (∀ x : List Bool,
          ENat.card (Vertex k Bool State x.length (S x.length)) ≤
            2 ^ (c * max (S x.length) 1)) ∧
        ∃ (kD : ℕ) (StateD : Type) (_ : Finite StateD)
          (D : Turing.MultiTapeTM kD Bool StateD) (a b : ℕ),
          ∀ (x : List Bool) (u v : Fin (c * max (S x.length) 1) → Bool),
            D.Computes (MetaMathlibExt.BitstringEncoding.bitEncode (x, List.ofFn u, List.ofFn v))
                [if ∃ C C', enc x.length C = u ∧ enc x.length C' = v ∧
                    (configGraph M S x).Adj C C' then true else false] ∧
              D.RunsInSpace
                (MetaMathlibExt.BitstringEncoding.bitEncode (x, List.ofFn u, List.ofFn v))
                (a * S x.length + b)

end Cslib.Complexity.ConfigurationGraph
