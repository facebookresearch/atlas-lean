/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NashEquilibriumGuaranteedPayoffDefs
public import CSLibExt.Computability.Complexity.DecodedSearch
public import CSLibExt.Computability.Complexity.SearchProblems
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.GameTheory.ApproximateNash

/-!
# Search problems of Nash equilibria

Search relations on bitstrings for computing exact and approximate Nash equilibria of games given
explicitly with rational payoffs:

* `bimatrixNash p`: BIMATRIX, a Nash equilibrium of a two-player game, with answers of length at
  most `p` of the input length;
* `polyApproxBimatrixNash c p`: an additive `n^{-c}`-approximate Nash equilibrium of a positively
  normalized two-player game with `n` pure strategies per player, with answers of length at most
  `p` of the input length;
* `unaryApproxBimatrixNash p`: the same with the accuracy `1/(k + 1)` given in unary, by a
  bitstring of length `k`, with answers of length at most `p` of the input length;
* `approxNash r p`: r-NASH, an additive `1/A`-approximate Nash equilibrium of an `r`-player game
  in normal form, for an accuracy `A` given in binary, with answers of length at most `p` of the
  input length.

A rational number is a code `((a, b), q)` for `(a - b) / q`, as in
`MetaMathlibExt.Complexity.NPComplete.NashEquilibriumGuaranteedPayoff`, a mixed strategy is given
by the codes of its probabilities, and payoffs are listed by pure strategy profile. Games and
answers are coded by the canonical bitstring encodings of `MetaMathlibExt.BitstringEncoding`,
numbers in binary; a bitstring that does not decode to a valid instance has exactly one answer,
the empty bitstring (`Cslib.Complexity.decodedSearch`). Approximate equilibria are additive:
no player gains more than the accuracy by switching to a pure strategy.

## References

* [C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium* (§2.1, pp. 199–200; §3.1, p. 201)][daskalakis2009nash]
* [X. Chen, X. Deng and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria* (§1.4, p. 7; §2, pp. 10–12; §3.1, p. 14)][chen2007settling]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.GameTheory.NashSearch

open Convexity
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.NashEquilibriumGuaranteedPayoff
  (RatCode ratValue IsMatrix)
open MathlibExt.GameTheory (IsAdditiveApproxBimatrixNash IsAdditiveApproxNashCost)
open MathlibExt.GameTheory.LemkeHowsonWanted (IsBimatrixNash)
open Cslib.Complexity (decodedSearch)
open Cslib.SearchProblemsWanted (SearchRel)

/-! ### Rational codes of matrices and mixed strategies -/

/-- **Entries of a matrix code.** For a matrix given as a list $M$ of rows of rational codes,
triples $((a, b), q)$ of natural numbers, the value of its entry in row $i$ and column $j$: the
number $(a - b)/q$ if that entry is $((a, b), q)$, read as $0$ when $q = 0$, or $0$ if $M$ has
no such entry.

Source: derived here. -/
noncomputable def entryValue (M : List (List RatCode)) (i j : ℕ) : ℝ :=
  ratValue ((M.getD i []).getD j ((0, 0), 1))

/-- **Codes of mixed strategies.** A list $c$ of rational codes, triples $((a, b), q)$ of natural
numbers, is a code of the mixed strategy $x$ over the pure strategies $0, \dots, k - 1$ when $c$
has length $k$, every code $((a, b), q)$ in $c$ has a positive denominator $q$, and the
probability $x_i$ of every pure strategy $i$ is $(a - b)/q$, where $((a, b), q)$ is the entry
$c_i$ of $c$.

Source: derived here. -/
def IsStrategyCode {k : ℕ} (c : List RatCode) (x : StdSimplex ℝ (Fin k)) : Prop :=
  c.length = k ∧ (∀ q ∈ c, 0 < q.2) ∧ ∀ i : Fin k, x.weights i = ratValue (c.getD i ((0, 0), 1))

/-! ### Bimatrix games -/

/-- **Bimatrix game codes.** A bimatrix game code is a tuple $(m, n, A, B)$ of the number $m$ of
pure strategies (rows) of player 1, the number $n$ of pure strategies (columns) of player 2 and
the payoff matrices $A$ of player 1 and $B$ of player 2, each a list of rows of rational
codes, triples $((a, b), q)$ of natural numbers that stand for $(a - b)/q$.

Source: derived here, as codes of the bimatrix games, pairs of $m \times n$ payoff matrices, of
[X. Chen, X. Deng and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
Equilibria* (§2, p. 10)][chen2007settling]. -/
abbrev BimatrixCode := ℕ × ℕ × List (List RatCode) × List (List RatCode)

namespace BimatrixCode

/-- **Well-formed bimatrix game codes.** The code $(m, n, A, B)$ is well formed when $m \ge 1$,
$n \ge 1$, and $A$ and $B$ are $m \times n$ matrices of rational codes $((a, b), q)$, triples
of natural numbers, with positive denominators $q$.

Source: derived here. -/
def WellFormed (G : BimatrixCode) : Prop :=
  0 < G.1 ∧ 0 < G.2.1 ∧ IsMatrix G.1 G.2.1 G.2.2.1 ∧ IsMatrix G.1 G.2.1 G.2.2.2

/-- **Payoff matrix of player 1.** For the code $(m, n, A, B)$, the payoff of player 1 at the
pure profile $(i, j)$, with $i < m$ and $j < n$, is $(a - b)/q$ if the entry of $A$ in row $i$
and column $j$ is the rational code $((a, b), q)$, a triple of natural numbers, read as $0$ when
$q = 0$, and $0$ if $A$ has no such entry.

Source: derived here. -/
noncomputable def rowPayoff (G : BimatrixCode) (i : Fin G.1) (j : Fin G.2.1) : ℝ :=
  entryValue G.2.2.1 i j

/-- **Payoff matrix of player 2.** For the code $(m, n, A, B)$, the payoff of player 2 at the
pure profile $(i, j)$, with $i < m$ and $j < n$, is $(a - b)/q$ if the entry of $B$ in row $i$
and column $j$ is the rational code $((a, b), q)$, a triple of natural numbers, read as $0$ when
$q = 0$, and $0$ if $B$ has no such entry.

Source: derived here. -/
noncomputable def colPayoff (G : BimatrixCode) (i : Fin G.1) (j : Fin G.2.1) : ℝ :=
  entryValue G.2.2.2 i j

/-- **Positively normalized bimatrix game codes.** The code $(m, n, A, B)$ is positively
normalized when every entry $((a, b), q)$ of $A$ and of $B$, a rational code of natural numbers,
has $0 \le (a - b)/q \le 1$, where $(a - b)/q$ is read as $0$ when $q = 0$.

Source: [X. Chen, X. Deng and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
Equilibria* (§2, p. 11)][chen2007settling], for bimatrix games whose payoff matrices have all
their entries in $[0, 1]$; the codes are defined here. -/
def PositivelyNormalized (G : BimatrixCode) : Prop :=
  ∀ M ∈ [G.2.2.1, G.2.2.2], ∀ row ∈ M, ∀ q ∈ row, 0 ≤ ratValue q ∧ ratValue q ≤ 1

end BimatrixCode

/-- **BIMATRIX, with answers of bounded length.** For a polynomial $p$ with natural-number
coefficients, the search relation in which a bitstring $s$ that decodes to a well-formed
bimatrix game code $(m, n, A, B)$ has as answers exactly the encodings, of length at most
$p(|s|)$, of the pairs $(c_1, c_2)$ of a code $c_1$ of a mixed strategy $x$ of player 1 and a
code $c_2$ of a mixed strategy $y$ of player 2 such that $(x, y)$ is a Nash equilibrium of the
game with payoff matrices $A$ and $B$; every other bitstring has exactly the empty answer.

Source: [X. Chen, X. Deng and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
Equilibria* (§2, pp. 10–12)][chen2007settling], whose problem Bimatrix asks for a Nash
equilibrium of a rational bimatrix game, taken positively normalized and square without loss of
generality (p. 12), and whose search problems are polynomially balanced (§3.1, p. 14); the
general $m \times n$ games, the bound $p$ on answers and the encoding as bitstrings are defined
here. -/
noncomputable def bimatrixNash (p : Polynomial ℕ) : SearchRel :=
  decodedSearch BimatrixCode.WellFormed fun s G (c : List RatCode × List RatCode) =>
    (bitEncode c).length ≤ p.eval s.length ∧
      ∃ (x : StdSimplex ℝ (Fin G.1)) (y : StdSimplex ℝ (Fin G.2.1)),
        IsStrategyCode c.1 x ∧ IsStrategyCode c.2 y ∧ IsBimatrixNash G.rowPayoff G.colPayoff x y

/-- **Inverse-polynomial approximate BIMATRIX, with answers of bounded length.** For a real
number $c$ and a polynomial $p$ with natural-number coefficients, the search relation in which a
bitstring $s$ that decodes to a well-formed, positively normalized bimatrix game code
$(n, n, A, B)$ with square $n \times n$ matrices has as answers exactly the encodings, of length
at most $p(|s|)$, of the pairs of a code of a mixed strategy $x$ of player 1 and a code of a
mixed strategy $y$ of player 2 such that $(x, y)$ is an additive $n^{-c}$-approximate Nash
equilibrium of the game with payoff matrices $A$ and $B$: no player gains more than $n^{-c}$ by
switching to a pure strategy; every other bitstring has exactly the empty answer.

Source: [X. Chen, X. Deng and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
Equilibria* (§2, pp. 10–12)][chen2007settling]: Poly_c-Bimatrix, there for a positive constant
$c$, with approximate equilibria taken against mixed deviations; its search problems are
polynomially balanced (§3.1, p. 14), and the bound $p$ on answers is defined here. -/
noncomputable def polyApproxBimatrixNash (c : ℝ) (p : Polynomial ℕ) : SearchRel :=
  decodedSearch (fun G : BimatrixCode => G.WellFormed ∧ G.PositivelyNormalized ∧ G.1 = G.2.1)
    fun s G (w : List RatCode × List RatCode) => (bitEncode w).length ≤ p.eval s.length ∧
      ∃ (x : StdSimplex ℝ (Fin G.1)) (y : StdSimplex ℝ (Fin G.2.1)),
        IsStrategyCode w.1 x ∧ IsStrategyCode w.2 y ∧
          IsAdditiveApproxBimatrixNash ((G.1 : ℝ) ^ (-c)) G.rowPayoff G.colPayoff x y

/-- **Approximate BIMATRIX, with the accuracy in unary and answers of bounded length.** For a
polynomial $p$ with natural-number coefficients, the search relation in which a bitstring $s$
that decodes to a pair $(G, u)$ of a well-formed, positively normalized bimatrix game code
$G = (n, n, A, B)$ with square $n \times n$ matrices and a bitstring $u$ has as answers exactly
the encodings, of length at most $p(|s|)$, of the pairs of a code of a mixed strategy $x$ of
player 1 and a code of a mixed strategy $y$ of player 2 such that $(x, y)$ is an additive
$1/(|u| + 1)$-approximate Nash equilibrium of the game with payoff matrices $A$ and $B$: no
player gains more than $1/(|u| + 1)$ by switching to a pure strategy; every other bitstring has
exactly the empty answer.

Source: defined here, to encode a fully polynomial-time approximation scheme for Bimatrix, the
notion of [X. Chen, X. Deng and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
Equilibria* (Theorem 1.3 in §1.4, p. 7)][chen2007settling], with the accuracy in unary; the games
and the approximate equilibria are those of its §2, pp. 10–12, its search problems are
polynomially balanced (§3.1, p. 14), and the bound $p$ on answers is defined here. -/
noncomputable def unaryApproxBimatrixNash (p : Polynomial ℕ) : SearchRel :=
  decodedSearch (α := BimatrixCode × List Bool)
    (fun I => I.1.WellFormed ∧ I.1.PositivelyNormalized ∧ I.1.1 = I.1.2.1)
    fun s I (w : List RatCode × List RatCode) => (bitEncode w).length ≤ p.eval s.length ∧
      ∃ (x : StdSimplex ℝ (Fin I.1.1)) (y : StdSimplex ℝ (Fin I.1.2.1)),
        IsStrategyCode w.1 x ∧ IsStrategyCode w.2 y ∧
          IsAdditiveApproxBimatrixNash ((I.2.length : ℝ) + 1)⁻¹ I.1.rowPayoff I.1.colPayoff x y

/-! ### Games with `r` players -/

/-- **Game codes.** A game code is a pair $(n, u)$ of a list $n$ of numbers of pure strategies,
$n_i$ for player $i$, and a list $u$ of payoff tables, $u_i$ listing the payoffs of player $i$ at
the pure strategy profiles, in lexicographic order, as rational codes: triples $((a, b), q)$ of
natural numbers that stand for $(a - b)/q$.

Source: derived here. -/
abbrev GameCode := List ℕ × List (List RatCode)

namespace GameCode

/-- **Well-formed $r$-player game codes.** The code $(n, u)$ is a well-formed code of a game with
$r$ players when the lists $n$ and $u$ have length $r$, every entry of $n$ is at least $1$, and
every table in $u$ lists $n_0 n_1 \cdots n_{r-1}$ rational codes $((a, b), q)$, triples of natural
numbers, with positive denominators $q$.

Source: derived here. -/
def WellFormed (r : ℕ) (G : GameCode) : Prop :=
  G.1.length = r ∧ (∀ n ∈ G.1, 0 < n) ∧ G.2.length = r ∧
    ∀ t ∈ G.2, t.length = G.1.prod ∧ ∀ q ∈ t, 0 < q.2

/-- **Pure strategies of a player.** Player $i$ of the code $(n, u)$ has the pure strategies
$0, \dots, n_i - 1$, and none if the list $n$ has no entry $i$.

Source: derived here. -/
abbrev Strategy (G : GameCode) {r : ℕ} (i : Fin r) : Type :=
  Fin (G.1.getD i 0)

/-- **Lexicographic position of a pure profile.** In the code $(n, u)$, the pure profile $s$ of
the players $0, \dots, r - 1$ has the position
$(\cdots((s_0 n_1 + s_1) n_2 + s_2) \cdots) n_{r-1} + s_{r-1}$, where $n_i$ is the entry $i$ of
the list $n$.

Source: derived here. -/
def profileIndex (G : GameCode) {r : ℕ} (s : ∀ i : Fin r, G.Strategy i) : ℕ :=
  (List.ofFn fun i : Fin r => ((s i : ℕ), G.1.getD i 0)).foldl (fun a t => a * t.2 + t.1) 0

/-- **Payoffs of a game code.** In the code $(n, u)$, player $i$ receives at the pure profile $s$
the number $(a - b)/q$ if the entry of its table $u_i$ at the lexicographic position of $s$ is
the rational code $((a, b), q)$, a triple of natural numbers, read as $0$ when $q = 0$, and $0$
if there is no such entry.

Source: derived here. -/
noncomputable def payoff (G : GameCode) {r : ℕ} (i : Fin r) (s : ∀ j : Fin r, G.Strategy j) :
    ℝ :=
  ratValue ((G.2.getD i []).getD (G.profileIndex s) ((0, 0), 1))

end GameCode

/-- **Codes of mixed profiles.** A list $c$ is a code of the mixed profile $\sigma$ of the $r$
players of a game code when $c$ has length $r$ and, for every player $i$, its entry $c_i$ is a
code of the mixed strategy $\sigma_i$.

Source: derived here. -/
def IsProfileCode (G : GameCode) {r : ℕ} (c : List (List RatCode))
    (σ : ∀ i : Fin r, StdSimplex ℝ (G.Strategy i)) : Prop :=
  c.length = r ∧ ∀ i : Fin r, IsStrategyCode (c.getD i []) (σ i)

/-- **r-NASH, with answers of bounded length.** For a number $r$ of players and a polynomial $p$
with natural-number coefficients, the search relation in which a bitstring $s$ that decodes to a
pair $(G, A)$ of a well-formed $r$-player game code $G$ and a natural number $A \ge 1$, the
accuracy, has as answers exactly the encodings, of length at most $p(|s|)$, of the codes of
mixed profiles $\sigma$ of $G$ that are additive $1/A$-approximate Nash equilibria: no player $i$
gains more than $1/A$ in expected payoff by switching from $\sigma_i$ to a pure strategy; every
other bitstring has exactly the empty answer.

Source: [C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, *The Complexity of Computing a
Nash Equilibrium* (§3.1, p. 201)][daskalakis2009nash], whose r-Nash asks for approximately
well-supported $1/A$-Nash equilibria (§2.1, p. 199) of games with nonnegative payoffs; the paper
states that all its results also hold for the additive approximate equilibria used here (§2.1,
pp. 199–200); the payoffs of any sign, the bound $p$ on answers and the encoding as bitstrings
are defined here. -/
noncomputable def approxNash (r : ℕ) (p : Polynomial ℕ) : SearchRel :=
  decodedSearch (fun I : GameCode × ℕ => I.1.WellFormed r ∧ 1 ≤ I.2)
    fun s I (c : List (List RatCode)) => (bitEncode c).length ≤ p.eval s.length ∧
      ∃ σ : ∀ i : Fin r, StdSimplex ℝ (I.1.Strategy i), IsProfileCode I.1 c σ ∧
        IsAdditiveApproxNashCost (I.2 : ℝ)⁻¹ (fun i a => -I.1.payoff i a) σ

end Cslib.GameTheory.NashSearch
