/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Game-theoretic witnessing for bounded sentences
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.CompletenessUncountable
public import Mathlib.ModelTheory.Complexity

/-!
# Game-theoretic witnessing for bounded sentences

A universal bounded theory `T`, closed under if-then-else, proves a bounded sentence
`∀ x, ∃ y₁ ≤ t₁ ∀ x₁ ≤ s₁ ⋯ ∃ yₖ ≤ tₖ ∀ xₖ ≤ sₖ ϕ` (with `ϕ` quantifier-free) exactly when the
truthifier has a universal winning strategy, computed by terms of the language, in the tree
exploration game of the sentence.

Conventions. Provability is natural deduction from the sentences of `T`
(`Cslib.Logic.FOL.Provable`). The bounded setting is given by a quantifier-free formula `le` in
two free variables, read as `≤`, and a constant `zero`, read as `0`; `y ≤ t` is `le` applied to
`y` and `t`. The variables of the prefix are bounded variables in Mathlib's de Bruijn levels:
the free variable `x` is the unique element of `Fin 1`, bounded variable `2 * i` is `yᵢ₊₁` and
bounded variable `2 * i + 1` is `xᵢ₊₁`.

In the tree exploration game, nodes are numbered: the root is node `0`, and move `i` of the
truthifier (counting from `0`) creates node `i + 1`. Moves of both players are recorded in one
history `h : ℕ → M`: `h (2 * i)` is the truthifier's element at move `i`, and `h (2 * i + 1)`
the falsifier's answer.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace Cslib.Logic.GameTheoreticWitnessingWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

variable {L : Language.{u, v}}

/-- The bounded formula `le(a, b)` with free variable `x` and `n` bounded variables, obtained by
substituting the terms `a` and `b` for the two free variables of the binary formula `le`, which
may be any formula (the game-theoretic witnessing theorem requires it to be
quantifier-free). -/
def leAt (le : L.Formula (Fin 2)) {n : ℕ} (a b : L.Term (Fin 1 ⊕ Fin n)) :
    L.BoundedFormula (Fin 1) n :=
  (le.subst ![a, b]).relabel id

/-- **Data of a bounded alternating formula with `k` rounds.** `bound (2 * i)` is the bound
`tᵢ₊₁(x, y₁, x₁, …, yᵢ, xᵢ)` of `yᵢ₊₁`, and `bound (2 * i + 1)` is the bound
`sᵢ₊₁(x, y₁, x₁, …, yᵢ₊₁)` of `xᵢ₊₁`; values at `n ≥ 2 * k` are not used. `matrix` is the
matrix `ϕ(x, y₁, x₁, …, yₖ, xₖ)`. The bounds guard an alternating prefix and the matrix may be
any formula; the game-theoretic witnessing theorem requires it to be quantifier-free. -/
structure BoundedAlternation (L : Language.{u, v}) (k : ℕ) where
  /-- The bound of the variable introduced at prefix depth `n`. -/
  bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)
  /-- The matrix, a formula in `x` and the `2 * k` prefix variables. -/
  matrix : L.BoundedFormula (Fin 1) (2 * k)

theorem prefixFrom_le (n r : ℕ) : n + 2 * (r + 1) ≤ n + 2 + 2 * r :=
  Nat.le_of_eq ((congrArg (n + ·) ((Nat.mul_succ 2 r).trans (Nat.add_comm _ _))).trans
    (Nat.add_assoc n 2 (2 * r)).symm)

/-- The prefix `∃ yᵢ ≤ tᵢ ∀ xᵢ ≤ sᵢ ⋯` of `r` rounds starting at depth `n`, applied to `θ`:
`∃ y ≤ t, ψ` is `∃ y, (y ≤ t ∧ ψ)` and `∀ x ≤ s, ψ` is `∀ x, (x ≤ s → ψ)`. -/
def prefixFrom (le : L.Formula (Fin 2)) (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) :
    (r n : ℕ) → L.BoundedFormula (Fin 1) (n + 2 * r) → L.BoundedFormula (Fin 1) n
  | 0, _, θ => θ
  | r + 1, n, θ =>
    ∃' (leAt le (Term.var (Sum.inr (Fin.last n)))
          ((bound n).relabel (Sum.map id Fin.castSucc)) ⊓
        ∀' (leAt le (Term.var (Sum.inr (Fin.last (n + 1))))
              ((bound (n + 1)).relabel (Sum.map id Fin.castSucc)) ⟹
            prefixFrom le bound r (n + 2) (θ.castLE (prefixFrom_le n r))))

/-- The formula
`φ(x) = ∃ y₁ ≤ t₁(x) ∀ x₁ ≤ s₁(x, y₁) ⋯ ∃ yₖ ≤ tₖ ∀ xₖ ≤ sₖ ϕ(x, x⃗, y⃗)`: an alternating prefix
of quantifiers guarded by `le` in front of the matrix `ϕ`, with `le` and `ϕ` arbitrary; it is a
bounded formula in the sense of bounded arithmetic when `le` is the order and `ϕ` is
quantifier-free, as the game-theoretic witnessing theorem requires. -/
def BoundedAlternation.toFormula {k : ℕ} (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) : L.Formula (Fin 1) :=
  prefixFrom le φ.bound k 0 (φ.matrix.castLE (Nat.le_of_eq (Nat.zero_add (2 * k)).symm))

/-- The sentence `∀ x, φ(x)`. -/
def BoundedAlternation.toSentence {k : ℕ} (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) : L.Sentence :=
  BoundedFormula.all (n := 0)
    (BoundedFormula.relabel (fun _ ↦ (Sum.inr 0 : Empty ⊕ Fin 1)) (φ.toFormula le) :
      L.BoundedFormula Empty 1)

/-- **Closure under if-then-else.** For every quantifier-free formula `ψ(x⃗)` and terms
`t₁(x⃗)`, `t₂(x⃗)` there is a term `t(x⃗)` with
`T ⊢ (t = t₁ ∧ ψ) ∨ (t = t₂ ∧ ¬ψ)`. -/
def ClosedUnderIfThenElse (T : L.Theory) : Prop :=
  ∀ (n : ℕ) (ψ : L.Formula (Fin n)), ψ.IsQF → ∀ t₁ t₂ : L.Term (Fin n),
    ∃ t : L.Term (Fin n), Provable (Formula.relabel Empty.elim '' T)
      (Formula.relabel Fin.val (((t.equal t₁) ⊓ ψ) ⊔ ((t.equal t₂) ⊓ ψ.not)))

/-- **`L`-quasi-strategy of the truthifier** `⟨p₁, r₁, …, p_ℓ, r_ℓ⟩` in the tree exploration
game. At move `i < length` the truthifier extends the existing node `parent i` by the new node
`i + 1`, playing the value of the term `move i` at `x = n₀` and the history of the `2 * i`
earlier moves of both players. The node choices are fixed in advance, independent of the board
and of the falsifier. -/
structure QuasiStrategy (L : Language.{u, v}) where
  /-- The number `ℓ` of moves. -/
  length : ℕ
  /-- The term computing the truthifier's element at move `i`. -/
  move : (i : Fin length) → L.Term (Fin 1 ⊕ Fin (2 * i))
  /-- The node extended at move `i`, one of the nodes `0, …, i` already present. -/
  parent : (i : Fin length) → Fin (i + 1)

namespace QuasiStrategy

variable (τ : QuasiStrategy L) {M : Type w} [L.Structure M]

/-- The history after `i` moves when the falsifier answers `answer j` at move `j`: for each
move `j < i`, index `2 * j` holds the truthifier's element, the value of its term at `x = n₀`
and the earlier history (or `n₀` when `j ≥ τ.length`), and index `2 * j + 1` holds `answer j`;
so when `i > τ.length` the later pairs are `(n₀, answer j)`, not played moves. Entries with index
`≥ 2 * i` are `n₀`. -/
def historyUpTo (n₀ : M) (answer : ℕ → M) (i : ℕ) : ℕ → M :=
  Nat.rec (motive := fun _ => ℕ → M) (fun _ ↦ n₀)
    (fun i h =>
      let m : M := if hi : i < τ.length then
          (τ.move ⟨i, hi⟩).realize (Sum.elim (fun _ ↦ n₀) fun j : Fin _ ↦ h j)
        else n₀
      Function.update (Function.update h (2 * i) m) (2 * i + 1) (answer i)) i

/-- The history of the whole play of `τ` against the answers `answer`: for each move
`i < τ.length`, index `2 * i` holds the value of the truthifier's term at `x = n₀` and the
earlier history, and index `2 * i + 1` holds `answer i`; every index `≥ 2 * τ.length` holds
`n₀`. -/
def history (n₀ : M) (answer : ℕ → M) : ℕ → M :=
  τ.historyUpTo n₀ answer τ.length

/-- The depth of node `j` in the game tree: `0` at the root `0` and at every index
`j > τ.length`, which is not a node, and otherwise one more than the depth of the node that the
move creating `j` extends. -/
def depth (j : ℕ) : ℕ :=
  if h0 : j = 0 then 0
  else if hj : j - 1 < τ.length then depth (τ.parent ⟨j - 1, hj⟩) + 1 else 0
decreasing_by
  exact Nat.lt_of_lt_of_le (τ.parent ⟨j - 1, hj⟩).isLt
    (Nat.le_of_eq (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)))

/-- The transcript of node `j` for the history `h`: entries `2 * e` and `2 * e + 1` are the
elements of the `e`-th edge on the path from the root, for `e < depth j`. Entries past the path,
and every entry for the root and for an index `j > τ.length`, which is not a node, are `n₀`. -/
def path (n₀ : M) (h : ℕ → M) (j : ℕ) : ℕ → M :=
  if h0 : j = 0 then fun _ ↦ n₀
  else if hj : j - 1 < τ.length then
      Function.update
        (Function.update (path n₀ h (τ.parent ⟨j - 1, hj⟩))
          (2 * τ.depth (τ.parent ⟨j - 1, hj⟩)) (h (2 * (j - 1))))
        (2 * τ.depth (τ.parent ⟨j - 1, hj⟩) + 1) (h (2 * (j - 1) + 1))
    else fun _ ↦ n₀
decreasing_by
  exact Nat.lt_of_lt_of_le (τ.parent ⟨j - 1, hj⟩).isLt
    (Nat.le_of_eq (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)))

/-- The truthifier's element at move `i` respects its bound `t` at the extended node. -/
def TruthifierValid {k : ℕ} (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (n₀ : M)
    (h : ℕ → M) (i : Fin τ.length) : Prop :=
  le.Realize ![h (2 * i), (φ.bound (2 * τ.depth (τ.parent i))).realize
    (Sum.elim (fun _ ↦ n₀) fun j : Fin _ ↦ τ.path n₀ h (i + 1) j)]

/-- The falsifier's answer at move `i` respects its bound `s` at the extended node. -/
def FalsifierValid {k : ℕ} (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (n₀ : M)
    (h : ℕ → M) (i : Fin τ.length) : Prop :=
  le.Realize ![h (2 * i + 1), (φ.bound (2 * τ.depth (τ.parent i) + 1)).realize
    (Sum.elim (fun _ ↦ n₀) fun j : Fin _ ↦ τ.path n₀ h (i + 1) j)]

/-- For the supplied history `h`, node `j` has depth `k` and the matrix `ϕ` holds on its
root-to-node transcript. When the history is legal (every element respects its bound) and `j`
is a node, this says that the transcript is a winning complete play of the evaluation game. -/
def IsWinningNode {k : ℕ} (φ : BoundedAlternation L k) (n₀ : M) (h : ℕ → M) (j : ℕ) : Prop :=
  τ.depth j = k ∧ φ.matrix.Realize (fun _ ↦ n₀) fun e ↦ τ.path n₀ h j e

/-- **`L`-strategy.** Every move extends a node of depth `< k`, and on every board `(M, n₀)`
with `M ⊨ T`, against every falsifier whose answers respect their bounds, every move of the
truthifier respects its bound. -/
def IsStrategy (T : L.Theory) {k : ℕ} (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) :
    Prop :=
  (∀ i, τ.depth (τ.parent i) < k) ∧
    ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (n₀ : M) (answer : ℕ → M),
      (∀ i, τ.FalsifierValid le φ n₀ (τ.history n₀ answer) i) →
        ∀ i, τ.TruthifierValid le φ n₀ (τ.history n₀ answer) i

/-- **Universal winning `L`-strategy** of length `τ.length`: an `L`-strategy such that on every
board `(M, n₀)` with `M ⊨ T`, against every falsifier whose answers respect their bounds (not
necessarily computed by terms), some node among the `τ.length + 1` nodes is winning. -/
def IsUniversalWinning (T : L.Theory) {k : ℕ} (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) : Prop :=
  τ.IsStrategy T le φ ∧
    ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (n₀ : M) (answer : ℕ → M),
      (∀ i, τ.FalsifierValid le φ n₀ (τ.history n₀ answer) i) →
        ∃ j ≤ τ.length, τ.IsWinningNode φ n₀ (τ.history n₀ answer) j

end QuasiStrategy

/-- **Game-theoretic witnessing theorem.** Let `T` be a universal theory over a vocabulary `L`:
every sentence of `T` is a universal closure of a quantifier-free formula. Let `le` be a
bounding predicate, any quantifier-free formula in two free variables (it need not be an
order), with a constant `0` such that `T ⊢ ∀ z, le(0, z)`. Let `T` be closed under
if-then-else, and let
`φ(x) = ∃ y₁ ≤ t₁(x) ∀ x₁ ≤ s₁(x, y₁) ⋯ ∃ yₖ ≤ tₖ ∀ xₖ ≤ sₖ ϕ(x, x⃗, y⃗)`,
with each `≤` read as `le` and `ϕ` quantifier-free. Then `T ⊢ ∀ x, φ(x)` if and only if the
truthifier has a universal winning `L`-strategy (of some finite length `ℓ`, i.e. `O(1)`) in
the tree exploration game of `φ(x)`.

This generalizes the source's statement, where `le` is the order `≤` of a bounded theory. The
source does not define "bounded theory" formally. The premise `T ⊢ ∀ z, le(0, z)` is the
property of `0` that its proof uses: in the reduction of the bounded tree exploration game to
the unbounded one (Appendix B.1), `0` is the move a player makes in place of an invalid one,
so `0` must be a valid move for both players on every board. In the source's application
`L` is `ℒ_UT^i`, which contains the constant `0` and a function symbol `≤` for the
characteristic function of the order; `≤` is the quantifier-free formula `≤(a, b) = 1`; `T` is
`UT_PV^i`, the theory of all universal `ℒ_UT^i`-sentences true in `ℕ`, which contains the sentence
`∀ z, ≤(0, z) = 1` and is universal and closed under if-then-else (the source's
theorem on the main properties of `UT_PV^i`).
Boards range over models of `T` in the universe of the completeness theorem for arbitrary
languages.

Source: J. Li and I. C. Oliveira, "Unprovability of Strong Complexity Lower Bounds in Bounded
Arithmetic", STOC 2023, DOI 10.1145/3564246.3585144, arXiv:2305.15235v1, Theorem 1.6
(restated as Theorem 3.1; proved via Herbrand's theorem in Appendix B.1). -/
public theorem_wanted game_theoretic_witnessing {L : Language.{u, v}} (T : L.Theory)
    (hT : ∀ σ ∈ T, σ.IsUniversal) (le : L.Formula (Fin 2)) (hle : le.IsQF)
    (zero : L.Constants)
    (hzero : Provable (Formula.relabel Empty.elim '' T)
      (le.subst ![(zero.term : L.Term ℕ), Term.var 0]))
    (hite : ClosedUnderIfThenElse T) {k : ℕ} (φ : BoundedAlternation L k)
    (hφ : φ.matrix.IsQF) :
    Provable (Formula.relabel Empty.elim '' T)
        (Formula.relabel (Empty.elim : Empty → ℕ) (φ.toSentence le)) ↔
      ∃ τ : QuasiStrategy L, τ.IsUniversalWinning T le φ

end Cslib.Logic.GameTheoreticWitnessingWanted
