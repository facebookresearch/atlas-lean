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

public import CSLibExt.Logics.FirstOrder.CompletenessUncountable
public import Mathlib.ModelTheory.Complexity

import Mathlib.Tactic.FinCases

/-!
# Game-theoretic witnessing for bounded sentences

For a universal theory closed under termwise conditionals, the game-theoretic witnessing
theorem equates provability of a bounded alternating sentence with existence of a finite
universal winning term strategy. The matrix and guard must be quantifier-free, and the
theory must prove that zero is legal for every bound. See Li and Oliveira, Theorem 1.6
and Appendix B.1.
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
of quantifiers guarded by `le` in front of the matrix `ϕ`. The definition allows arbitrary
`le` and `ϕ`. The witnessing theorem requires both formulas to be quantifier-free and a
provably legal zero for the guard, but it does not require `le` to satisfy order axioms. -/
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

private def legal {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (x : M) (n : ℕ) (h : ℕ → M) (a : M) : Prop :=
  le.Realize ![a, (bound n).realize (Sum.elim (fun _ ↦ x) fun j : Fin n ↦ h j)]

private def plays {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (x : M) (payoff : (ℕ → M) → Prop) :
    ℕ → ℕ → (ℕ → M) → Prop
  | 0, _, h => payoff h
  | r + 1, n, h =>
    ∃ y, legal le bound x n h y ∧
      ∀ a, legal le bound x (n + 1) (Function.update h n y) a →
        plays le bound x payoff r (n + 2) (Function.update (Function.update h n y) (n + 1) a)

private theorem restrict_update {M : Type w} (h : ℕ → M) (n : ℕ) (a : M) :
    (fun i : Fin (n + 1) ↦ Function.update h n a i) = Fin.snoc (fun i : Fin n ↦ h i) a := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · rw [Fin.snoc_castSucc, Function.update_of_ne (by exact Nat.ne_of_lt j.isLt)]
    rfl

private theorem leAt_realize {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    {n : ℕ} (a b : L.Term (Fin 1 ⊕ Fin n)) (x : Fin 1 → M) (xs : Fin n → M) :
    (leAt le a b).Realize x xs ↔
      le.Realize ![a.realize (Sum.elim x xs), b.realize (Sum.elim x xs)] := by
  rw [leAt, BoundedFormula.realize_relabel, Fin.castAdd_zero]
  rw [Formula.boundedFormula_realize_eq_realize, Formula.Realize, BoundedFormula.realize_subst]
  change le.Realize (fun i ↦ (![a, b] i).realize (Sum.elim x xs)) ↔ _
  have e : (fun i : Fin 2 ↦ (![a, b] i).realize (Sum.elim x xs)) =
      ![a.realize (Sum.elim x xs), b.realize (Sum.elim x xs)] := by
    funext i
    fin_cases i <;> rfl
  rw [e]

private theorem realize_guard {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (x : M) (h : ℕ → M) (n : ℕ) (a : M) :
    (leAt le (Term.var (Sum.inr (Fin.last n)))
      ((bound n).relabel (Sum.map id Fin.castSucc))).Realize (fun _ ↦ x)
        (Fin.snoc (fun j : Fin n ↦ h j) a) ↔ legal le bound x n h a := by
  rw [leAt_realize, legal, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_relabel]
  have he : (Sum.elim (fun _ : Fin 1 ↦ x) (Fin.snoc (fun j : Fin n ↦ h j) a) ∘
      Sum.map id Fin.castSucc) = Sum.elim (fun _ ↦ x) (fun j : Fin n ↦ h j) := by
    funext i
    cases i <;> simp
  rw [he]

private theorem realize_prefix {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (x : M) (r n : ℕ)
    (θ : L.BoundedFormula (Fin 1) (n + 2 * r)) (h : ℕ → M) :
    (prefixFrom le bound r n θ).Realize (fun _ ↦ x) (fun i ↦ h i) ↔
      plays le bound x (fun t ↦ θ.Realize (fun _ ↦ x) fun i ↦ t i) r n h := by
  induction r generalizing n h with
  | zero => rfl
  | succ r ih =>
    rw [prefixFrom, plays, BoundedFormula.realize_ex]
    apply exists_congr
    intro y
    rw [BoundedFormula.realize_inf, realize_guard, BoundedFormula.realize_all]
    refine and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_
    rw [BoundedFormula.realize_imp, ← restrict_update h n y, realize_guard,
      ← restrict_update (Function.update h n y) (n + 1) a, ih]
    have he : n + 2 * (r + 1) = n + 2 + 2 * r := by omega
    have hpay : (fun t : ℕ → M ↦ (θ.castLE (prefixFrom_le n r)).Realize (fun _ ↦ x)
        fun i ↦ t i) = fun t ↦ θ.Realize (fun _ ↦ x) fun i ↦ t i := by
      funext t
      rw [BoundedFormula.realize_castLE_of_eq he]
      rfl
    rw [hpay]

private def matrixHolds {M : Type w} [L.Structure M] {k : ℕ}
    (φ : BoundedAlternation L k) (x : M) (h : ℕ → M) : Prop :=
  φ.matrix.Realize (fun _ ↦ x) fun i ↦ h i

private theorem realize_sentence {M : Type w} [L.Structure M] {k : ℕ}
    (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) :
    M ⊨ φ.toSentence le ↔
      ∀ x : M, plays le φ.bound x (matrixHolds φ x) k 0 (fun _ ↦ x) := by
  rw [BoundedAlternation.toSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
  apply forall_congr'
  intro x
  have hv : Fin.snoc (default : Fin 0 → M) x = fun _ : Fin 1 ↦ x := by
    funext i
    fin_cases i
    exact Fin.snoc_last _ _
  have hi : (fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1)) = Sum.inr := by
    funext i
    rw [Fin.fin_one_eq_zero i]
  rw [hv, hi, Formula.realize_relabel_sumInr]
  rw [Formula.Realize, BoundedAlternation.toFormula]
  have he : (default : Fin 0 → M) = fun _ ↦ x := Subsingleton.elim _ _
  rw [he]
  have hp : (fun t : ℕ → M ↦
      (φ.matrix.castLE (Nat.le_of_eq (Nat.zero_add (2 * k)).symm)).Realize
        (fun _ ↦ x) fun i ↦ t i) = matrixHolds φ x := by
    funext t
    rw [BoundedFormula.realize_castLE_of_eq ((Nat.zero_add (2 * k)).symm)]
    rfl
  have hr := realize_prefix le φ.bound x k 0
    (φ.matrix.castLE (Nat.le_of_eq (Nat.zero_add (2 * k)).symm)) (fun _ ↦ x)
  rw [hp] at hr
  exact hr

private theorem zero_legal {T : L.Theory} {le : L.Formula (Fin 2)} {zero : L.Constants}
    (hzero : Provable (Formula.relabel Empty.elim '' T)
      (le.subst ![(zero.term : L.Term ℕ), Term.var 0]))
    {M : Type w} [L.Structure M] [M ⊨ T] (b : M) :
    le.Realize ![(zero : M), b] := by
  let : Nonempty M := ⟨b⟩
  have h := hzero.models.realize_formula M (v := fun _ ↦ b)
  rw [Formula.Realize, BoundedFormula.realize_subst, Formula.boundedFormula_realize_eq_realize] at h
  convert h using 1
  funext i
  fin_cases i <;> simp

private theorem clamp_term {T : L.Theory} {le : L.Formula (Fin 2)} (hle : le.IsQF)
    (zero : L.Constants) (hite : ClosedUnderIfThenElse T) :
    ∃ c : L.Term (Fin 2), ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (a b : M),
      (le.Realize ![a, b] → c.realize ![a, b] = a) ∧
      (¬ le.Realize ![a, b] → c.realize ![a, b] = (zero : M)) := by
  obtain ⟨c, hc⟩ := hite 2 le hle (Term.var 0) zero.term
  refine ⟨c, fun M _ _ a b ↦ ?_⟩
  let : Nonempty M := ⟨a⟩
  have h := hc.models.realize_formula M (v := fun n ↦ ![a, b] (if hn : n < 2 then ⟨n, hn⟩ else 0))
  rw [Formula.realize_relabel] at h
  have he : (fun n ↦ ![a, b] (if hn : n < 2 then ⟨n, hn⟩ else 0)) ∘
      (Fin.val : Fin 2 → ℕ) = ![a, b] := by
    funext i
    exact congrArg ![a, b] (dite_eq_left i.isLt)
  rw [he] at h
  simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
    Formula.realize_not, Term.realize_var, Matrix.cons_val_zero, Term.realize_constants] at h
  rcases h with ⟨ha, hp⟩ | ⟨hz, hp⟩
  · exact ⟨fun _ ↦ ha, fun hn ↦ (hn hp).elim⟩
  · exact ⟨fun hn ↦ (hp hn).elim, fun _ ↦ hz⟩

private theorem depth_succ (τ : QuasiStrategy L) (i : Fin τ.length) :
    τ.depth (i.val + 1) = τ.depth (τ.parent i) + 1 := by
  rw [QuasiStrategy.depth]
  simp [i.isLt]

private theorem path_succ {M : Type w} [L.Structure M] (τ : QuasiStrategy L) (x : M)
    (h : ℕ → M) (i : Fin τ.length) :
    τ.path x h (i.val + 1) =
      Function.update (Function.update (τ.path x h (τ.parent i))
        (2 * τ.depth (τ.parent i)) (h (2 * i))) (2 * τ.depth (τ.parent i) + 1) (h (2 * i + 1)) := by
  rw [QuasiStrategy.path]
  simp [i.isLt]

private theorem history_stable {M : Type w} [L.Structure M] (τ : QuasiStrategy L) (x : M)
    (a : ℕ → M) {i j t : ℕ} (hij : i ≤ j) (ht : t < 2 * i) :
    τ.historyUpTo x a j t = τ.historyUpTo x a i t := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    change Function.update (Function.update (τ.historyUpTo x a j) (2 * j) _)
      (2 * j + 1) (a j) t = _
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), ih]

private theorem history_move {M : Type w} [L.Structure M] (τ : QuasiStrategy L) (x : M)
    (a : ℕ → M) (i : Fin τ.length) :
    τ.historyUpTo x a (i.val + 1) (2 * i) =
      (τ.move i).realize (Sum.elim (fun _ ↦ x) fun j : Fin (2 * i) ↦
        τ.historyUpTo x a i j) := by
  rw [QuasiStrategy.historyUpTo]
  simp [i.isLt, QuasiStrategy.historyUpTo]

private theorem history_reply {M : Type w} [L.Structure M] (τ : QuasiStrategy L) (x : M)
    (a : ℕ → M) (i : Fin τ.length) :
    τ.historyUpTo x a (i.val + 1) (2 * i + 1) = a i := by
  rw [QuasiStrategy.historyUpTo]
  simp

private theorem path_congr {M : Type w} [L.Structure M] (τ : QuasiStrategy L) (x : M)
    {h g : ℕ → M} (j : ℕ) (hj : j ≤ τ.length) (he : ∀ t < 2 * j, h t = g t) :
    τ.path x h j = τ.path x g j := by
  cases j with
  | zero => simp [QuasiStrategy.path]
  | succ i =>
    let ii : Fin τ.length := ⟨i, by omega⟩
    change τ.path x h (ii.val + 1) = τ.path x g (ii.val + 1)
    rw [path_succ, path_succ, he (2 * i) (by omega), he (2 * i + 1) (by omega)]
    have hp : (τ.parent ii).val < i + 1 := (τ.parent ii).isLt
    rw [path_congr τ x (τ.parent ii) (by omega) (fun t ht ↦ he t (by omega))]
termination_by j

private theorem truthifier_legal {M : Type w} [L.Structure M] (τ : QuasiStrategy L)
    {k : ℕ} (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (x : M) (h : ℕ → M)
    (i : Fin τ.length) :
    τ.TruthifierValid le φ x h i ↔
      legal le φ.bound x (2 * τ.depth (τ.parent i)) (τ.path x h (τ.parent i)) (h (2 * i)) := by
  rw [QuasiStrategy.TruthifierValid, legal, path_succ]
  have he : (fun j : Fin (2 * τ.depth (τ.parent i)) ↦
      Function.update (Function.update (τ.path x h (τ.parent i)) (2 * τ.depth (τ.parent i))
        (h (2 * i))) (2 * τ.depth (τ.parent i) + 1) (h (2 * i + 1)) j) =
      (fun j : Fin (2 * τ.depth (τ.parent i)) ↦ τ.path x h (τ.parent i) j) := by
    funext j
    rw [Function.update_of_ne (by have := j.isLt; omega),
      Function.update_of_ne (Nat.ne_of_lt j.isLt)]
  rw [he]

private theorem falsifier_legal {M : Type w} [L.Structure M] (τ : QuasiStrategy L)
    {k : ℕ} (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (x : M) (h : ℕ → M)
    (i : Fin τ.length) :
    τ.FalsifierValid le φ x h i ↔
      legal le φ.bound x (2 * τ.depth (τ.parent i) + 1)
        (Function.update (τ.path x h (τ.parent i)) (2 * τ.depth (τ.parent i)) (h (2 * i)))
        (h (2 * i + 1)) := by
  rw [QuasiStrategy.FalsifierValid, legal, path_succ]
  have he : (fun j : Fin (2 * τ.depth (τ.parent i) + 1) ↦
      Function.update (Function.update (τ.path x h (τ.parent i)) (2 * τ.depth (τ.parent i))
        (h (2 * i))) (2 * τ.depth (τ.parent i) + 1) (h (2 * i + 1)) j) =
      (fun j : Fin (2 * τ.depth (τ.parent i) + 1) ↦
        Function.update (τ.path x h (τ.parent i)) (2 * τ.depth (τ.parent i)) (h (2 * i)) j) := by
    funext j
    rw [Function.update_of_ne (Nat.ne_of_lt j.isLt)]
  rw [he]

private theorem history_congr_answers {M : Type w} [L.Structure M] (τ : QuasiStrategy L) (x : M)
    (a b : ℕ → M) (i : ℕ) (h : ∀ j < i, a j = b j) :
    τ.historyUpTo x a i = τ.historyUpTo x b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let step (g : ℕ → M) (b : M) :=
      Function.update (Function.update g (2 * i)
        (if hi : i < τ.length then
          (τ.move ⟨i, hi⟩).realize (Sum.elim (fun _ ↦ x) fun j : Fin (2 * i) ↦ g j)
        else x)) (2 * i + 1) b
    change step (τ.historyUpTo x a i) (a i) = step (τ.historyUpTo x b i) (b i)
    rw [ih (fun j hj ↦ h j (by omega)), h i (Nat.lt_succ_self i)]

private def answersFrom {M : Type w} [L.Structure M] (τ : QuasiStrategy L) (x : M)
    (pick : Fin τ.length → (ℕ → M) → M) (i : ℕ) : M :=
  if hi : i < τ.length then
    pick ⟨i, hi⟩ (τ.historyUpTo x (fun j ↦ if j < i then answersFrom τ x pick j else x) i)
  else x
termination_by i

private theorem answersFrom_eq {M : Type w} [L.Structure M] (τ : QuasiStrategy L) (x : M)
    (pick : Fin τ.length → (ℕ → M) → M) (i : Fin τ.length) :
    answersFrom τ x pick i = pick i (τ.historyUpTo x (answersFrom τ x pick) i) := by
  rw [answersFrom, dite_eq_left i.isLt]
  rw [history_congr_answers τ x _ (answersFrom τ x pick) i (fun j hj ↦ ite_eq_left hj)]

-- If the bounded sentence fails, choose a legal falsifier reply that preserves failure
-- at each node reached by a legal truthifier move.
private theorem realize_of_winning {T : L.Theory} {le : L.Formula (Fin 2)} {zero : L.Constants}
    (hzero : Provable (Formula.relabel Empty.elim '' T)
      (le.subst ![(zero.term : L.Term ℕ), Term.var 0]))
    {k : ℕ} {φ : BoundedAlternation L k} {τ : QuasiStrategy L}
    (hτ : τ.IsUniversalWinning T le φ) (M : Type (max u v)) [L.Structure M] [M ⊨ T] :
    M ⊨ φ.toSentence le := by
  classical
  rw [realize_sentence]
  intro x
  by_contra hroot
  let lose := fun (i : Fin τ.length) (h : ℕ → M) (y a : M) ↦
    let d := τ.depth (τ.parent i)
    let p := τ.path x h (τ.parent i)
    let q := Function.update p (2 * d) y
    legal le φ.bound x (2 * d + 1) q a ∧
      (legal le φ.bound x (2 * d) p y →
        ¬ plays le φ.bound x (matrixHolds φ x) (k - (d + 1)) (2 * d + 2)
          (Function.update q (2 * d + 1) a))
  let pick := fun (i : Fin τ.length) (h : ℕ → M) ↦
    let y := (τ.move i).realize (Sum.elim (fun _ ↦ x) fun j : Fin (2 * i) ↦ h j)
    if ha : ∃ a, lose i h y a then Classical.choose ha else (zero : M)
  let answer := answersFrom τ x pick
  let h := τ.history x answer
  have hmove (i : Fin τ.length) : h (2 * i) =
      (τ.move i).realize (Sum.elim (fun _ ↦ x) fun j : Fin (2 * i) ↦
        τ.historyUpTo x answer i j) :=
    (history_stable τ x answer i.isLt (by omega)).trans (history_move τ x answer i)
  have hreply (i : Fin τ.length) : h (2 * i + 1) =
      pick i (τ.historyUpTo x answer i) :=
    (history_stable τ x answer i.isLt (by omega)).trans
      ((history_reply τ x answer i).trans (answersFrom_eq τ x pick i))
  have hpath (i : Fin τ.length) :
      τ.path x (τ.historyUpTo x answer i) (τ.parent i) = τ.path x h (τ.parent i) := by
    have hp : (τ.parent i).val ≤ i := Nat.lt_succ_iff.mp (τ.parent i).isLt
    exact path_congr τ x (τ.parent i) (hp.trans i.isLt.le)
      (fun t ht ↦ (history_stable τ x answer i.isLt.le (by omega)).symm)
  have hpick (i : Fin τ.length) :
      h (2 * i + 1) =
        if ha : ∃ a, lose i h (h (2 * i)) a then Classical.choose ha else (zero : M) := by
    rw [hreply]
    dsimp only [pick]
    rw [← hmove]
    have he (a : M) : lose i (τ.historyUpTo x answer i) (h (2 * i)) a =
        lose i h (h (2 * i)) a := by simp only [lose, hpath]
    rw [funext he]
  have hf (i : Fin τ.length) : τ.FalsifierValid le φ x h i := by
    rw [falsifier_legal]
    rw [hpick]
    split
    · rename_i ha
      exact (Classical.choose_spec ha).1
    · exact zero_legal hzero _
  have ht := hτ.1.2 M x answer hf
  have hn (j : ℕ) (hj : j ≤ τ.length) :
      ¬ plays le φ.bound x (matrixHolds φ x) (k - τ.depth j) (2 * τ.depth j) (τ.path x h j) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => simpa [QuasiStrategy.depth, QuasiStrategy.path] using hroot
      | succ j =>
        let i : Fin τ.length := ⟨j, by omega⟩
        have hp : (τ.parent i).val < j + 1 := (τ.parent i).isLt
        have hparent := ih (τ.parent i) hp (by omega)
        have hd := hτ.1.1 i
        have hr : k - τ.depth (τ.parent i) = k - (τ.depth (τ.parent i) + 1) + 1 := by omega
        rw [hr, plays] at hparent
        have hy := (truthifier_legal τ le φ x h i).mp (ht i)
        have ha : ∃ a, lose i h (h (2 * i)) a := by
          have hnall := (not_and.mp (not_exists.mp hparent (h (2 * i)))) hy
          have hex := not_forall.mp hnall
          obtain ⟨a, ha⟩ := hex
          exact ⟨a, (not_imp.mp ha).1, fun _ ↦ (not_imp.mp ha).2⟩
        have hlose : lose i h (h (2 * i)) (h (2 * i + 1)) := by
          rw [hpick, dite_eq_left ha]
          exact Classical.choose_spec ha
        change ¬ plays le φ.bound x (matrixHolds φ x) (k - τ.depth (i.val + 1))
          (2 * τ.depth (i.val + 1)) (τ.path x h (i.val + 1))
        rw [depth_succ, path_succ, Nat.mul_succ]
        exact hlose.2 hy
  obtain ⟨j, hj, hd, hm⟩ := hτ.2 M x answer hf
  have hno := hn j hj
  rw [hd, Nat.sub_self, plays] at hno
  exact hno hm

-- The variable for a reply is indexed by the entire syntactic request for that reply.
mutual
  private inductive GameTerm (L : Language.{u, v}) (k : ℕ) : Type u
    | input
    | func {n : ℕ} (f : L.Functions n) (ts : Fin n → GameTerm L k)
    | reply {d : ℕ} (node : GameNode L k (d + 1))
  private inductive GameNode (L : Language.{u, v}) (k : ℕ) : ℕ → Type u
    | root : GameNode L k 0
    | step {d : ℕ} (parent : GameNode L k d) (hd : d < k) (raw : GameTerm L k) :
        GameNode L k (d + 1)
end

private abbrev Request (L : Language.{u, v}) (k : ℕ) := Σ d, GameNode L k (d + 1)

private abbrev PlayVar (L : Language.{u, v}) (k : ℕ) := Option (Request L k)

private def GameTerm.term {k : ℕ} : GameTerm L k → L.Term (PlayVar L k)
  | .input => .var none
  | .func f ts => .func f (fun i ↦ (ts i).term)
  | .reply (d := d) j => .var (some ⟨d, j⟩)

mutual
  private def GameTerm.rank {k : ℕ} : GameTerm L k → ℕ
    | .input => 0
    | .func (n := n) _ ts => Finset.univ.sup (fun i : Fin n ↦ (ts i).rank)
    | .reply j => j.rank
  private def GameNode.rank {k d : ℕ} : GameNode L k d → ℕ
    | .root => 0
    | .step p _ t => max p.rank t.rank + 1
end

private noncomputable def GameTerm.refs {k : ℕ} : GameTerm L k → Finset (Request L k)
  | .input => ∅
  | .func (n := n) _ ts => by
    classical
    exact Finset.univ.biUnion (fun i : Fin n ↦ (ts i).refs)
  | .reply (d := d) j => {⟨d, j⟩}

private noncomputable def GameNode.ref {k d : ℕ} : GameNode L k d → Finset (Request L k)
  | .root => ∅
  | .step (d := n) p hd t => {⟨n, .step p hd t⟩}

private noncomputable def Request.deps {k : ℕ} : Request L k → Finset (Request L k)
  | ⟨_, .step p _ t⟩ => by
    classical
    exact p.ref ∪ t.refs

private theorem GameTerm.rank_ref_le {k : ℕ} (t : GameTerm L k) {q : Request L k}
    (hq : q ∈ t.refs) : q.2.rank ≤ t.rank := by
  classical
  cases t with
  | input => simp [GameTerm.refs] at hq
  | func f ts =>
    rw [GameTerm.refs] at hq
    obtain ⟨i, _, hm⟩ := Finset.mem_biUnion.mp hq
    rw [GameTerm.rank]
    exact ((ts i).rank_ref_le hm).trans
      (Finset.le_sup (f := fun j ↦ (ts j).rank) (Finset.mem_univ i))
  | reply j =>
    simp only [GameTerm.refs, Finset.mem_singleton] at hq
    subst q
    rfl

private theorem Request.rank_lt {k : ℕ} {r q : Request L k} (hq : q ∈ r.deps) :
    q.2.rank < r.2.rank := by
  classical
  obtain ⟨_, r⟩ := r
  cases r with
  | step p hd t =>
    rw [Request.deps, Finset.mem_union] at hq
    rw [GameNode.rank]
    rcases hq with h | h
    · cases p with
      | root => simp [GameNode.ref] at h
      | step p hd t =>
        simp only [GameNode.ref, Finset.mem_singleton] at h
        subst q
        exact Nat.lt_succ_of_le (le_max_left _ _)
    · exact Nat.lt_succ_of_le ((t.rank_ref_le h).trans (le_max_right _ _))

private theorem closed_cover {k : ℕ} (s : Finset (Request L k)) :
    ∃ U : Finset (Request L k), s ⊆ U ∧ ∀ r ∈ U, r.deps ⊆ U := by
  classical
  have cover (r : Request L k) : ∃ U : Finset (Request L k), r ∈ U ∧
      ∀ q ∈ U, q.deps ⊆ U := by
    induction r using (measure (fun r : Request L k ↦ r.2.rank)).wf.induction with
    | h r ih =>
      have H : ∀ q : r.deps, ∃ U : Finset (Request L k), q.val ∈ U ∧
          ∀ b ∈ U, b.deps ⊆ U := fun q ↦ ih q (Request.rank_lt q.property)
      choose U hU hclosed using H
      refine ⟨insert r (r.deps.attach.biUnion U), Finset.mem_insert_self _ _, ?_⟩
      intro b hb c hc
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨⟨c, hc⟩, Finset.mem_attach _ _, hU ⟨c, hc⟩⟩)
      · obtain ⟨q, hq, hb⟩ := Finset.mem_biUnion.mp hb
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q, hq, hclosed q b hb hc⟩)
  choose U hU hclosed using cover
  refine ⟨s.biUnion U, fun r hr ↦ Finset.mem_biUnion.mpr ⟨r, hr, hU r⟩, ?_⟩
  intro r hr q hq
  obtain ⟨b, hb, hr⟩ := Finset.mem_biUnion.mp hr
  exact Finset.mem_biUnion.mpr ⟨b, hb, hclosed b r hr hq⟩

private theorem GameTerm.realize_congr {k : ℕ} {M : Type w} [L.Structure M] (t : GameTerm L k)
    {a b : PlayVar L k → M} (h0 : a none = b none)
    (h : ∀ q ∈ t.refs, a (some q) = b (some q)) :
    t.term.realize a = t.term.realize b := by
  classical
  cases t with
  | input => exact h0
  | func f ts =>
    simp only [GameTerm.term, Term.realize_func]
    congr 1
    funext i
    exact (ts i).realize_congr h0 (fun q hq ↦ h q (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, hq⟩))
  | reply j => exact h _ (Finset.mem_singleton_self _)

private def boundedTerm {α : Type w} (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n))
    (x : L.Term α) (n : ℕ) (h : ℕ → L.Term α) : L.Term α :=
  (bound n).subst (Sum.elim (fun _ ↦ x) fun j : Fin n ↦ h j)

private theorem realize_boundedTerm {α : Type w} {M : Type*} [L.Structure M]
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (x : L.Term α) (n : ℕ) (h : ℕ → L.Term α)
    (a : α → M) :
    (boundedTerm bound x n h).realize a =
      (bound n).realize (Sum.elim (fun _ ↦ x.realize a) fun j : Fin n ↦ (h j).realize a) := by
  rw [boundedTerm, Term.realize_subst]
  congr 1
  funext j
  cases j <;> rfl

private def clampedMove {α : Type w} (c : L.Term (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (x : L.Term α) (d : ℕ)
    (h : ℕ → L.Term α) (raw : L.Term α) : L.Term α :=
  c.subst ![raw, boundedTerm bound x (2 * d) h]

private theorem realize_clampedMove {α : Type w} {M : Type*} [L.Structure M]
    (c : L.Term (Fin 2)) (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n))
    (x : L.Term α) (d : ℕ) (h : ℕ → L.Term α) (raw : L.Term α) (a : α → M) :
    (clampedMove c bound x d h raw).realize a =
      c.realize ![raw.realize a, (bound (2 * d)).realize
        (Sum.elim (fun _ ↦ x.realize a) fun j : Fin (2 * d) ↦ (h j).realize a)] := by
  rw [clampedMove, Term.realize_subst]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact realize_boundedTerm bound x _ h a

private def GameNode.trace {k d : ℕ} (c : L.Term (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) :
    GameNode L k d → ℕ → L.Term (PlayVar L k)
  | .root => fun _ ↦ .var none
  | .step (d := n) p hd t =>
    let h := p.trace c bound
    Function.update (Function.update h (2 * n) (clampedMove c bound (.var none) n h t.term))
      (2 * n + 1) (.var (some ⟨n, .step p hd t⟩))

private theorem realize_update {α : Type w} {M : Type*} [L.Structure M]
    (h : ℕ → L.Term α) (n : ℕ) (t : L.Term α) (a : α → M) :
    (fun j ↦ (Function.update h n t j).realize a) =
      Function.update (fun j ↦ (h j).realize a) n (t.realize a) := by
  funext j
  by_cases hj : j = n
  · subst j
    simp
  · simp [Function.update_of_ne hj]

private def Request.condition {k : ℕ} (c : L.Term (Fin 2)) (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) (r : Request L k) : L.Formula (PlayVar L k) :=
  let h := r.2.trace c φ.bound
  let good := le.subst ![.var (some r), boundedTerm φ.bound (.var none) (2 * r.1 + 1) h]
  let win := φ.matrix.toFormula.subst (Sum.elim (fun _ ↦ .var none)
    fun j : Fin (2 * k) ↦ h j)
  good ⊓ if r.1 + 1 = k then win.not else ⊤

private theorem Request.realize_condition {k : ℕ} {M : Type w} [L.Structure M]
    (c : L.Term (Fin 2)) (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k)
    (r : Request L k) (a : PlayVar L k → M) :
    (r.condition c le φ).Realize a ↔
      legal le φ.bound (a none) (2 * r.1 + 1) (fun j ↦ (r.2.trace c φ.bound j).realize a)
        (a (some r)) ∧
      (r.1 + 1 = k → ¬ matrixHolds φ (a none) (fun j ↦ (r.2.trace c φ.bound j).realize a)) := by
  rw [Request.condition, Formula.realize_inf]
  apply and_congr
  · rw [Formula.Realize, BoundedFormula.realize_subst, Formula.boundedFormula_realize_eq_realize,
      legal]
    rw [iff_iff_eq]
    apply congrArg le.Realize
    funext i
    fin_cases i
    · rfl
    · exact realize_boundedTerm φ.bound (.var none) _ _ a
  · split_ifs with h
    · rw [Formula.realize_not]
      simp only [h, forall_const]
      apply not_congr
      rw [Formula.Realize, BoundedFormula.realize_subst, Formula.boundedFormula_realize_eq_realize,
        BoundedFormula.realize_toFormula, matrixHolds]
      rfl
    · simp [h]

private theorem legal_update_self {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (x : M) (n : ℕ) (h : ℕ → M) (a b : M) :
    legal le bound x n (Function.update h n a) b ↔ legal le bound x n h b := by
  unfold legal
  have he : (fun j : Fin n ↦ Function.update h n a j) = fun j : Fin n ↦ h j := by
    funext j
    exact Function.update_of_ne (Nat.ne_of_lt j.isLt) ..
  rw [he]

private theorem legal_embedding {M N : Type*} [L.Structure M] [L.Structure N] (f : M ↪[L] N)
    {le : L.Formula (Fin 2)} (hle : le.IsQF)
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (x : M) (n : ℕ) (h : ℕ → M) (y : M) :
    legal le bound (f x) n (f ∘ h) (f y) ↔ legal le bound x n h y := by
  unfold legal
  have he : (Sum.elim (fun _ : Fin 1 ↦ f x) (fun j : Fin n ↦ f (h j))) =
      f ∘ Sum.elim (fun _ : Fin 1 ↦ x) (fun j : Fin n ↦ h j) := by
    funext i
    cases i <;> rfl
  change le.Realize ![f y, (bound n).realize (Sum.elim (fun _ ↦ f x)
    fun j : Fin n ↦ f (h j))] ↔ _
  rw [he, HomClass.realize_term f]
  have hv : ![f y, f ((bound n).realize (Sum.elim (fun _ ↦ x) fun j : Fin n ↦ h j))] =
      f ∘ ![y, (bound n).realize (Sum.elim (fun _ ↦ x) fun j : Fin n ↦ h j)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, Formula.Realize, Formula.Realize,
    ← Subsingleton.elim (f ∘ (default : Fin 0 → M)) default]
  exact hle.realize_embedding f

private theorem matrix_embedding {M N : Type*} [L.Structure M] [L.Structure N] (f : M ↪[L] N)
    {k : ℕ} {φ : BoundedAlternation L k} (hφ : φ.matrix.IsQF) (x : M) (h : ℕ → M) :
    matrixHolds φ (f x) (f ∘ h) ↔ matrixHolds φ x h :=
  hφ.realize_embedding f

private def generated {k : ℕ} {M : Type w} [L.Structure M] (a : PlayVar L k → M) :
    L.Substructure M where
  carrier := Set.range fun t : GameTerm L k ↦ t.term.realize a
  fun_mem := by
    intro n f ys hys
    choose ts ht using hys
    exact ⟨.func f ts, by simp only [GameTerm.term, Term.realize_func, ht]⟩

private def generatedAssignment {k : ℕ} {M : Type w} [L.Structure M] (a : PlayVar L k → M) :
    PlayVar L k → generated a
  | none => ⟨a none, ⟨.input, rfl⟩⟩
  | some ⟨d, r⟩ => ⟨a (some ⟨d, r⟩), ⟨.reply r, rfl⟩⟩

private theorem generatedAssignment_coe {k : ℕ} {M : Type w} [L.Structure M]
    (a : PlayVar L k → M) :
    (generated a).subtype ∘ generatedAssignment a = a := by
  funext i
  cases i with
  | none => rfl
  | some i => cases i; rfl

-- A model of the entire diagram would give a counterplay inside the substructure
-- generated by the input and the named replies.
private theorem no_losing_diagram {T : L.Theory} {k : ℕ} (hk : 0 < k)
    (hT : ∀ σ ∈ T, σ.IsUniversal) {le : L.Formula (Fin 2)} (hle : le.IsQF)
    (φ : BoundedAlternation L k) (hφ : φ.matrix.IsQF) (zero : L.Constants) (c : L.Term (Fin 2))
    (hc : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (a b : M),
      (le.Realize ![a, b] → c.realize ![a, b] = a) ∧
      (¬ le.Realize ![a, b] → c.realize ![a, b] = (zero : M)))
    (hsent : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T], M ⊨ φ.toSentence le)
    (M : Type (max u v)) [L.Structure M] [M ⊨ T] (a : PlayVar L k → M) :
    ¬ ∀ r : Request L k, (r.condition c le φ).Realize a := by
  intro h
  let S := generated a
  let : T.IsUniversal := ⟨fun σ hσ ↦ hT σ hσ⟩
  let b := generatedAssignment a
  let x := b none
  let tr := fun {d : ℕ} (p : GameNode L k d) j ↦ (p.trace c φ.bound j).realize b
  have he : S.subtype ∘ b = a := generatedAssignment_coe a
  have htr {d : ℕ} (j : GameNode L k d) :
      S.subtype ∘ tr j = fun i ↦ (j.trace c φ.bound i).realize a := by
    funext i
    change S.subtype ((j.trace c φ.bound i).realize b) = _
    rw [← HomClass.realize_term S.subtype, he]
  have rules (r : Request L k) :
      legal le φ.bound x (2 * r.1 + 1) (tr r.2) (b (some r)) ∧
        (r.1 + 1 = k → ¬ matrixHolds φ x (tr r.2)) := by
    have ht := (r.realize_condition c le φ a).mp (h r)
    have hx (i : PlayVar L k) : S.subtype (b i) = a i := congrFun he i
    refine ⟨(legal_embedding S.subtype hle φ.bound x _ _ _).mp ?_, fun hr hm ↦ ht.2 hr ?_⟩
    · rw [htr, hx, hx]
      exact ht.1
    · have hm' := (matrix_embedding S.subtype hφ x _).mpr hm
      rw [htr, hx] at hm'
      exact hm'
  have lose (r d : ℕ) (hd : d + r = k) (p : GameNode L k d) :
      ¬ plays le φ.bound x (matrixHolds φ x) r (2 * d) (tr p) := by
    induction r generalizing d with
    | zero =>
      rw [plays]
      cases p with
      | root => omega
      | @step n p hp e => exact (rules ⟨n, .step p hp e⟩).2 (by omega)
    | succ r ih =>
      rw [plays]
      rintro ⟨y, hy, hall⟩
      obtain ⟨e, heq⟩ := y.property
      have hy' : e.term.realize b = y := by
        apply Subtype.ext
        change S.subtype (e.term.realize b) = _
        rw [← HomClass.realize_term S.subtype, he]
        exact heq
      have hdlt : d < k := by omega
      let j : GameNode L k (d + 1) := .step p hdlt e
      let z := b (some ⟨d, j⟩)
      have hmove : (clampedMove c φ.bound (.var none) d (p.trace c φ.bound) e.term).realize b =
          y := by
        rw [realize_clampedMove, hy']
        exact (hc S y _).1 hy
      have htrace : tr j =
          Function.update (Function.update (tr p) (2 * d) y) (2 * d + 1) z := by
        change (fun i ↦ ((GameNode.step p hdlt e).trace c φ.bound i).realize b) = _
        rw [GameNode.trace, realize_update, realize_update, hmove]
        rfl
      have hz := (rules ⟨d, j⟩).1
      change legal le φ.bound x (2 * d + 1) (tr j) z at hz
      rw [htrace, legal_update_self] at hz
      apply ih (d + 1) (by omega) j
      rw [htrace, Nat.mul_succ]
      exact hall z hz
  exact lose k 0 (Nat.zero_add _) .root ((realize_sentence le φ).mp (hsent S) x)

private theorem finite_conditions {T : L.Theory} {k : ℕ} (c : L.Term (Fin 2))
    (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k)
    (h : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (a : PlayVar L k → M),
      ¬ ∀ r : Request L k, (r.condition c le φ).Realize a) :
    ∃ s : Finset (Request L k), ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T]
      (a : PlayVar L k → M), ¬ ∀ r ∈ s, (r.condition c le φ).Realize a := by
  classical
  let f := L.lhomWithConstants (PlayVar L k)
  let cond := fun r : Request L k ↦ Formula.equivSentence (r.condition c le φ)
  let U := f.onTheory T ∪ Set.range cond
  have hu : ¬ U.IsSatisfiable := by
    rintro ⟨M⟩
    let := f.reduct M
    have : M ⊨ T := (f.onTheory_model T).mp
      (Theory.Model.mono M.is_model Set.subset_union_left)
    apply h M (fun i ↦ (L.con i : M))
    intro r
    exact (Formula.realize_equivSentence M _).mp
      (U.realize_sentence_of_mem (Set.mem_union_right _ (Set.mem_range_self r)))
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at hu
  by_contra hn
  apply hu
  intro V hV
  let s := (V.filter (· ∈ Set.range cond)).attach.image
    (fun σ ↦ Classical.choose ((Finset.mem_filter.mp σ.property).2 : σ.val ∈ Set.range cond))
  have hex : ∃ (M : Type (max u v)) (str : L.Structure M),
      letI := str
      ∃ (_ : M ⊨ T) (a : PlayVar L k → M), ∀ r ∈ s, (r.condition c le φ).Realize a := by
    by_contra nh
    apply hn
    refine ⟨s, fun M str hM a hs ↦ nh ⟨M, str, hM, a, hs⟩⟩
  obtain ⟨M, str, hM, a, ha⟩ := hex
  let : Nonempty M := ⟨a none⟩
  let : (constantsOn (PlayVar L k)).Structure M := constantsOn.structure a
  have hm : M ⊨ (V : (L[[PlayVar L k]]).Theory) := by
    constructor
    intro σ hσ
    rcases hV hσ with ht | hr
    · let : M ⊨ f.onTheory T := (f.onTheory_model T).mpr hM
      exact Theory.realize_sentence_of_mem _ ht
    · have hh : σ ∈ V.filter (· ∈ Set.range cond) := Finset.mem_filter.mpr ⟨hσ, hr⟩
      let j := Classical.choose ((Finset.mem_filter.mp hh).2 : σ ∈ Set.range cond)
      have hj : j ∈ s := Finset.mem_image.mpr ⟨⟨σ, hh⟩, Finset.mem_attach _ _, rfl⟩
      have he : cond j = σ :=
        Classical.choose_spec ((Finset.mem_filter.mp hh).2 : σ ∈ Set.range cond)
      rw [← he]
      exact (Formula.realize_equivSentence M _).mpr (ha j hj)
  exact Theory.Model.isSatisfiable M

private theorem GameNode.trace_congr {k d : ℕ} {M : Type w} [L.Structure M]
    (p : GameNode L k d) (c : L.Term (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (U : Finset (Request L k))
    (hU : ∀ q ∈ U, q.deps ⊆ U) (hp : p.ref ⊆ U) {a b : PlayVar L k → M}
    (h0 : a none = b none) (h : ∀ q ∈ U, q.2.rank ≤ p.rank → a (some q) = b (some q)) :
    (fun j ↦ (p.trace c bound j).realize a) = fun j ↦ (p.trace c bound j).realize b := by
  classical
  cases p with
  | root => exact funext fun _ ↦ h0
  | @step n p hd e =>
    let q : Request L k := ⟨n, .step p hd e⟩
    have hq : q ∈ U := hp (Finset.mem_singleton_self _)
    have hpar : p.ref ⊆ U := fun j hj ↦
      hU q hq (Finset.mem_union_left _ hj)
    have hraw : e.term.realize a = e.term.realize b :=
      e.realize_congr h0 fun j hj ↦
        let hj' : j ∈ q.deps := Finset.mem_union_right _ hj
        h j (hU q hq hj') (Request.rank_lt hj').le
    have hpre := p.trace_congr c bound U hU hpar h0
      (fun j hj hj' ↦ h j hj (hj'.trans (by
        rw [GameNode.rank]
        exact (le_max_left _ _).trans (Nat.le_succ _))))
    have ha := h q hq le_rfl
    simp only [GameNode.trace, realize_update, realize_clampedMove, Term.realize_var]
    have hpres : (fun j : Fin (2 * n) ↦ (p.trace c bound j).realize a) =
        fun j : Fin (2 * n) ↦ (p.trace c bound j).realize b :=
      funext fun j ↦ congrFun hpre j.val
    rw [hpre, hpres, hraw, h0, ha]

private noncomputable def nodeNumber {k d : ℕ} (l : List (Request L k)) :
    GameNode L k d → ℕ
  | .root => 0
  | .step (d := n) p hd e => by
    classical
    exact l.idxOf ⟨n, .step p hd e⟩ + 1

private noncomputable def Request.parentNumber {k : ℕ} (l : List (Request L k)) :
    Request L k → ℕ
  | ⟨_, .step p _ _⟩ => nodeNumber l p

private def Request.moveTerm {k : ℕ} (c : L.Term (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) : Request L k → L.Term (PlayVar L k)
  | ⟨d, .step p _ e⟩ => clampedMove c bound (.var none) d (p.trace c bound) e.term

private noncomputable def replyVariable {k : ℕ} (l : List (Request L k)) (i : ℕ) :
    PlayVar L k → Fin 1 ⊕ Fin (2 * i)
  | none => .inl 0
  | some q => by
    classical
    exact if h : l.idxOf q < i then .inr ⟨2 * l.idxOf q + 1, by omega⟩ else .inl 0

private theorem finite_schedule {k : ℕ} (U : Finset (Request L k)) :
    ∃ l : List (Request L k), l.Nodup ∧ (∀ r, r ∈ l ↔ r ∈ U) ∧
      l.Pairwise (fun a b ↦ a.2.rank ≤ b.2.rank) := by
  classical
  let cmp := fun a b : Request L k ↦ decide (a.2.rank ≤ b.2.rank)
  refine ⟨U.toList.mergeSort cmp, ?_, fun r ↦ by simp, ?_⟩
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr U.nodup_toList
  · have hs := List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc ↦ by simpa [cmp] using
        (of_decide_eq_true hab).trans (of_decide_eq_true hbc))
      (fun a b ↦ by simpa [cmp] using le_total a.2.rank b.2.rank) U.toList
    simpa only [cmp, decide_eq_true_eq] using hs

private theorem Request.parentNumber_le {k : ℕ} (l : List (Request L k))
    (r : Request L k) (i : ℕ)
    (h : ∀ q ∈ r.deps, (by classical exact l.idxOf q : ℕ) < i) :
    r.parentNumber l ≤ i := by
  classical
  obtain ⟨_, r⟩ := r
  cases r with
  | step p _ _ =>
    cases p with
    | root => exact Nat.zero_le _
    | step p hd e =>
      have hh := h ⟨_, .step p hd e⟩ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      change l.idxOf ⟨_, .step p hd e⟩ + 1 ≤ i
      exact hh

private theorem Request.moveTerm_congr {k : ℕ} {M : Type w} [L.Structure M]
    (r : Request L k) (c : L.Term (Fin 2)) (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n))
    (U : Finset (Request L k)) (hU : ∀ q ∈ U, q.deps ⊆ U) (hr : r ∈ U)
    {a b : PlayVar L k → M} (h0 : a none = b none)
    (h : ∀ q ∈ U, q.2.rank < r.2.rank → a (some q) = b (some q)) :
    (r.moveTerm c bound).realize a = (r.moveTerm c bound).realize b := by
  classical
  obtain ⟨d, r⟩ := r
  cases r with
  | step p hd e =>
    have hpar := p.trace_congr c bound U hU
      (fun q hq ↦ hU _ hr (Finset.mem_union_left _ hq)) h0
      (fun q hq hq' ↦ h q hq (hq'.trans_lt (by
        simp only [GameNode.rank]
        exact Nat.lt_succ_of_le (le_max_left _ _))))
    have hraw := e.realize_congr h0 fun q hq ↦
      let hq' : q ∈ Request.deps ⟨_, .step p hd e⟩ := Finset.mem_union_right _ hq
      h q (hU _ hr hq') (Request.rank_lt hq')
    have hpres : (fun j : Fin (2 * d) ↦ (p.trace c bound j).realize a) =
        fun j : Fin (2 * d) ↦ (p.trace c bound j).realize b :=
      funext fun j ↦ congrFun hpar j.val
    rw [Request.moveTerm, realize_clampedMove, realize_clampedMove, hraw, Term.realize_var,
      Term.realize_var, hpres, h0]

-- Order a dependency-closed finite set of requests so that replaying a request
-- reads only answers already present in the history.
private theorem winning_of_finite_conditions {T : L.Theory} {k : ℕ} {le : L.Formula (Fin 2)}
    (φ : BoundedAlternation L k) (zero : L.Constants)
    (hzero : Provable (Formula.relabel Empty.elim '' T)
      (le.subst ![(zero.term : L.Term ℕ), Term.var 0])) (c : L.Term (Fin 2))
    (hc : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (a b : M),
      (le.Realize ![a, b] → c.realize ![a, b] = a) ∧
      (¬ le.Realize ![a, b] → c.realize ![a, b] = (zero : M)))
    (s : Finset (Request L k))
    (hs : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (a : PlayVar L k → M),
      ¬ ∀ r ∈ s, (r.condition c le φ).Realize a) :
    ∃ τ : QuasiStrategy L, τ.IsUniversalWinning T le φ := by
  classical
  obtain ⟨U, hsub, hclosed⟩ := closed_cover s
  obtain ⟨l, hnodup, hl, hsort⟩ := finite_schedule U
  have hlt {q r : Request L k} (hq : q ∈ U) (hr : r ∈ U) (h : q.2.rank < r.2.rank) :
      l.idxOf q < l.idxOf r := by
    have hq' := List.idxOf_lt_length_iff.mpr ((hl q).mpr hq)
    have hr' := List.idxOf_lt_length_iff.mpr ((hl r).mpr hr)
    rcases lt_trichotomy (l.idxOf q) (l.idxOf r) with he | he | he
    · exact he
    · have hqr := (List.idxOf_inj ((hl q).mpr hq)).mp he
      subst r
      exact (lt_irrefl _ h).elim
    · have hh := List.pairwise_iff_getElem.mp hsort _ _ hr' hq' he
      rw [List.getElem_idxOf, List.getElem_idxOf] at hh
      exact (not_le_of_gt h hh).elim
  have hi (i : Fin l.length) : l.get i ∈ U := (hl _).mp (l.get_mem i)
  have hindex (i : Fin l.length) : l.idxOf (l.get i) = i := hnodup.idxOf_getElem i i.isLt
  have hparent (i : Fin l.length) : (l.get i).parentNumber l ≤ i := by
    apply Request.parentNumber_le
    intro q hq
    exact (hlt (hclosed _ (hi i) hq) (hi i) (Request.rank_lt hq)).trans_eq (hindex i)
  let τ : QuasiStrategy L := {
    length := l.length
    parent := fun i ↦ ⟨(l.get i).parentNumber l, Nat.lt_succ_of_le (hparent i)⟩
    move := fun i ↦ ((l.get i).moveTerm c φ.bound).relabel (replyVariable l i) }
  have haddr {r : Request L k} (hr : r ∈ U) : l.idxOf r < τ.length :=
    List.idxOf_lt_length_iff.mpr ((hl r).mpr hr)
  have hnode {d : ℕ} (p : GameNode L k d) (hp : p.ref ⊆ U) :
      nodeNumber l p ≤ τ.length ∧ τ.depth (nodeNumber l p) = d := by
    induction d with
    | zero =>
      cases p
      simp [nodeNumber, QuasiStrategy.depth]
    | succ d ih =>
      cases p with
      | step p hd e =>
        let r : Request L k := ⟨d, .step p hd e⟩
        have hr : r ∈ U := hp (Finset.mem_singleton_self _)
        let i : Fin τ.length := ⟨l.idxOf r, haddr hr⟩
        have his : l.get i = r := List.getElem_idxOf i.isLt
        obtain ⟨_, hdep⟩ := ih p (fun q hq ↦ hclosed r hr (Finset.mem_union_left _ hq))
        change i.val + 1 ≤ τ.length ∧ τ.depth (i.val + 1) = _
        refine ⟨i.isLt, ?_⟩
        rw [depth_succ]
        change τ.depth ((l.get i).parentNumber l) + 1 = _
        rw [his]
        exact congrArg (· + 1) hdep
  have hpdepth (i : Fin τ.length) : τ.depth (τ.parent i) = (l.get i).1 := by
    change τ.depth ((l.get i).parentNumber l) = (l.get i).1
    generalize hr : l.get i = r
    obtain ⟨_, r⟩ := r
    cases r with
    | step p hd e =>
      exact (hnode p (fun _ hq ↦ hclosed _ (hr ▸ hi i) (Finset.mem_union_left _ hq))).2
  have hdepth (i : Fin τ.length) : τ.depth (τ.parent i) < k := by
    rw [hpdepth]
    obtain ⟨_, r⟩ := l.get i
    cases r with
    | step _ hd _ => exact hd
  have play (M : Type (max u v)) [L.Structure M] [M ⊨ T] (x : M) (answer : ℕ → M) :
      let h := τ.history x answer
      let a : PlayVar L k → M := fun q ↦ q.elim x (fun r ↦ answer (l.idxOf r))
      (∀ i : Fin τ.length, τ.TruthifierValid le φ x h i) ∧
        (∀ {d : ℕ} (p : GameNode L k d), p.ref ⊆ U →
          τ.path x h (nodeNumber l p) = fun j ↦ (p.trace c φ.bound j).realize a) := by
    dsimp only
    let h := τ.history x answer
    let a : PlayVar L k → M := fun q ↦ q.elim x (fun r ↦ answer (l.idxOf r))
    have hreply (i : Fin τ.length) : h (2 * i + 1) = answer i :=
      (history_stable τ x answer i.isLt (by omega)).trans (history_reply τ x answer i)
    have hmove (i : Fin τ.length) : h (2 * i) =
        ((l.get i).moveTerm c φ.bound).realize a := by
      change τ.historyUpTo x answer τ.length (2 * i) = _
      rw [history_stable τ x answer i.isLt (by omega), history_move]
      change (((l.get i).moveTerm c φ.bound).relabel (replyVariable l i)).realize _ = _
      rw [Term.realize_relabel]
      apply Request.moveTerm_congr _ _ _ U hclosed (hi i)
      · rfl
      · intro q hq hrank
        have hqi := (hlt hq (hi i) hrank).trans_eq (hindex i)
        simp only [Function.comp_apply, replyVariable, dite_eq_left hqi, Sum.elim_inr]
        exact (history_stable τ x answer hqi (by omega)).trans
          (history_reply τ x answer ⟨l.idxOf q, haddr hq⟩)
    have htrace {d : ℕ} (p : GameNode L k d) (hp : p.ref ⊆ U) :
        τ.path x h (nodeNumber l p) = fun j ↦ (p.trace c φ.bound j).realize a := by
      induction d with
      | zero =>
        cases p
        simp [nodeNumber, QuasiStrategy.path, GameNode.trace, a]
      | succ d ih =>
        cases p with
        | step p hd e =>
          let r : Request L k := ⟨d, .step p hd e⟩
          have hr : r ∈ U := hp (Finset.mem_singleton_self _)
          let i : Fin τ.length := ⟨l.idxOf r, haddr hr⟩
          have his : l.get i = r := List.getElem_idxOf i.isLt
          have hpar : p.ref ⊆ U := fun _ hq ↦ hclosed _ hr (Finset.mem_union_left _ hq)
          have hipp := ih p hpar
          have hei : (τ.parent i).val = nodeNumber l p := by
            change (l.get i).parentNumber l = nodeNumber l p
            rw [his]
            rfl
          change τ.path x h (i.val + 1) =
            fun j ↦ ((GameNode.step p hd e).trace c φ.bound j).realize a
          rw [path_succ, hei, (hnode p hpar).2, hipp, hmove i, his, hreply, GameNode.trace,
            realize_update, realize_update]
          rfl
    refine ⟨?_, fun p hp ↦ htrace p hp⟩
    intro i
    change τ.TruthifierValid le φ x h i
    rw [truthifier_legal, hpdepth, hmove]
    have hr := hi i
    change legal le φ.bound x (2 * (l.get i).1) (τ.path x h ((l.get i).parentNumber l))
      (((l.get i).moveTerm c φ.bound).realize a)
    generalize he : l.get i = r at hr ⊢
    obtain ⟨d, r⟩ := r
    cases r with
    | step p hd e =>
      rw [Request.parentNumber, htrace p (fun _ hq ↦ hclosed _ hr (Finset.mem_union_left _ hq)),
        Request.moveTerm, realize_clampedMove]
      let t := e.term.realize a
      let b := (φ.bound (2 * d)).realize (Sum.elim (fun _ ↦ x)
        fun j : Fin (2 * d) ↦ (p.trace c φ.bound j).realize a)
      change le.Realize ![c.realize ![t, b], b]
      by_cases hb : le.Realize ![t, b]
      · rwa [(hc M t b).1 hb]
      · rw [(hc M t b).2 hb]
        exact zero_legal hzero _
  refine ⟨τ, ⟨hdepth, fun M _ _ x answer _ ↦ (play M x answer).1⟩, ?_⟩
  intro M _ _ x answer hf
  by_contra hw
  let a : PlayVar L k → M := fun q ↦ q.elim x (fun r ↦ answer (l.idxOf r))
  let h := τ.history x answer
  apply hs M a
  intro r hr
  have hrU := hsub hr
  let i : Fin τ.length := ⟨l.idxOf r, haddr hrU⟩
  have hi' : l.get i = r := List.getElem_idxOf i.isLt
  have href : r.2.ref ⊆ U := by
    obtain ⟨_, r⟩ := r
    cases r with
    | step p hd e => simpa [GameNode.ref] using hrU
  have hn : nodeNumber l r.2 = i.val + 1 := by
    obtain ⟨_, r⟩ := r
    cases r
    rfl
  have ⟨hbound, hd⟩ := hnode r.2 href
  have htr := (play M x answer).2 r.2 href
  apply (r.realize_condition c le φ a).mpr
  refine ⟨?_, fun hk hm ↦ hw ⟨nodeNumber l r.2, hbound, hd.trans hk, ?_⟩⟩
  · have hh := hf i
    change le.Realize ![h (2 * i + 1), (φ.bound (2 * τ.depth (τ.parent i) + 1)).realize
      (Sum.elim (fun _ ↦ x) fun j : Fin _ ↦ τ.path x h (i.val + 1) j)] at hh
    have he : h (2 * i + 1) = answer i :=
      (history_stable τ x answer i.isLt (by omega)).trans (history_reply τ x answer i)
    rw [hpdepth, hi', ← hn, htr, he] at hh
    exact hh
  · change matrixHolds φ x (τ.path x h (nodeNumber l r.2))
    rw [htr]
    exact hm

private theorem winning_of_realize {T : L.Theory} (hT : ∀ σ ∈ T, σ.IsUniversal)
    {le : L.Formula (Fin 2)} (hle : le.IsQF) (zero : L.Constants)
    (hzero : Provable (Formula.relabel Empty.elim '' T)
      (le.subst ![(zero.term : L.Term ℕ), Term.var 0]))
    (hite : ClosedUnderIfThenElse T) {k : ℕ} (φ : BoundedAlternation L k) (hφ : φ.matrix.IsQF)
    (hsent : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T], M ⊨ φ.toSentence le) :
    ∃ τ : QuasiStrategy L, τ.IsUniversalWinning T le φ := by
  cases k with
  | zero =>
    let τ : QuasiStrategy L :=
      ⟨0, fun i ↦ (Nat.not_lt_zero _ i.isLt).elim, fun i ↦ (Nat.not_lt_zero _ i.isLt).elim⟩
    refine ⟨τ, ⟨fun i ↦ (Nat.not_lt_zero _ i.isLt).elim, fun _ _ _ _ _ _ i ↦ ?_⟩, ?_⟩
    · exact (Nat.not_lt_zero _ i.isLt).elim
    · intro M _ _ x a _
      refine ⟨0, Nat.zero_le _, ?_⟩
      have hm := (realize_sentence le φ).mp (hsent M) x
      simpa [QuasiStrategy.IsWinningNode, QuasiStrategy.depth, QuasiStrategy.path, plays,
        matrixHolds] using hm
  | succ k =>
    obtain ⟨c, hc⟩ := clamp_term hle zero hite
    obtain ⟨s, hs⟩ := finite_conditions c le φ
      (no_losing_diagram (Nat.zero_lt_succ k) hT hle φ hφ zero c hc hsent)
    exact winning_of_finite_conditions φ zero hzero c hc s hs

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
public theorem game_theoretic_witnessing {L : Language.{u, v}} (T : L.Theory)
    (hT : ∀ σ ∈ T, σ.IsUniversal) (le : L.Formula (Fin 2)) (hle : le.IsQF)
    (zero : L.Constants)
    (hzero : Provable (Formula.relabel Empty.elim '' T)
      (le.subst ![(zero.term : L.Term ℕ), Term.var 0]))
    (hite : ClosedUnderIfThenElse T) {k : ℕ} (φ : BoundedAlternation L k)
    (hφ : φ.matrix.IsQF) :
    Provable (Formula.relabel Empty.elim '' T)
        (Formula.relabel (Empty.elim : Empty → ℕ) (φ.toSentence le)) ↔
      ∃ τ : QuasiStrategy L, τ.IsUniversalWinning T le φ
    := by
  rw [provable_iff_models_general]
  have hmodel : T ⊨ᵇ Formula.relabel (Empty.elim : Empty → ℕ) (φ.toSentence le) ↔
      ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T], M ⊨ φ.toSentence le := by
    rw [Theory.models_formula_iff]
    constructor
    · intro h M _ _
      rw [realize_sentence]
      intro x
      let : Nonempty M := ⟨x⟩
      have hr : (Formula.relabel (Empty.elim : Empty → ℕ) (φ.toSentence le)).Realize
          (fun _ ↦ x) := h (Theory.ModelType.of T M) _
      rw [Formula.realize_relabel, Subsingleton.elim ((fun _ : ℕ ↦ x) ∘ Empty.elim) default] at hr
      exact (realize_sentence le φ).mp hr x
    · intro h M a
      rw [Formula.realize_relabel, Subsingleton.elim (a ∘ Empty.elim) default]
      exact h M
  rw [hmodel]
  exact ⟨winning_of_realize hT hle zero hzero hite φ hφ,
    fun ⟨τ, hτ⟩ M _ _ ↦ realize_of_winning hzero hτ M⟩

end Cslib.Logic.GameTheoreticWitnessingWanted
