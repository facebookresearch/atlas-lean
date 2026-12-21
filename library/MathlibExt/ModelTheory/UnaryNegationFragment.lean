/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.FixedPoints

/-!
# Unary negation and unary least fixed points

The unary-negation fragment restricts the scope of every negation to a formula with at most one
free element variable. Its fixed-point extension binds one unary predicate and the distinguished
element in its body. Indexing that body by `Fin 1` prevents other free element parameters.

An occurrence-polarity test guarantees monotonicity even under nested fixed points. Thus the
intersection of all pre-fixed sets used in the semantics agrees with Mathlib's `OrderHom.lfp`.
The relational vocabulary and its interpretations are those of Mathlib's first-order languages.

See [ten Cate and Segoufin, *Unary negation*, §2.1][unfo].

[unfo]: https://arxiv.org/abs/1309.2069v2
-/

@[expose] public section

open FirstOrder

namespace UnaryNegation

/-- Raw syntax over `p` extra unary predicate variables and `n` element variables.
The unary-negation and positivity restrictions are checked by `Formula.WellFormed`. -/
inductive Formula (L : Language) : ℕ → ℕ → Type _
  | rel {p n k : ℕ} (r : L.Relations k) (xs : Fin k → Fin n) : Formula L p n
  | equal {p n : ℕ} (x y : Fin n) : Formula L p n
  | pred {p n : ℕ} (j : Fin p) (x : Fin n) : Formula L p n
  | conj {p n : ℕ} (φ ψ : Formula L p n) : Formula L p n
  | disj {p n : ℕ} (φ ψ : Formula L p n) : Formula L p n
  | ex {p n : ℕ} (φ : Formula L p (n + 1)) : Formula L p n
  | neg {p n : ℕ} (φ : Formula L p n) : Formula L p n
  | lfp {p n : ℕ} (φ : Formula L (p + 1) 1) (x : Fin n) : Formula L p n

namespace Formula

variable {L : Language}

/-- The free element variables, omitting variables introduced by either binder. -/
def freeVars : {p n : ℕ} → Formula L p n → Set (Fin n)
  | _, _, .rel _ xs => Set.range xs
  | _, _, .equal x y => {x, y}
  | _, _, .pred _ x => {x}
  | _, _, .conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | _, _, .disj φ ψ => φ.freeVars ∪ ψ.freeVars
  | _, _, .ex φ => Fin.castSucc ⁻¹' φ.freeVars
  | _, _, .neg φ => φ.freeVars
  | _, _, .lfp _ x => {x}

/-- Every occurrence of predicate `j` has the given polarity (`true` for positive).
Under a nested fixed-point binder the outer predicate retains its index. -/
def HasPolarity : {p n : ℕ} → Formula L p n → Fin p → Bool → Prop
  | _, _, .rel .., _, _ => True
  | _, _, .equal .., _, _ => True
  | _, _, .pred k _, j, s => k = j → s = true
  | _, _, .conj φ ψ, j, s => φ.HasPolarity j s ∧ ψ.HasPolarity j s
  | _, _, .disj φ ψ, j, s => φ.HasPolarity j s ∧ ψ.HasPolarity j s
  | _, _, .ex φ, j, s => φ.HasPolarity j s
  | _, _, .neg φ, j, s => φ.HasPolarity j (!s)
  | _, _, .lfp φ _, j, s => φ.HasPolarity j.castSucc s

/-- The UNFO grammar (`fixpoints = false`) and its unary fixed-point extension (`true`).
Every negation can see at most one free element variable, and every bound unary predicate
must occur positively in its fixed-point body. -/
def WellFormed (fixpoints : Bool) : {p n : ℕ} → Formula L p n → Prop
  | _, _, .rel .. => True
  | _, _, .equal .. => True
  | _, _, .pred .. => fixpoints = true
  | _, _, .conj φ ψ => φ.WellFormed fixpoints ∧ ψ.WellFormed fixpoints
  | _, _, .disj φ ψ => φ.WellFormed fixpoints ∧ ψ.WellFormed fixpoints
  | _, _, .ex φ => φ.WellFormed fixpoints
  | _, _, .neg φ => φ.freeVars.Subsingleton ∧ φ.WellFormed fixpoints
  | p, _, .lfp φ _ =>
    fixpoints = true ∧ φ.WellFormed fixpoints ∧ φ.HasPolarity (Fin.last p) true

variable {M : Type*} [L.Structure M]

/-- Realization under unary-predicate and element assignments. The fixed-point clause is the
intersection of all pre-fixed sets; `realize_lfp_iff` identifies it with the least fixed point
when the body is positive. -/
def Realize : {p n : ℕ} → Formula L p n → (Fin p → Set M) → (Fin n → M) → Prop
  | _, _, .rel r xs, _, v => Language.Structure.RelMap r (v ∘ xs)
  | _, _, .equal x y, _, v => v x = v y
  | _, _, .pred j x, ρ, v => v x ∈ ρ j
  | _, _, .conj φ ψ, ρ, v => φ.Realize ρ v ∧ ψ.Realize ρ v
  | _, _, .disj φ ψ, ρ, v => φ.Realize ρ v ∨ ψ.Realize ρ v
  | _, _, .ex φ, ρ, v => ∃ a : M, φ.Realize ρ (Fin.snoc v a)
  | _, _, .neg φ, ρ, v => ¬ φ.Realize ρ v
  | _, _, .lfp φ x, ρ, v =>
    ∀ S : Set M, (∀ a, φ.Realize (Fin.snoc ρ S) (fun _ ↦ a) → a ∈ S) → v x ∈ S

private def EntailsIn (positive : Bool) (P Q : Prop) : Prop :=
  if positive then P → Q else Q → P

private theorem agree_snoc {p : ℕ} {j : Fin p} {ρ σ : Fin p → Set M}
    (h : ∀ i, i ≠ j → ρ i = σ i) (S : Set M) (i : Fin (p + 1)) (hi : i ≠ j.castSucc) :
    (Fin.snoc ρ S : Fin (p + 1) → Set M) i =
      (Fin.snoc σ S : Fin (p + 1) → Set M) i := by
  revert hi
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · intro _
    simp
  · intro hk
    simpa using h k (fun e ↦ hk (congrArg Fin.castSucc e))

private theorem realize_in_polarity {p n : ℕ} (φ : Formula L p n) :
    ∀ (j : Fin p) (pos : Bool), φ.HasPolarity j pos →
      ∀ (ρ σ : Fin p → Set M) (v : Fin n → M),
        (∀ k, k ≠ j → ρ k = σ k) → ρ j ⊆ σ j →
        EntailsIn pos (φ.Realize ρ v) (φ.Realize σ v) := by
  induction φ with
  | rel | equal =>
    intro j pos hp ρ σ v heq hle
    cases pos <;> exact id
  | pred k x =>
    intro j pos hp ρ σ v heq hle
    by_cases hk : k = j
    · subst k
      have hs : pos = true := hp rfl
      subst pos
      exact fun hx ↦ hle hx
    · have h := heq k hk
      cases pos <;> simp [EntailsIn, Realize, h]
  | conj φ ψ ihφ ihψ =>
    intro j pos hp ρ σ v heq hle
    have hφ := ihφ j pos hp.1 ρ σ v heq hle
    have hψ := ihψ j pos hp.2 ρ σ v heq hle
    cases pos <;> exact fun h ↦ ⟨hφ h.1, hψ h.2⟩
  | disj φ ψ ihφ ihψ =>
    intro j pos hp ρ σ v heq hle
    have hφ := ihφ j pos hp.1 ρ σ v heq hle
    have hψ := ihψ j pos hp.2 ρ σ v heq hle
    cases pos <;> exact fun h ↦ h.elim (Or.inl ∘ hφ) (Or.inr ∘ hψ)
  | ex φ ih =>
    intro j pos hp ρ σ v heq hle
    have h (a : M) := ih j pos hp ρ σ (Fin.snoc v a) heq hle
    cases pos <;> exact fun ⟨a, ha⟩ ↦ ⟨a, h a ha⟩
  | neg φ ih =>
    intro j pos hp ρ σ v heq hle
    have h := ih j (!pos) hp ρ σ v heq hle
    cases pos <;> exact fun hn ha ↦ hn (h ha)
  | lfp φ x ih =>
    intro j pos hp ρ σ v heq hle
    have h (S : Set M) (a : M) := ih j.castSucc pos hp (Fin.snoc ρ S) (Fin.snoc σ S)
      (fun _ ↦ a) (agree_snoc heq S) (by simpa using hle)
    cases pos <;> exact fun hr S hs ↦ hr S (fun a ha ↦ hs a (h S a ha))

/-- Enlarging a predicate that occurs only positively preserves realization. -/
theorem realize_mono_at {p n : ℕ} (φ : Formula L p n) (j : Fin p)
    (h : φ.HasPolarity j true) {ρ σ : Fin p → Set M} (v : Fin n → M)
    (heq : ∀ k, k ≠ j → ρ k = σ k) (hle : ρ j ⊆ σ j) :
    φ.Realize ρ v → φ.Realize σ v :=
  realize_in_polarity φ j true h ρ σ v heq hle

/-- The monotone operator on the set assigned to the last unary predicate variable. -/
def fixedPointOperator {p : ℕ} (φ : Formula L (p + 1) 1) (ρ : Fin p → Set M)
    (h : φ.HasPolarity (Fin.last p) true) : Set M →o Set M where
  toFun S := {a | φ.Realize (Fin.snoc ρ S) (fun _ ↦ a)}
  monotone' S T hST := by
    intro a ha
    apply φ.realize_mono_at (Fin.last p) h (fun _ ↦ a) _ _ ha
    · intro k
      refine Fin.lastCases ?_ (fun i hk ↦ ?_) k
      · intro hk
        exact (hk rfl).elim
      · simp
    · simpa using hST

/-- A well-formed least fixed-point application tests membership in `OrderHom.lfp`. -/
theorem realize_lfp_iff {p n : ℕ} (φ : Formula L (p + 1) 1) (ρ : Fin p → Set M)
    (v : Fin n → M) (x : Fin n) (h : φ.HasPolarity (Fin.last p) true) :
    (lfp φ x).Realize ρ v ↔ v x ∈ (φ.fixedPointOperator ρ h).lfp := by
  simp [Realize, OrderHom.lfp, fixedPointOperator, Set.mem_sInter]
  rfl

end Formula

end UnaryNegation
