/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import CSLibExt.Logics.Modal.MuCalculus
public import Mathlib.Topology.UnitInterval

/-!
# Probabilistic higher-order fixpoint logic

Probabilistic higher-order fixpoint logic (PHFL) extends the modal μ-calculus with quantitative
propositions taking values in `[0, 1]`, threshold modalities, a one-step expectation modality, and
higher-order λ-abstraction and fixpoints over complete lattices of monotone functions.

## Main definitions and results

* `Cslib.Probabilistic.PHFL.semantics`: constructs the quantitative semantics of PHFL formulas
  over any finite labeled discrete-time Markov chain, without assuming negation closure of the
  atomic propositions.
* `Cslib.Probabilistic.PHFL.semantics_unique`: any two `Semantics` structures over the same finite
  labeled discrete-time Markov chain are equal.
* `MathlibExt.Logic.ProbabilisticHigherOrderFixpointLogicWanted`:
  contains the syntax, semantic domains, `Semantics` specification, model-checking input,
  modal μ-calculus translation, and `probabilisticHigherOrderFixpointLogic` specialized to finite
  labeled Markov chains whose atomic propositions are closed under negation.

## References

* [Y. Mitani, N. Kobayashi, and T. Tsukada, *A Probabilistic Higher-order Fixpoint Logic*
  (Definition 2.1, §§2.2–2.3, Theorem 2.9, Definition 3.1, pp. 15:2–15:7)][mitani2021phfl]
-/

@[expose] public section

namespace MathlibExt.Logic.ProbabilisticHigherOrderFixpointLogicWanted

-- Simple types of PHFL: ground propositions and arrow types.
@[nolint docBlame]
inductive Ty where
  | prop
  | arrow : Ty → Ty → Ty
  deriving DecidableEq

-- Order of a PHFL type: `0` at ground type, `max (σ.order + 1) τ.order` at arrow types.
@[nolint docBlame]
def Ty.order : Ty → ℕ
  | .prop => 0
  | .arrow σ τ => max (σ.order + 1) τ.order

/-- Nontrivial rational bounds: `> r` with `0 ≤ r < 1`, or `≥ r` with `0 < r ≤ 1`. -/
inductive Threshold where
  | gt (r : ℚ) (nonneg : 0 ≤ r) (lt_one : r < 1)
  | ge (r : ℚ) (pos : 0 < r) (le_one : r ≤ 1)

-- Whether a truth value in `[0, 1]` satisfies the rational threshold `J`.
@[nolint docBlame]
def Threshold.holds (J : Threshold) (x : unitInterval) : Prop :=
  match J with
  | .gt r _ _ => (r : ℝ) < (x : ℝ)
  | .ge r _ _ => (r : ℝ) ≤ (x : ℝ)

/-- De Bruijn variables whose types are recorded in their context. -/
inductive TypedVar : List Ty → Ty → Type where
  | zero {Γ : List Ty} {τ : Ty} : TypedVar (τ :: Γ) τ
  | succ {Γ : List Ty} {σ τ : Ty} : TypedVar Γ τ → TypedVar (σ :: Γ) τ

/-- PHFL syntax indexed by its typing context and result type. -/
inductive Formula (AP : Type) : List Ty → Ty → Type where
  | atom {Γ : List Ty} : AP → Formula AP Γ .prop
  | var {Γ : List Ty} {τ : Ty} : TypedVar Γ τ → Formula AP Γ τ
  | disj {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop → Formula AP Γ .prop
  | conj {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop → Formula AP Γ .prop
  | threshold {Γ : List Ty} : Formula AP Γ .prop → Threshold → Formula AP Γ .prop
  | box {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop
  | diamond {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop
  | next {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop
  | mu {Γ : List Ty} {τ : Ty} : Formula AP (τ :: Γ) τ → Formula AP Γ τ
  | nu {Γ : List Ty} {τ : Ty} : Formula AP (τ :: Γ) τ → Formula AP Γ τ
  | lam {Γ : List Ty} {σ τ : Ty} : Formula AP (σ :: Γ) τ → Formula AP Γ (.arrow σ τ)
  | app {Γ : List Ty} {σ τ : Ty} :
      Formula AP Γ (.arrow σ τ) → Formula AP Γ σ → Formula AP Γ τ

-- Largest type order occurring among the result types of all subterms of `φ`.
@[nolint docBlame]
def Formula.subtermOrder {AP : Type} {Γ : List Ty} {τ : Ty}
    (φ : Formula AP Γ τ) : ℕ :=
  max τ.order <| match φ with
    | .atom _ => 0
    | .var _ => 0
    | .disj φ ψ => max φ.subtermOrder ψ.subtermOrder
    | .conj φ ψ => max φ.subtermOrder ψ.subtermOrder
    | .threshold φ _ => φ.subtermOrder
    | .box φ => φ.subtermOrder
    | .diamond φ => φ.subtermOrder
    | .next φ => φ.subtermOrder
    | .mu φ => φ.subtermOrder
    | .nu φ => φ.subtermOrder
    | .lam φ => φ.subtermOrder
    | .app φ ψ => max φ.subtermOrder ψ.subtermOrder

/-- The largest type order in the typing derivation, including the context. -/
def Formula.order {AP : Type} {Γ : List Ty} {τ : Ty} (φ : Formula AP Γ τ) : ℕ :=
  max (Γ.foldr (fun σ n => max σ.order n) 0) φ.subtermOrder

/-- The order-zero fragment of PHFL, the probabilistic `μᵖ`-calculus. -/
def MuPFormula (AP : Type) (Γ : List Ty) : Type :=
  {φ : Formula AP Γ .prop // φ.order = 0}

/-- Quantitative predicates at ground type, and monotone functions at arrow types. -/
noncomputable def typeDomain (S : Type) : Ty → Σ α : Type, CompleteLattice α
  | .prop => ⟨S → unitInterval, inferInstance⟩
  | .arrow σ τ =>
      let A := typeDomain S σ
      let B := typeDomain S τ
      letI : CompleteLattice A.1 := A.2
      letI : CompleteLattice B.1 := B.2
      ⟨A.1 →o B.1, inferInstance⟩

-- Underlying carrier of the semantic domain for type `τ`.
@[nolint docBlame]
abbrev Domain (S : Type) (τ : Ty) : Type := (typeDomain S τ).1

noncomputable instance (S : Type) (τ : Ty) : CompleteLattice (Domain S τ) :=
  (typeDomain S τ).2

-- Environments assigning a semantic value of the appropriate type to each context variable.
@[nolint docBlame]
abbrev Environment (S : Type) (Γ : List Ty) : Type :=
  ∀ τ, TypedVar Γ τ → Domain S τ

-- Extend an environment by binding de Bruijn index zero to `x`.
@[nolint docBlame]
def extendEnvironment {S : Type} {Γ : List Ty} {τ : Ty}
    (η : Environment S Γ) (x : Domain S τ) : Environment S (τ :: Γ) :=
  fun _ v => match v with
    | .zero => x
    | .succ w => η _ w

-- Environment extension viewed as a monotone map in the newly bound value.
@[nolint docBlame]
noncomputable def extendHom {S : Type} {Γ : List Ty} {τ : Ty}
    (η : Environment S Γ) : Domain S τ →o Environment S (τ :: Γ) where
  toFun := extendEnvironment η
  monotone' := by
    intro x y h σ v
    cases v with
    | zero => exact h
    | succ w => exact le_rfl

-- The unique environment for the empty typing context.
@[nolint docBlame]
def emptyEnvironment (S : Type) : Environment S [] := fun _ v => nomatch v

-- Classical `[0, 1]`-valued indicator of a proposition: `1` if true, `0` otherwise.
@[nolint docBlame]
noncomputable def indicator (P : Prop) : unitInterval := by
  classical
  exact if P then 1 else 0

/-- A semantics of PHFL formulas over the Markov chain `M`: `eval` sends a formula of type `τ`
in context `Γ` to a map from environments to the domain of `τ`, monotone in the environment,
such that atoms are the indicators of their labels, variables read the environment, disjunction
and conjunction are pointwise maximum and minimum, `[φ]_J` is the indicator of `J`, `□` and `♦`
are the minimum and maximum over successors, `○` is the transition-weighted sum, `μ` and `ν` are
least and greatest fixpoints, and `λ` and application are abstraction and application. -/
structure Semantics {S AP : Type} [Fintype S] (M : Cslib.Probabilistic.DTMC S AP) where
  eval : {Γ : List Ty} → {τ : Ty} → Formula AP Γ τ → (Environment S Γ →o Domain S τ)
  atom_eq : ∀ {Γ : List Ty} (p : AP) (η : Environment S Γ) (s : S),
    eval (.atom p) η s = indicator (p ∈ M.label s)
  var_eq : ∀ {Γ : List Ty} {τ : Ty} (v : TypedVar Γ τ) (η : Environment S Γ),
    eval (.var v) η = η τ v
  disj_eq : ∀ {Γ : List Ty} (φ ψ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    eval (.disj φ ψ) η s = max (eval φ η s) (eval ψ η s)
  conj_eq : ∀ {Γ : List Ty} (φ ψ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    eval (.conj φ ψ) η s = min (eval φ η s) (eval ψ η s)
  threshold_eq : ∀ {Γ : List Ty} (φ : Formula AP Γ .prop) (J : Threshold)
      (η : Environment S Γ) (s : S),
    eval (.threshold φ J) η s = indicator (J.holds (eval φ η s))
  box_eq : ∀ {Γ : List Ty} (φ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    eval (.box φ) η s = ⨅ t : S, ⨅ (_ : 0 < M.transition s t), eval φ η t
  diamond_eq : ∀ {Γ : List Ty} (φ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    eval (.diamond φ) η s = ⨆ t : S, ⨆ (_ : 0 < M.transition s t), eval φ η t
  next_eq : ∀ {Γ : List Ty} (φ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    (eval (.next φ) η s : ℝ) = ∑ t : S, (M.transition s t).toReal * (eval φ η t : ℝ)
  mu_eq : ∀ {Γ : List Ty} {τ : Ty} (φ : Formula AP (τ :: Γ) τ) (η : Environment S Γ),
    eval (.mu φ) η = ((eval φ).comp (extendHom η)).lfp
  nu_eq : ∀ {Γ : List Ty} {τ : Ty} (φ : Formula AP (τ :: Γ) τ) (η : Environment S Γ),
    eval (.nu φ) η = ((eval φ).comp (extendHom η)).gfp
  lam_eq : ∀ {Γ : List Ty} {σ τ : Ty} (φ : Formula AP (σ :: Γ) τ)
      (η : Environment S Γ),
    eval (.lam φ) η = (eval φ).comp (extendHom η)
  app_eq : ∀ {Γ : List Ty} {σ τ : Ty} (φ : Formula AP Γ (.arrow σ τ))
      (ψ : Formula AP Γ σ) (η : Environment S Γ),
    eval (.app φ ψ) η = OrderHom.toFun (eval φ η : Domain S σ →o Domain S τ) (eval ψ η)

attribute [nolint docBlame] Semantics.eval

-- Closed ground formula satisfaction: value `1` at the chain's initial state.
@[nolint docBlame]
def Semantics.satisfies {S AP : Type} [Fintype S] {M : Cslib.Probabilistic.DTMC S AP}
    (E : Semantics M) (φ : Formula AP [] .prop) : Prop :=
  E.eval φ (emptyEnvironment S) M.initial = 1

/-- A finite-table model-checking input. The atomic alphabet contains the formula's atoms
and their negations; labels are Boolean tables and transition entries are rational. -/
structure ModelCheckingInput where
  stateCount : ℕ
  atomCount : ℕ
  chain : Cslib.Probabilistic.DTMC (Fin stateCount) (Fin atomCount)
  probabilities : Fin stateCount → Fin stateCount → ℚ
  probabilities_nonneg : ∀ s t, 0 ≤ probabilities s t
  probabilities_le_one : ∀ s t, probabilities s t ≤ 1
  row_sum : ∀ s, ∑ t, probabilities s t = 1
  transition_eq : ∀ s t, chain.transition s t = ENNReal.ofReal (probabilities s t : ℝ)
  labels : Fin stateCount → Fin atomCount → Bool
  label_eq : ∀ s p, p ∈ chain.label s ↔ labels s p = true
  negAP : Fin atomCount → Fin atomCount
  label_negation : ∀ s p, negAP p ∈ chain.label s ↔ p ∉ chain.label s
  formula : Formula (Fin atomCount) [] .prop

attribute [nolint docBlame] ModelCheckingInput.stateCount ModelCheckingInput.atomCount
  ModelCheckingInput.chain ModelCheckingInput.probabilities ModelCheckingInput.labels
  ModelCheckingInput.negAP ModelCheckingInput.formula

/-- The model-checking question is whether the closed ground formula has initial value one. -/
def ModelCheckingInput.problem (I : ModelCheckingInput) (E : Semantics I.chain) : Prop :=
  E.satisfies I.formula

-- Convert a natural-number de Bruijn index into a ground typed variable when in range `< n`.
@[nolint docBlame]
def groundVar : (n : ℕ) → ℕ → Option (TypedVar (List.replicate n Ty.prop) Ty.prop)
  | 0, _ => none
  | _ + 1, 0 => some .zero
  | n + 1, i + 1 => (groundVar n i).map TypedVar.succ

/-- Translate in-scope modal μ-calculus syntax into ground PHFL. Constants use `p` and `negAP p`,
giving Boolean constants when their labels are complementary. -/
def ofMuFormula {AP : Type} (negAP : AP → AP) (p : AP)
    (φ : Cslib.Modal.MuCalculus.MuFormula AP) (n : ℕ) :
    Option (Formula AP (List.replicate n Ty.prop) Ty.prop) :=
  match φ with
  | .atom a => some (.atom a)
  | .natom a => some (.atom (negAP a))
  | .var i => (groundVar n i).map Formula.var
  | .bot => some (.conj (.atom p) (.atom (negAP p)))
  | .top => some (.disj (.atom p) (.atom (negAP p)))
  | .and φ ψ => do
      return .conj (← ofMuFormula negAP p φ n) (← ofMuFormula negAP p ψ n)
  | .or φ ψ => do
      return .disj (← ofMuFormula negAP p φ n) (← ofMuFormula negAP p ψ n)
  | .box φ => (ofMuFormula negAP p φ n).map Formula.box
  | .dia φ => (ofMuFormula negAP p φ n).map Formula.diamond
  | .mu φ => (ofMuFormula negAP p φ (n + 1)).map Formula.mu
  | .nu φ => (ofMuFormula negAP p φ (n + 1)).map Formula.nu

end MathlibExt.Logic.ProbabilisticHigherOrderFixpointLogicWanted

end

public section

namespace Cslib.Probabilistic.PHFL

open MathlibExt.Logic.ProbabilisticHigherOrderFixpointLogicWanted

-- Transition-weighted average of a `[0, 1]`-valued state predicate, landing in `[0, 1]`.
private noncomputable def nextVal {S AP : Type} [Fintype S]
    (M : Cslib.Probabilistic.DTMC S AP) (f : S → unitInterval) (s : S) : unitInterval :=
  ⟨∑ t : S, (M.transition s t).toReal * (f t : ℝ),
    ⟨Finset.sum_nonneg fun t _ =>
        mul_nonneg ENNReal.toReal_nonneg (unitInterval.nonneg (f t)),
      by
        calc ∑ t : S, (M.transition s t).toReal * (f t : ℝ)
            ≤ ∑ t : S, (M.transition s t).toReal :=
              Finset.sum_le_sum fun t _ =>
                mul_le_of_le_one_right ENNReal.toReal_nonneg (unitInterval.le_one (f t))
          _ = (∑ t : S, M.transition s t).toReal :=
              (ENNReal.toReal_sum fun t _ => (M.transition s).apply_ne_top t).symm
          _ = (∑' t : S, M.transition s t).toReal := by rw [tsum_fintype]
          _ = 1 := by rw [(M.transition s).tsum_coe, ENNReal.toReal_one]⟩⟩

-- Recursive quantitative evaluation of PHFL formulas, monotone in the environment.
private noncomputable def evalFormula {S AP : Type} [Fintype S]
    (M : Cslib.Probabilistic.DTMC S AP) :
    {Γ : List Ty} → {τ : Ty} → Formula AP Γ τ → (Environment S Γ →o Domain S τ)
  | _, _, .atom p =>
      ⟨fun _ s => indicator (p ∈ M.label s), fun _ _ _ _ => le_rfl⟩
  | _, _, .var v =>
      ⟨fun η => η _ v, fun _ _ h => h _ v⟩
  | _, _, .disj φ ψ =>
      let fφ := evalFormula M φ
      let fψ := evalFormula M ψ
      ⟨fun η s => max (fφ η s) (fψ η s),
        fun _ _ h s => max_le_max (fφ.mono h s) (fψ.mono h s)⟩
  | _, _, .conj φ ψ =>
      let fφ := evalFormula M φ
      let fψ := evalFormula M ψ
      ⟨fun η s => min (fφ η s) (fψ η s),
        fun _ _ h s => min_le_min (fφ.mono h s) (fψ.mono h s)⟩
  | _, _, .threshold φ J =>
      let fφ := evalFormula M φ
      ⟨fun η s => indicator (J.holds (fφ η s)), fun η₁ η₂ h s => by
        dsimp only
        have hholds : J.holds (fφ η₁ s) → J.holds (fφ η₂ s) := by
          intro hx
          cases J with
          | gt _ _ _ => exact lt_of_lt_of_le hx (fφ.mono h s)
          | ge _ _ _ => exact le_trans hx (fφ.mono h s)
        unfold indicator
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact absurd (hholds h₁) h₂
        · exact unitInterval.nonneg _
        · exact le_rfl⟩
  | _, _, .box φ =>
      let fφ := evalFormula M φ
      ⟨fun η s => ⨅ t : S, ⨅ (_ : 0 < M.transition s t), fφ η t,
        fun _ _ h _ => iInf_mono fun t => iInf_mono fun _ => fφ.mono h t⟩
  | _, _, .diamond φ =>
      let fφ := evalFormula M φ
      ⟨fun η s => ⨆ t : S, ⨆ (_ : 0 < M.transition s t), fφ η t,
        fun _ _ h _ => iSup_mono fun t => iSup_mono fun _ => fφ.mono h t⟩
  | _, _, .next φ =>
      let fφ := evalFormula M φ
      ⟨fun η s => nextVal M (fφ η) s, fun _ _ h s =>
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (fφ.mono h t) ENNReal.toReal_nonneg⟩
  | _, _, .mu φ =>
      let fφ := evalFormula M φ
      ⟨fun η => (fφ.comp (extendHom η)).lfp, fun _ _ h =>
        OrderHom.lfp.mono fun _ => fφ.mono fun σ v => by
          cases v with
          | zero => exact le_rfl
          | succ w => exact h σ w⟩
  | _, _, .nu φ =>
      let fφ := evalFormula M φ
      ⟨fun η => (fφ.comp (extendHom η)).gfp, fun _ _ h =>
        OrderHom.gfp.mono fun _ => fφ.mono fun σ v => by
          cases v with
          | zero => exact le_rfl
          | succ w => exact h σ w⟩
  | _, _, .lam φ =>
      let fφ := evalFormula M φ
      ⟨fun η => fφ.comp (extendHom η), fun _ _ h _ =>
        fφ.mono fun σ v => by
          cases v with
          | zero => exact le_rfl
          | succ w => exact h σ w⟩
  | _, _, .app (σ := σ) (τ := τ) φ ψ =>
      let fφ := evalFormula M φ
      let fψ := evalFormula M ψ
      ⟨fun η => OrderHom.toFun (fφ η : Domain S σ →o Domain S τ) (fψ η), fun η₁ η₂ h =>
        le_trans
          (OrderHom.mono (fφ η₁ : Domain S σ →o Domain S τ) (fψ.mono h))
          (fφ.mono h (fψ η₂))⟩

/-- **PHFL semantics over any finite Markov chain.** Let $M$ be a labeled discrete-time Markov
chain on a finite set $S$ of states (nonempty because $M$ has an initial state) with atomic
propositions $AP$, transition probabilities $P(s, s')$ summing to $1$ at every $s \in S$, and
labeling function $s \mapsto L(s) \subseteq AP$. Types are generated by $\mathrm{Prop}$ and
$\tau_1 \to \tau_2$; the semantic domain of $\mathrm{Prop}$ is $S \to [0, 1]$ ordered pointwise,
and the semantic domain of $\tau_1 \to \tau_2$ is the complete lattice of monotone functions from
the domain of $\tau_1$ to the domain of $\tau_2$, ordered pointwise. This construction yields a
PHFL semantics on $M$, assigning to every intrinsically well-typed formula $\varphi$ of type
$\tau$ in context $\Gamma$ a monotone map $\eta \mapsto ⟦\varphi⟧_\eta$ from environments of
$\Gamma$ into the domain of $\tau$, such that in every environment $\eta$ and at every state
$s \in S$:

* an atom $p$ evaluates to $1$ if $p \in L(s)$ and $0$ otherwise;
* a typed variable evaluates to its binding in $\eta$;
* disjunction and conjunction evaluate to pointwise maximum and minimum in $[0, 1]$;
* a threshold formula $[\varphi]_J$, with $J$ of the form $> r$ ($0 \le r < 1$) or $\ge r$
  ($0 < r \le 1$) for rational $r$, evaluates to $1$ when $⟦\varphi⟧_\eta(s)$ satisfies $J$ and
  $0$ otherwise;
* $\square\varphi$ and $\lozenge\varphi$ evaluate to the infimum and supremum of
  $⟦\varphi⟧_\eta(t)$ over all $t \in S$ with $P(s, t) > 0$, and $\bigcirc\varphi$ evaluates to
  $\sum_{t \in S} P(s, t) \cdot ⟦\varphi⟧_\eta(t)$;
* $\mu X.\varphi$ and $\nu X.\varphi$ evaluate to the least and greatest fixpoints of the
  monotone map sending $x$ to the value of $\varphi$ under $\eta$ extended by $x$;
* $\lambda X.\varphi$ evaluates to that monotone map, and $\varphi\,\psi$ evaluates by applying
  the value of $\varphi$ to the value of $\psi$.

No negation closure on $AP$ is assumed.

Source: [Y. Mitani, N. Kobayashi, and T. Tsukada, *A Probabilistic Higher-order Fixpoint Logic*
(Definition 2.1, p. 15:2; §2.2 and Figure 1, pp. 15:3–15:4; §2.3, Definitions 2.5–2.6 and
Remark 2.7, pp. 15:4–15:5)][mitani2021phfl]. The source assumes throughout the paper (§2.1,
p. 15:2, and §2.2, p. 15:3) that $AP$ is closed under negation; Definition 2.6 does not use this
assumption, which is dropped here (Remark 2.4, p. 15:4, uses it to eliminate negations). -/
noncomputable def semantics {S AP : Type} [Fintype S]
    (M : Cslib.Probabilistic.DTMC S AP) : Semantics M where
  eval := evalFormula M
  atom_eq _ _ _ := rfl
  var_eq _ _ := rfl
  disj_eq _ _ _ _ := rfl
  conj_eq _ _ _ _ := rfl
  threshold_eq _ _ _ _ := rfl
  box_eq _ _ _ := rfl
  diamond_eq _ _ _ := rfl
  next_eq _ _ _ := rfl
  mu_eq _ _ := rfl
  nu_eq _ _ := rfl
  lam_eq _ _ := rfl
  app_eq _ _ _ := rfl

/-- **Uniqueness of PHFL semantics.** For every labeled discrete-time Markov chain $M$ on a finite
state set $S$ with atomic propositions $AP$, any two PHFL semantics $E_1$ and $E_2$ on $M$
(assignments of monotone environment-to-domain maps to all well-typed PHFL formulas satisfying the
twelve equational clauses for atoms, variables, disjunction, conjunction, thresholds, $\square$,
$\lozenge$, $\bigcirc$, $\mu$, $\nu$, $\lambda$, and application) are equal, by structural
induction on formulas.

Source: uniqueness from the defining equations is derived here; the semantic equations follow
[Y. Mitani, N. Kobayashi, and T. Tsukada, *A Probabilistic Higher-order Fixpoint Logic*
(§2.3, Definition 2.6, p. 15:5)][mitani2021phfl]. -/
theorem semantics_unique {S AP : Type} [Fintype S]
    (M : Cslib.Probabilistic.DTMC S AP) (E₁ E₂ : Semantics M) : E₁ = E₂ := by
  have heval : ∀ {Γ : List Ty} {τ : Ty} (φ : Formula AP Γ τ), E₁.eval φ = E₂.eval φ := by
    intro Γ τ φ
    induction φ with
    | atom p =>
        ext η
        funext s
        rw [E₁.atom_eq, E₂.atom_eq]
    | var v =>
        ext η
        rw [E₁.var_eq, E₂.var_eq]
    | disj φ ψ ihφ ihψ =>
        ext η
        funext s
        rw [E₁.disj_eq, E₂.disj_eq, ihφ, ihψ]
    | conj φ ψ ihφ ihψ =>
        ext η
        funext s
        rw [E₁.conj_eq, E₂.conj_eq, ihφ, ihψ]
    | threshold φ J ih =>
        ext η
        funext s
        rw [E₁.threshold_eq, E₂.threshold_eq, ih]
    | box φ ih =>
        ext η
        funext s
        rw [E₁.box_eq, E₂.box_eq, ih]
    | diamond φ ih =>
        ext η
        funext s
        rw [E₁.diamond_eq, E₂.diamond_eq, ih]
    | next φ ih =>
        ext η
        funext s
        exact Subtype.ext (by rw [E₁.next_eq, E₂.next_eq, ih])
    | mu φ ih =>
        ext η
        rw [E₁.mu_eq, E₂.mu_eq, ih]
    | nu φ ih =>
        ext η
        rw [E₁.nu_eq, E₂.nu_eq, ih]
    | lam φ ih =>
        ext η
        rw [E₁.lam_eq, E₂.lam_eq, ih]
    | app φ ψ ihφ ihψ =>
        ext η
        rw [E₁.app_eq, E₂.app_eq, ihφ, ihψ]
  cases E₁
  cases E₂
  congr
  funext Γ τ φ
  exact heval φ

end Cslib.Probabilistic.PHFL

end

@[expose] public section

namespace MathlibExt.Logic.ProbabilisticHigherOrderFixpointLogicWanted

-- `negAP` and `hneg` are unused: `Cslib.Probabilistic.PHFL.semantics` needs no negation closure.
set_option linter.unusedVariables false in
/-- Probabilistic higher-order fixpoint logic (PHFL): for every finite labeled Markov chain
whose atomic propositions are closed under negation, supply the quantitative interpretation
of its intrinsically well-typed formulas satisfying every clause of `Semantics`.
`DTMC` supplies the initial state and normalized transition PMFs; finiteness is explicit and
nonemptiness follows from the initial state. `Ty.order` and `Formula.order` specify type and
formula order, `MuPFormula` is the order-zero probabilistic μ-calculus, and `ofMuFormula`
reuses the modal μ-calculus syntax. `Semantics.satisfies` specifies closed ground satisfaction;
`ModelCheckingInput.problem` specifies model checking from finite rational and Boolean tables.
Arrow domains are complete lattices of monotone functions; no continuity is required.
Source: Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic",
Logical Methods in Computer Science 17(4), 2021, paper 15, Definition 2.1, Sections 2.2–2.3,
Theorem 2.9 and Definition 3.1; arXiv:2011.14303v4,
https://arxiv.org/abs/2011.14303v4 and https://doi.org/10.46298/lmcs-17(4:15)2021. -/
@[nolint unusedArguments]
public noncomputable def probabilisticHigherOrderFixpointLogic (S AP : Type) [Fintype S]
    (M : Cslib.Probabilistic.DTMC S AP) (negAP : AP → AP)
    (hneg : ∀ s p, negAP p ∈ M.label s ↔ p ∉ M.label s) : Semantics M :=
  Cslib.Probabilistic.PHFL.semantics M

end MathlibExt.Logic.ProbabilisticHigherOrderFixpointLogicWanted
