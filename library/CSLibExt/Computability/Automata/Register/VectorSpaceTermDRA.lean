/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.VectorSpaceDeterminization

/-!
# Syntactic Deterministic Collapse (`LinearTermDRA = LinearTermNRA ∩ co-LinearTermNRA`)
# over `(𝔽₂^(ℕ), +, 0)`

`VectorSpaceDeterminization` established that for every complementary pair of multi-register NRAs
over the infinite-dimensional `𝔽₂`-vector space `(ℕ →₀ ZMod 2, +, 0)`, the Myhill–Nerode quotient
is orbit-finite under `Aut(𝔽₂^(ℕ), +, 0)`. Combined with `orbitFinite_nerodeClass_iff_orbitFiniteDA`
(`MyhillNerode`), this immediately yields nominal deterministic collapse (`OrbitFiniteDA`).

On the syntactic side, `not_hasBoundedSubsupports_vecF2Structure` (`HierarchicalDiagonalCollapse`)
showed that raw copy-only stores (`r_i ← curr`) lack bounded real subsupports over `(𝔽₂^(ℕ), +, 0)`.
Over an algebraic `ω`-stable structure, however, the natural register update is a quantifier-free
definable term in the registers and current input (`r'_i ← ⊥ | r_j | curr | r_j + curr`). Over
purely relational hierarchies `(ℕ^(d+1), =₁, …, =_d, =)` there are no nontrivial terms, so term
updates coincide with copy-only stores; over `(𝔽₂^(ℕ), +, 0)` they allow storing `r_j + curr`.

This module formalizes syntactic linear-term register automata (`LinearTermRA`) over
`vecF2Structure` and proves full syntactic determinization:

* `exists_orbitFiniteDA_of_nra_and_coNra_vecF2`: nominal deterministic collapse (`OrbitFiniteDA`)
  for `NRA ∩ co-NRA` over `(𝔽₂^(ℕ), +, 0)`.
* `LinearTermRA`, `RegisterAutomaton.toLinearTermRA`: syntactic register automata with
  `QFFormula VecF2Sig r` guards and parallel affine-step register updates `StepExpr`, faithfully
  extending store-only `RegisterAutomaton vecF2Structure`.
* `linearTermDRA_iff_orbitFinite_nerodeClass_vecF2`: orbit-finite Myhill–Nerode characterization of
  deterministic `LinearTermRA` recognizability over `(𝔽₂^(ℕ), +, 0)` for finite `S`.
* `linearTermDRA_iff_linearTermNra_and_coNra_vecF2` and
  `exists_linearTermDRA_of_nra_and_coNra_vecF2`:
  `LinearTermDRA = LinearTermNRA ∩ co-LinearTermNRA` over `(𝔽₂^(ℕ), +, 0)`, and in particular every
  language `L ∈ NRA(𝔽₂^(ℕ), +, 0) ∩ co-NRA(𝔽₂^(ℕ), +, 0)` (along with `Lᶜ`) is recognized by an
  explicit syntactic `LinearTermDRA`.
* `not_homogeneous_vecF2Structure`, `isLinearTermDRARecognizable_fourSumZeroLang`, and
  `not_isNRARecognizable_fourSumZeroLang`: failure of arbitrary-tuple relational homogeneity on
  `vecF2Structure` and strict separation `LinearTermDRA ⊈ NRA` on four-letter zero-sum words.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Nominal deterministic collapse (`OrbitFiniteDA`) for `NRA ∩ co-NRA` over `(𝔽₂^(ℕ), +, 0)` -/

/-- **Orbit-finite deterministic automata for $\mathrm{NRA} \cap \mathrm{coNRA}$ over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.**
If a data language $L$ over `vecF2Structure` and its
complement are both NRA-recognizable (`IsNRARecognizable`), then $L$ is accepted by an orbit-finite
deterministic nominal automaton (`OrbitFiniteDA VecF2Aut VecF2 S Q`). -/
theorem exists_orbitFiniteDA_of_nra_and_coNra_vecF2.{u} {S : Type u}
    {L : Language (S × VecF2)}
    (hL : IsNRARecognizable vecF2Structure L)
    (hLc : IsNRARecognizable vecF2Structure Lᶜ) :
    ∃ (Q : Type u) (_ : MulAction VecF2Aut Q) (D : OrbitFiniteDA VecF2Aut VecF2 S Q),
      D.accepts = L := by
  obtain ⟨hEqv, hOF⟩ := orbitFinite_nerodeClass_of_nra_and_coNra_vecF2 hL hLc
  simpa using (orbitFinite_nerodeClass_iff_orbitFiniteDA.{u, 0} hEqv).mp hOF

/-! ### Conjunction lists of quantifier-free guards -/

namespace QFFormula

/-- Conjunction of a list of quantifier-free formulas. -/
def conjList {Sig : ℕ → Type*} {r : ℕ} : List (QFFormula Sig r) → QFFormula Sig r
  | [] => .top
  | φ :: φs => .and φ (conjList φs)

theorem mem_usedRegs_conjList {Sig : ℕ → Type*} {r : ℕ} {φs : List (QFFormula Sig r)}
    {i : Fin r} :
    i ∈ (conjList φs).usedRegs ↔ ∃ φ ∈ φs, i ∈ φ.usedRegs := by
  induction φs <;> grind [usedRegs, conjList]

theorem evalTotal_conjList {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) {r : ℕ}
    (reg : Fin r → Atom) (x : Atom) (φs : List (QFFormula Sig r)) :
    evalTotal M reg x (conjList φs) ↔ ∀ φ ∈ φs, evalTotal M reg x φ := by
  induction φs <;> grind [evalTotal, conjList]

theorem evalPartial_conjList {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) {r : ℕ}
    (regs : Fin r → Option Atom) (x : Atom) (φs : List (QFFormula Sig r)) :
    evalPartial M regs x (conjList φs) ↔ ∀ φ ∈ φs, evalPartial M regs x φ := by
  grind [evalPartial, mem_usedRegs_conjList, evalTotal_conjList]

end QFFormula

/-! ### Linear-term register automata (`LinearTermRA`) over `(𝔽₂^(ℕ), +, 0)` -/

/-- A register-update expression over `VecF2`: clear the register ($\bot$), copy register $j$, store
the current input $x$, or store $r_j + x$. -/
inductive StepExpr (r : ℕ)
  | clear
  | keep (j : Fin r)
  | input
  | addInput (j : Fin r)
  deriving DecidableEq

namespace StepExpr

/-- Injective encoding of `StepExpr r` into `Bool ⊕ (Bool × Fin r)`, used for the `Finite` instance.
-/
def toSum {r : ℕ} : StepExpr r → Bool ⊕ (Bool × Fin r)
  | .clear => .inl false
  | .input => .inl true
  | .keep j => .inr (false, j)
  | .addInput j => .inr (true, j)

instance {r : ℕ} : Finite (StepExpr r) :=
  Finite.of_injective toSum fun a b h => by
    match a, b with
    | .clear, .clear => rfl
    | .input, .input => rfl
    | .keep _, .keep _ => exact congrArg StepExpr.keep (Prod.mk.inj (Sum.inr.inj h)).2
    | .addInput _, .addInput _ => exact congrArg StepExpr.addInput (Prod.mk.inj (Sum.inr.inj h)).2
    | .clear, .input => cases Sum.inl.inj h
    | .input, .clear => cases Sum.inl.inj h
    | .clear, .keep _ => cases h
    | .clear, .addInput _ => cases h
    | .input, .keep _ => cases h
    | .input, .addInput _ => cases h
    | .keep _, .clear => cases h
    | .keep _, .input => cases h
    | .keep _, .addInput _ => cases (Prod.mk.inj (Sum.inr.inj h)).1
    | .addInput _, .clear => cases h
    | .addInput _, .input => cases h
    | .addInput _, .keep _ => cases (Prod.mk.inj (Sum.inr.inj h)).1

/-- Evaluate a `StepExpr` on register contents `regs` and input vector `x`. -/
noncomputable def eval {r : ℕ} (regs : Fin r → Option VecF2) (x : VecF2) :
    StepExpr r → Option VecF2
  | .clear => none
  | .keep j => regs j
  | .input => some x
  | .addInput j => (regs j).map (· + x)

theorem eval_smul {r : ℕ} (g : VecF2Aut) (regs : Fin r → Option VecF2) (x : VecF2)
    (e : StepExpr r) :
    eval (g • regs) (g • x) e = Option.map (g • ·) (eval regs x e) := by
  cases e with
  | addInput j =>
    change ((regs j).map (g • ·)).map (· + g • x) = ((regs j).map (· + x)).map (g • ·)
    cases regs j with
    | none => rfl
    | some v => exact congrArg some (VecF2.aut_add g v x).symm
  | _ => rfl

end StepExpr

/-- Transition rule of a `LinearTermRA` with `r` registers over `vecF2Structure`. -/
structure LinearTermRule (Q S : Type*) (r : ℕ) where
  src : Q
  label : S
  guard : QFFormula VecF2Sig r
  upd : Fin r → StepExpr r
  dst : Q

/-- Nondeterministic register automaton over `vecF2Structure` with parallel affine-step register
updates `upd : Fin r → StepExpr r`. -/
structure LinearTermRA (S Q : Type*) (r : ℕ) where
  init : Set Q
  accept : Set Q
  rules : Set (LinearTermRule Q S r)
  rules_finite : rules.Finite

namespace LinearTermRA

variable {S Q Q' : Type*} {r : ℕ}

/-- Apply a parallel register update `upd : Fin r → StepExpr r`. -/
noncomputable def applyUpd (regs : Fin r → Option VecF2) (upd : Fin r → StepExpr r) (x : VecF2) :
    Fin r → Option VecF2 :=
  fun i => StepExpr.eval regs x (upd i)

theorem applyUpd_smul (g : VecF2Aut) (regs : Fin r → Option VecF2)
    (upd : Fin r → StepExpr r) (x : VecF2) :
    applyUpd (g • regs) upd (g • x) = g • applyUpd regs upd x :=
  funext fun i => StepExpr.eval_smul g regs x (upd i)

/-- Single transition step of `A : LinearTermRA S Q r`. -/
def Step (A : LinearTermRA S Q r) (c : Config Q VecF2 r) (p : S × VecF2)
    (c' : Config Q VecF2 r) : Prop :=
  ∃ t ∈ A.rules, t.src = c.state ∧ t.label = p.1 ∧ t.dst = c'.state ∧
    QFFormula.evalPartial vecF2Structure c.regs p.2 t.guard ∧
    c'.regs = applyUpd c.regs t.upd p.2

/-- Multi-step run relation of `A : LinearTermRA S Q r`. -/
inductive Run (A : LinearTermRA S Q r) :
    Config Q VecF2 r → List (S × VecF2) → Config Q VecF2 r → Prop
  | nil (c : Config Q VecF2 r) : A.Run c [] c
  | cons {c₁ c₂ c₃ : Config Q VecF2 r} {p : S × VecF2} {w : List (S × VecF2)} :
      A.Step c₁ p c₂ → A.Run c₂ w c₃ → A.Run c₁ (p :: w) c₃

private theorem run_cons_iff {A : LinearTermRA S Q r} {c₁ c₃ : Config Q VecF2 r} {p : S × VecF2}
    {w : List (S × VecF2)} : A.Run c₁ (p :: w) c₃ ↔ ∃ c₂, A.Step c₁ p c₂ ∧ A.Run c₂ w c₃ :=
  ⟨fun h => by cases h with | cons hs hr => exact ⟨_, hs, hr⟩, fun ⟨_, hs, hr⟩ => .cons hs hr⟩

private theorem run_nil_iff {A : LinearTermRA S Q r} {c₁ c₂ : Config Q VecF2 r} :
    A.Run c₁ [] c₂ ↔ c₁ = c₂ :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil _⟩

/-- If `f` on configurations and `φ` on letters send every step of `A` to a step of `A'`, then they
send every run of `A` to a run of `A'`. -/
private theorem Run.map {S' : Type*} {A : LinearTermRA S Q r} {A' : LinearTermRA S' Q' r}
    {f : Config Q VecF2 r → Config Q' VecF2 r} {φ : S × VecF2 → S' × VecF2}
    (hstep : ∀ {c p c'}, A.Step c p c' → A'.Step (f c) (φ p) (f c')) {c c' : Config Q VecF2 r}
    {w : List (S × VecF2)} (h : A.Run c w c') : A'.Run (f c) (w.map φ) (f c') := by
  induction h with
  | nil _ => exact .nil _
  | cons hs _ ih => exact .cons (hstep hs) ih

theorem Run.append {A : LinearTermRA S Q r} {c₁ c₂ c₃ : Config Q VecF2 r}
    {u v : List (S × VecF2)} (h₁ : A.Run c₁ u c₂) (h₂ : A.Run c₂ v c₃) :
    A.Run c₁ (u ++ v) c₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem run_append_iff {A : LinearTermRA S Q r} {c₁ c₃ : Config Q VecF2 r}
    {u v : List (S × VecF2)} :
    A.Run c₁ (u ++ v) c₃ ↔ ∃ c₂, A.Run c₁ u c₂ ∧ A.Run c₂ v c₃ := by
  induction u generalizing c₁ <;> grind [run_nil_iff, run_cons_iff]

/-- Configurations reachable from initial states along `w`. -/
def reachable (A : LinearTermRA S Q r) (w : List (S × VecF2)) : Set (Config Q VecF2 r) :=
  {c | ∃ q₀ ∈ A.init, A.Run (Config.init q₀) w c}

/-- Language accepted from configuration `c`. -/
def configLang (A : LinearTermRA S Q r) (c : Config Q VecF2 r) : Language (S × VecF2) :=
  {w | ∃ c', A.Run c w c' ∧ c'.state ∈ A.accept}

/-- Data language recognized by `A`. -/
def language (A : LinearTermRA S Q r) : Language (S × VecF2) :=
  {w | ∃ q₀ ∈ A.init, ∃ cf, A.Run (Config.init q₀) w cf ∧ cf.state ∈ A.accept}

theorem leftQuotient_language (A : LinearTermRA S Q r) (u : List (S × VecF2)) :
    A.language.leftQuotient u = ⋃ c ∈ A.reachable u, A.configLang c := by
  ext v
  constructor
  · rintro ⟨q₀, hq₀, cf, hr, hacc⟩
    obtain ⟨cm, h₁, h₂⟩ := run_append_iff.mp hr
    exact Set.mem_iUnion₂.mpr ⟨cm, ⟨q₀, hq₀, h₁⟩, cf, h₂, hacc⟩
  · intro hv
    obtain ⟨cm, ⟨q₀, hq₀, h₁⟩, cf, h₂, hacc⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨q₀, hq₀, cf, run_append_iff.mpr ⟨cm, h₁, h₂⟩, hacc⟩

theorem step_aut (A : LinearTermRA S Q r) (g : VecF2Aut) {c c' : Config Q VecF2 r}
    {p : S × VecF2} :
    A.Step (g • c) (actLetter g p) (g • c') ↔ A.Step c p c' := by
  change (∃ t ∈ A.rules, t.src = c.state ∧ t.label = p.1 ∧ t.dst = c'.state ∧
    QFFormula.evalPartial vecF2Structure (g • c.regs) (g • p.2) t.guard ∧
    g • c'.regs = applyUpd (g • c.regs) t.upd (g • p.2)) ↔ _
  simp only [applyUpd_smul, QFFormula.evalPartial_aut, smul_left_cancel_iff, Step]

theorem run_aut (A : LinearTermRA S Q r) (g : VecF2Aut) {c c' : Config Q VecF2 r}
    {w : List (S × VecF2)} :
    A.Run (g • c) (actWord g w) (g • c') ↔ A.Run c w c' := by
  refine ⟨fun h => ?_, fun h => h.map (f := (g • ·)) (A.step_aut g).mpr⟩
  have h' := h.map (f := (g⁻¹ • ·)) (A.step_aut g⁻¹).mpr
  change A.Run _ (actWord g⁻¹ (actWord g w)) _ at h'
  simpa [actWord_inv_cancel] using h'

theorem configLang_smul (A : LinearTermRA S Q r) (g : VecF2Aut) (c : Config Q VecF2 r) :
    A.configLang (g • c) = actLang g (A.configLang c) := by
  ext w
  rw [mem_actLang_iff]
  refine (MulAction.surjective g).exists.trans (exists_congr fun cf => and_congr_left' ?_)
  rw [← A.run_aut g (w := actWord g⁻¹ w), actWord_cancel_inv]

theorem language_equivariant (A : LinearTermRA S Q r) :
    IsEquivariantLang VecF2Aut A.language := by
  rw [isEquivariantLang_iff]
  exact fun g w => exists_congr fun q₀ => and_congr_right' <|
    (MulAction.surjective g).exists.trans <| exists_congr fun cf =>
      and_congr_left' (A.run_aut g (c := Config.init q₀))

theorem reachable_finite [Finite Q] (A : LinearTermRA S Q r) (w : List (S × VecF2)) :
    (A.reachable w).Finite := by
  induction w using List.reverseRecOn with
  | nil =>
    have hsub : A.reachable [] ⊆ Config.init '' A.init := by
      rintro c ⟨q₀, hq₀, hr⟩; cases hr; exact ⟨q₀, hq₀, rfl⟩
    exact (Set.toFinite A.init).image Config.init |>.subset hsub
  | append_singleton u p ih =>
    have hsub : A.reachable (u ++ [p]) ⊆
        ⋃ c ∈ A.reachable u, (fun t : LinearTermRule Q S r =>
          (⟨t.dst, applyUpd c.regs t.upd p.2⟩ : Config Q VecF2 r)) '' A.rules := by
      rintro c' ⟨q₀, hq₀, hr⟩
      obtain ⟨c, h₁, h₂⟩ := run_append_iff.mp hr
      cases h₂ with
      | cons hs hnil =>
        cases hnil
        obtain ⟨t, ht, _, _, hdst, _, hregs⟩ := hs
        exact Set.mem_biUnion ⟨q₀, hq₀, h₁⟩ ⟨t, ht, Config.ext hdst hregs.symm⟩
    exact (ih.biUnion fun c _ => A.rules_finite.image _).subset hsub

/-- Syntactic determinism for `LinearTermRA`: unique initial state, and any two rules from the same
`(src, label)` with jointly satisfiable guards agree in both `upd` and `dst`. -/
def IsDeterministic (A : LinearTermRA S Q r) : Prop :=
  (∃! q, q ∈ A.init) ∧
    ∀ t₁ ∈ A.rules, ∀ t₂ ∈ A.rules,
      t₁.src = t₂.src → t₁.label = t₂.label →
      QFFormula.Satisfiable vecF2Structure (.and t₁.guard t₂.guard) →
      t₁.upd = t₂.upd ∧ t₁.dst = t₂.dst

theorem step_unique_of_isDeterministic {A : LinearTermRA S Q r} (hdet : A.IsDeterministic)
    {c c₁ c₂ : Config Q VecF2 r} {p : S × VecF2}
    (h₁ : A.Step c p c₁) (h₂ : A.Step c p c₂) : c₁ = c₂ := by
  obtain ⟨t₁, ht₁, hsrc₁, hlab₁, hdst₁, hg₁, hregs₁⟩ := h₁
  obtain ⟨t₂, ht₂, hsrc₂, hlab₂, hdst₂, hg₂, hregs₂⟩ := h₂
  have hsat := QFFormula.satisfiable_and_of_evalPartial hg₁ hg₂
  obtain ⟨hupd, hdst⟩ := hdet.2 t₁ ht₁ t₂ ht₂ (hsrc₁.trans hsrc₂.symm) (hlab₁.trans hlab₂.symm) hsat
  exact Config.ext (hdst₁.symm.trans (hdst.trans hdst₂)) (hregs₁.trans (hupd ▸ hregs₂.symm))

theorem reachable_subsingleton_of_isDeterministic {A : LinearTermRA S Q r}
    (hdet : A.IsDeterministic) (w : List (S × VecF2)) :
    (A.reachable w).Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  induction w using List.reverseRecOn generalizing c₁ c₂ with
  | nil =>
    obtain ⟨q₁, hq₁, hr₁⟩ := hc₁
    obtain ⟨q₂, hq₂, hr₂⟩ := hc₂
    cases hr₁; cases hr₂
    obtain ⟨q₀, _, huniq⟩ := hdet.1
    rw [huniq q₁ hq₁, huniq q₂ hq₂]
  | append_singleton u p ih =>
    obtain ⟨q₁, hq₁, hr₁⟩ := hc₁
    obtain ⟨q₂, hq₂, hr₂⟩ := hc₂
    obtain ⟨m₁, hm₁, hl₁⟩ := run_append_iff.mp hr₁
    obtain ⟨m₂, hm₂, hl₂⟩ := run_append_iff.mp hr₂
    cases hl₁ with
    | cons hs₁ hn₁ =>
      cases hn₁
      cases hl₂ with
      | cons hs₂ hn₂ =>
        cases hn₂
        have hm := ih ⟨q₁, hq₁, hm₁⟩ ⟨q₂, hq₂, hm₂⟩
        subst hm
        exact step_unique_of_isDeterministic hdet hs₁ hs₂

/-- Reindexing control states along `e : Q ≃ Q'`. -/
def reindex (e : Q ≃ Q') (A : LinearTermRA S Q r) : LinearTermRA S Q' r where
  init := e '' A.init
  accept := e '' A.accept
  rules := (fun t => ⟨e t.src, t.label, t.guard, t.upd, e t.dst⟩) '' A.rules
  rules_finite := A.rules_finite.image _

theorem language_reindex (e : Q ≃ Q') (A : LinearTermRA S Q r) :
    (A.reindex e).language = A.language := by
  ext w
  constructor
  · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, cf, hr, qf, hqf, hqe⟩
    have h := hr.map (A' := A) (f := fun c => ⟨e.symm c.state, c.regs⟩) (φ := id) <| by
      rintro c p c' ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, hg, hregs⟩
      exact ⟨t, ht, by simp [← hsrc], hlab, by simp [← hdst], hg, hregs⟩
    exact ⟨q₀, hq₀, _, by simpa [Config.init] using h, by simpa [← hqe] using hqf⟩
  · rintro ⟨q₀, hq₀, cf, hr, hacc⟩
    have h := hr.map (A' := A.reindex e) (f := fun c => ⟨e c.state, c.regs⟩) (φ := id) <| by
      rintro c p c' ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
      exact ⟨_, ⟨t, ht, rfl⟩, congrArg e hsrc, hlab, congrArg e hdst, hg, hregs⟩
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, _, by simpa [Config.init] using h, _, hacc, rfl⟩

theorem isDeterministic_reindex (e : Q ≃ Q') {A : LinearTermRA S Q r}
    (hdet : A.IsDeterministic) : (A.reindex e).IsDeterministic := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, fun _ ⟨q, hq, hEq⟩ => hEq ▸ congrArg e (huniq q hq)⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hsrc hlab hsat
    obtain ⟨hu, hd⟩ := hdet.2 t₁ ht₁ t₂ ht₂ (e.injective hsrc) hlab hsat
    exact ⟨hu, congrArg e hd⟩

end LinearTermRA

/-- A data language over `vecF2Structure` is `LinearTermNRA`-recognizable if it is recognized by
some `LinearTermRA` with a positive number of registers and finitely many control states. -/
def IsLinearTermNRARecognizable {S : Type*} (L : Language (S × VecF2)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : LinearTermRA S Q r),
    A.language = L

/-- A data language over `vecF2Structure` is `LinearTermDRA`-recognizable if it is recognized by
some deterministic `LinearTermRA` with a positive number of registers and finitely many control
states. -/
def IsLinearTermDRARecognizable {S : Type*} (L : Language (S × VecF2)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : LinearTermRA S Q r),
    A.IsDeterministic ∧ A.language = L

theorem IsLinearTermDRARecognizable.toNRA {S : Type*} {L : Language (S × VecF2)}
    (h : IsLinearTermDRARecognizable L) : IsLinearTermNRARecognizable L := by
  obtain ⟨r, hr, Q, hQ, A, -, hL⟩ := h
  exact ⟨r, hr, Q, hQ, A, hL⟩

theorem isLinearTermDRARecognizable_of_finite {S Q : Type*} [Finite Q] {r : ℕ} (hr : 0 < r)
    (A : LinearTermRA S Q r) (hdet : A.IsDeterministic) :
    IsLinearTermDRARecognizable A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨r, hr, Fin n, inferInstance, A.reindex e, A.isDeterministic_reindex e hdet,
    A.language_reindex e⟩

/-! ### Faithful embedding of store-only `RegisterAutomaton vecF2Structure` into `LinearTermRA` -/

/-- Translate an optional single-register store `Option (Fin r)` into a parallel `StepExpr` update.
-/
def storeToStepUpd {r : ℕ} : Option (Fin r) → (Fin r → StepExpr r)
  | none => fun j => .keep j
  | some i => fun j => if j = i then .input else .keep j

/-- Embed a standard store-only `RegisterAutomaton vecF2Structure S Q r` into `LinearTermRA S Q r`.
-/
def RegisterAutomaton.toLinearTermRA {S Q : Type*} {r : ℕ}
    (A : RegisterAutomaton vecF2Structure S Q r) : LinearTermRA S Q r where
  init := A.init
  accept := A.accept
  rules := (fun t => ⟨t.src, t.label, t.guard, storeToStepUpd t.store, t.dst⟩) '' A.rules
  rules_finite := A.rules_finite.image _

theorem RegisterAutomaton.language_toLinearTermRA {S Q : Type*} {r : ℕ}
    (A : RegisterAutomaton vecF2Structure S Q r) :
    A.toLinearTermRA.language = A.language := by
  have hupd : ∀ (regs : Fin r → Option VecF2) (st : Option (Fin r)) (x : VecF2),
      LinearTermRA.applyUpd regs (storeToStepUpd st) x = Config.update regs st x := by
    intro regs st x; funext j
    cases st with
    | none => rfl
    | some i =>
      by_cases hij : j = i
      · subst hij; simp [LinearTermRA.applyUpd, storeToStepUpd, StepExpr.eval, Config.update]
      · simp [LinearTermRA.applyUpd, storeToStepUpd, StepExpr.eval, Config.update, hij]
  have hstep : ∀ {c₁ c₂ : Config Q VecF2 r} {p : S × VecF2},
      A.toLinearTermRA.Step c₁ p c₂ ↔ A.Step c₁ p c₂ := by
    simp_all [LinearTermRA.Step, toLinearTermRA, Step]
  have hrun : ∀ {c₁ c₂ : Config Q VecF2 r} {w : List (S × VecF2)},
      A.toLinearTermRA.Run c₁ w c₂ ↔ A.Run c₁ w c₂ := by
    intro c₁ c₂ w
    constructor
    · intro h; induction h with
      | nil _ => exact .nil _
      | cons hs _ ih => exact .cons (hstep.mp hs) ih
    · intro h; induction h with
      | nil _ => exact .nil _
      | cons hs _ ih => exact .cons (hstep.mpr hs) ih
  ext w
  rw [RegisterAutomaton.mem_language_iff]
  change (∃ q₀ ∈ A.init, ∃ cf, A.toLinearTermRA.Run (Config.init q₀) w cf ∧ cf.state ∈ A.accept) ↔ _
  exact ⟨fun ⟨q₀, hq₀, cf, hr, hacc⟩ => ⟨q₀, hq₀, cf, hrun.mp hr, hacc⟩,
    fun ⟨q₀, hq₀, cf, hr, hacc⟩ => ⟨q₀, hq₀, cf, hrun.mpr hr, hacc⟩⟩

theorem IsNRARecognizable.toLinearTermNRA {S : Type*} {L : Language (S × VecF2)}
    (h : IsNRARecognizable vecF2Structure L) : IsLinearTermNRARecognizable L := by
  obtain ⟨r, hr, Q, hQ, A, rfl⟩ := h
  exact ⟨r, hr, Q, hQ, A.toLinearTermRA, A.language_toLinearTermRA⟩

/-! ### Forward direction & Split theorem for `LinearTermRA` -/

/-- Every `LinearTermDRA`-recognizable data language over $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ is
equivariant and has an orbit-finite Myhill–Nerode quotient. -/
theorem orbitFinite_nerodeClass_of_linearTermDRA_vecF2 {S : Type*}
    {L : Language (S × VecF2)} (hDRA : IsLinearTermDRARecognizable L) :
    ∃ hEqv : IsEquivariantLang VecF2Aut L,
      OrbitFinite VecF2Aut VecF2 (Set.univ : Set (DataNerodeClass L hEqv)) := by
  classical
  obtain ⟨r, _, Q, _, A, hdet, rfl⟩ := hDRA
  refine ⟨A.language_equivariant, (orbitFinite_iff_exists_hasAtMostOrbits fun _ =>
    Set.smul_set_univ).mpr ?_⟩
  -- The Nerode class of a word depends only on the configuration it reaches, if any.
  have hquot : ∀ {w c}, c ∈ A.reachable w → A.language.leftQuotient w = A.configLang c :=
    fun {w c} hc => by
      rw [A.leftQuotient_language, Set.eq_singleton_iff_unique_mem.mpr ⟨hc, fun _ h =>
        LinearTermRA.reachable_subsingleton_of_isDeterministic hdet w h hc⟩]
      exact Set.biUnion_singleton _ _
  -- The class of some word satisfying `p`, if there is one.
  let cls (p : List (S × VecF2) → Prop) : DataNerodeClass A.language A.language_equivariant :=
    if h : ∃ w, p w then DataNerodeClass.mkClass h.choose else DataNerodeClass.mkClass []
  have hcls : ∀ {p : List (S × VecF2) → Prop} {w}, p w →
      (∀ w', p w' → A.language.leftQuotient w' = A.language.leftQuotient w) →
      cls p = DataNerodeClass.mkClass w := fun {p w} hw h => by
    have hex : ∃ w, p w := ⟨w, hw⟩
    simp only [cls, hex, ↓reduceDIte]
    exact DataNerodeClass.ext (Quotient.sound (h _ hex.choose_spec))
  obtain ⟨reps, -, -, hcov⟩ := hasAtMostOrbits_config_vecF2 Q r
  refine ⟨_, insert (cls fun w => A.reachable w = ∅) (reps.image fun c => cls (c ∈ A.reachable ·)),
    le_rfl, Set.subset_univ _, fun ⟨q⟩ _ => ?_⟩
  induction q using Quotient.inductionOn with
  | _ w =>
    rcases (A.reachable w).eq_empty_or_nonempty with hw | ⟨c, hc⟩
    · refine ⟨_, Finset.mem_insert_self _ _, 1, (one_smul _ _).trans (hcls hw fun w' hw' => ?_)⟩
      rw [A.leftQuotient_language, A.leftQuotient_language, hw, hw']
    · obtain ⟨c₀, hc₀, g, rfl⟩ := hcov c (Set.mem_univ c)
      obtain ⟨q₀, hq₀, hr⟩ := hc
      have hr₀ : c₀ ∈ A.reachable (actWord g⁻¹ w) := ⟨q₀, hq₀, (A.run_aut g).mp <| by
        rw [actWord_cancel_inv]
        exact hr⟩
      refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc₀), g, ?_⟩
      change g • cls (c₀ ∈ A.reachable ·) = DataNerodeClass.mkClass w
      rw [hcls hr₀ fun w' hw' => (hquot hw').trans (hquot hr₀).symm, DataNerodeClass.smul_mkClass,
        actWord_cancel_inv]

/-! ### Split theorem for complementary `LinearTermRA`s over `(𝔽₂^(ℕ), +, 0)` -/

/-- Let $A$ and $B$ be `LinearTermRA`s with finite state types $Q_1$, $Q_2$ and $r_1$, $r_2$
registers, such that the language of $B$ is the complement of the language of $A$. Then the
Myhill–Nerode quotient of the language of $A$ has at most
$\mathrm{vecF2NerodeOrbitBound}(|Q_1|, r_1, |Q_2|, r_2)$ orbits under
$\mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$. -/
theorem hasAtMostOrbits_nerodeClass_of_complementary_linearTermNras_vecF2
    {S Q₁ Q₂ : Type*} [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ}
    (A : LinearTermRA S Q₁ r₁) (B : LinearTermRA S Q₂ r₂)
    (hcompl : B.language = A.languageᶜ) :
    HasAtMostOrbits VecF2Aut
      (Set.univ : Set (DataNerodeClass A.language A.language_equivariant))
      (vecF2NerodeOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) :=
  hasAtMostOrbits_nerodeClass_of_configLang_cover_vecF2 A.language_equivariant
    A.configLang A.configLang_smul B.configLang B.configLang_smul
    A.reachable A.reachable_finite B.reachable B.reachable_finite
    A.leftQuotient_language (fun v => by rw [← hcompl]; exact B.leftQuotient_language v)

theorem orbitFinite_nerodeClass_of_linearTermNra_and_coNra_vecF2 {S : Type*}
    {L : Language (S × VecF2)}
    (hL : IsLinearTermNRARecognizable L)
    (hLc : IsLinearTermNRARecognizable Lᶜ) :
    ∃ hEqv : IsEquivariantLang VecF2Aut L,
      OrbitFinite VecF2Aut VecF2 (Set.univ : Set (DataNerodeClass L hEqv)) := by
  obtain ⟨r₁, _, Q₁, _, A, hAL⟩ := hL
  obtain ⟨r₂, _, Q₂, _, B, hBL⟩ := hLc
  subst hAL
  refine ⟨A.language_equivariant, ?_⟩
  exact (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr
    ⟨_, hasAtMostOrbits_nerodeClass_of_complementary_linearTermNras_vecF2 A B hBL⟩

/-! ### Synthesizing a `LinearTermDRA` from an orbit-finite Nerode quotient -/

instance instDclNominalSetDataNerodeClassVecF2 {S : Type*} {L : Language (S × VecF2)}
    (hL : IsEquivariantLang VecF2Aut L) :
    DclNominalSet VecF2Aut VecF2 (DataNerodeClass L hL) where
  finiteSupport := fun ⟨q⟩ =>
    Quotient.inductionOn q (fun v => ⟨wordAtoms v, fun g hg => by
      change DataNerodeClass.mkClass (actWord g v) = DataNerodeClass.mkClass v
      rw [actWord_eq_self_of_fix_wordAtoms fun a ha => hg (Finset.mem_coe.mpr ha)]⟩)

/-- For a finite label set $S$, every equivariant data language over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ whose Myhill–Nerode quotient is orbit-finite is recognized by
a deterministic `LinearTermRA` (`IsLinearTermDRARecognizable`). -/
theorem linearTermDRA_of_orbitFinite_nerodeClass_vecF2 {S : Type*} [Finite S]
    {L : Language (S × VecF2)} (hL : IsEquivariantLang VecF2Aut L)
    (hOF : OrbitFinite VecF2Aut VecF2 (Set.univ : Set (DataNerodeClass L hL))) :
    IsLinearTermDRARecognizable L := by
  classical
  let _ : DclNominalSet VecF2Aut VecF2 (DataNerodeClass L hL) :=
    instDclNominalSetDataNerodeClassVecF2 hL
  let sys := VecF2.modClosureSystem_vecF2
  let nzSupp (q : DataNerodeClass L hL) : Finset VecF2 := (sys.clSupp q).erase 0
  have hclSupp_isSub : ∀ q : DataNerodeClass L hL, VecF2.IsSubspace2 (sys.clSupp q) :=
    fun q => VecF2.addSpan_eq_self_iff.mp (sys.isClosed_clSupp q)
  have hnz_smul : ∀ (g : VecF2Aut) (q : DataNerodeClass L hL),
      nzSupp (g • q) = (nzSupp q).image (g • ·) := by
    intro g q
    ext y
    simp only [nzSupp, sys.clSupp_smul, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hy0, x, hx, rfl⟩
      refine ⟨x, ⟨fun hx0 => hy0 (hx0 ▸ VecF2.aut_zero g), hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      exact ⟨fun h0 => hx0 (MulAction.injective g (h0.trans (VecF2.aut_zero g).symm)), x, hx, rfl⟩
  let q_init := DataNerodeClass.mkClass (L := L) (hL := hL) []
  have hnz_init : nzSupp q_init = ∅ := by
    have hsup0 : MulAction.Supports VecF2Aut ((∅ : Finset VecF2) : Set VecF2) q_init :=
      fun _ _ => rfl
    have hsub : sys.clSupp q_init ⊆ VecF2.addSpan ∅ := sys.clSupp_subset_cl hsup0
    have hspan0 : VecF2.addSpan ∅ = {0} := by
      ext v; simp [VecF2.addSpan]
    exact (Finset.erase_eq_empty_iff _ _).mpr (Finset.subset_singleton_iff.mp (hspan0 ▸ hsub))
  have hnz_step : ∀ (q : DataNerodeClass L hL) (s : S) (x : VecF2)
      {w : VecF2}, w ∈ nzSupp (q.step (s, x)) →
      w ∈ nzSupp q ∨ w = x ∨ ∃ u ∈ nzSupp q, w = u + x := by
    intro q s x w hw
    have hw_ne0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    have hw_cl : w ∈ sys.clSupp (q.step (s, x)) := (Finset.mem_erase.mp hw).2
    have hstep_sup : MulAction.Supports VecF2Aut
        ((insert x (sys.clSupp q) : Finset VecF2) : Set VecF2) (q.step (s, x)) := by
      intro g hg
      have hgx : g • x = x := hg (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      have hgq : g • q = q := sys.clSupp_supports q g fun {u} hu =>
        hg (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hu)))
      change g • DataNerodeClass.step q (s, x) = DataNerodeClass.step q (s, x)
      rw [← DataNerodeClass.step_equivariant]
      change DataNerodeClass.step (g • q) (s, g • x) = _
      rw [hgq, hgx]
    have hsub := sys.clSupp_subset_cl hstep_sup hw_cl
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hsub
    have hT_sub : T ⊆ insert x (sys.clSupp q) := Finset.mem_powerset.mp hT
    by_cases hxT : x ∈ T
    · have hsum : (∑ v ∈ T, v) = (∑ v ∈ T.erase x, v) + x := by
        conv_lhs => rw [← Finset.insert_erase hxT]
        rw [Finset.sum_insert (Finset.notMem_erase x T), add_comm]
      have hu_mem : (∑ v ∈ T.erase x, v) ∈ sys.clSupp q :=
        (hclSupp_isSub q).sum_mem _ id fun v hv =>
          (Finset.mem_insert.mp (hT_sub (Finset.erase_subset x T hv))).resolve_left
            (Finset.mem_erase.mp hv).1
      by_cases hu0 : (∑ v ∈ T.erase x, v) = 0
      · right; left; rw [hsum, hu0, zero_add]
      · right; right; exact ⟨_, Finset.mem_erase.mpr ⟨hu0, hu_mem⟩, hsum⟩
    · left
      refine Finset.mem_erase.mpr ⟨hw_ne0, (hclSupp_isSub q).sum_mem _ id fun v hv => ?_⟩
      exact (Finset.mem_insert.mp (hT_sub hv)).resolve_left (fun hEq => hxT (hEq ▸ hv))
  -- Finite set of orbit representatives containing `q_init`.
  obtain ⟨_, ⟨oreps₀, _, _, horeps₀_cov⟩⟩ :=
    (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mp hOF
  let reps : Finset (DataNerodeClass L hL) := insert q_init oreps₀
  have hreps_cov : ∀ q : DataNerodeClass L hL, ∃ o ∈ reps, ∃ g : VecF2Aut, g • o = q := by
    intro q
    obtain ⟨o, ho, g, rfl⟩ := horeps₀_cov q (Set.mem_univ q)
    exact ⟨o, Finset.mem_insert_of_mem ho, g, rfl⟩
  let Q_syn := {o // o ∈ reps}
  let q₀ : Q_syn := ⟨q_init, Finset.mem_insert_self _ _⟩
  let d (o : Q_syn) : ℕ := (nzSupp o.1).card
  let R : ℕ := max 1 (reps.sup fun q => (nzSupp q).card)
  have hR_pos : 0 < R := Nat.lt_of_lt_of_le (by decide) (le_max_left 1 _)
  have hd_le : ∀ o : Q_syn, d o ≤ R := fun o =>
    (Finset.le_sup (f := fun q => (nzSupp q).card) o.2).trans (le_max_right 1 _)
  let enum (o : Q_syn) : Fin (d o) ≃ ↥(nzSupp o.1) :=
    (Fintype.equivFinOfCardEq (by simp [d])).symm
  let vec (o : Q_syn) (k : Fin (d o)) : VecF2 := (enum o k).1
  let regIdx (o : Q_syn) (k : Fin (d o)) : Fin R := ⟨k.1, lt_of_lt_of_le k.2 (hd_le o)⟩
  have hvec_mem : ∀ o k, vec o k ∈ nzSupp o.1 := fun o k => (enum o k).2
  have hvec_ne0 : ∀ o k, vec o k ≠ 0 := fun o k => (Finset.mem_erase.mp (hvec_mem o k)).1
  have hvec_inj : ∀ o, Function.Injective (vec o) := fun o _ _ h =>
    (enum o).injective (Subtype.ext h)
  let canonRegs (o : Q_syn) : Fin R → Option VecF2 := fun i =>
    if hi : i.1 < d o then some (vec o ⟨i.1, hi⟩) else none
  have hcanon_q₀ : canonRegs q₀ = (Config.init q₀).regs := by
    funext i
    simp [canonRegs, d, q₀, hnz_init, Config.init]
  have hcanon_regIdx : ∀ o k, canonRegs o (regIdx o k) = some (vec o k) := fun o k => by
    simp [canonRegs, regIdx, k.2]
  -- Three input cases per `(o, s)`: zero (`0`), register hit (`vec o k`), or fresh.
  let InputCase (o : Q_syn) := Unit ⊕ Fin (d o) ⊕ Unit
  let freshCoord (o : Q_syn) : ℕ := ((sys.clSupp o.1).biUnion Finsupp.support).sup id + 1
  let freshVec (o : Q_syn) : VecF2 := VecF2.stdBasis (freshCoord o)
  have hfreshVec_notMem : ∀ o : Q_syn, freshVec o ∉ sys.clSupp o.1 := by
    intro o hmem
    have h1 : freshCoord o ∈ (freshVec o).support :=
      Finsupp.mem_support_iff.mpr (by simp [freshVec, VecF2.stdBasis])
    have h2 : freshCoord o ≤ ((sys.clSupp o.1).biUnion Finsupp.support).sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨freshVec o, hmem, h1⟩)
    dsimp [freshCoord] at h2
    omega
  let repInput (o : Q_syn) : InputCase o → VecF2
    | .inl () => 0
    | .inr (.inl k) => vec o k
    | .inr (.inr ()) => freshVec o
  -- Base guard on `o`: all `r_{regIdx o k}` are defined, nonzero, and pairwise distinct.
  let nzGuards (o : Q_syn) : List (QFFormula VecF2Sig R) :=
    (List.finRange (d o)).map fun k => .neg (.rel .zero ![some (regIdx o k)])
  let neqGuards (o : Q_syn) : List (QFFormula VecF2Sig R) :=
    (List.finRange (d o)).flatMap fun k₁ =>
      ((List.finRange (d o)).filter (· ≠ k₁)).map fun k₂ =>
        .neg (.eq (some (regIdx o k₁)) (some (regIdx o k₂)))
  let inputGuards (o : Q_syn) : InputCase o → List (QFFormula VecF2Sig R)
    | .inl () => [.rel .zero ![none]]
    | .inr (.inl k) => [.eq none (some (regIdx o k))]
    | .inr (.inr ()) =>
        .neg (.rel .zero ![none]) ::
          (List.finRange (d o)).map fun k => .neg (.eq none (some (regIdx o k)))
  let caseGuard (o : Q_syn) (ic : InputCase o) : QFFormula VecF2Sig R :=
    QFFormula.conjList (nzGuards o ++ neqGuards o ++ inputGuards o ic)
  -- Evaluation of `caseGuard o ic` at total register contents `reg` and input `x`.
  have hcase_iff : ∀ (o : Q_syn) (ic : InputCase o) (reg : Fin R → VecF2) (x : VecF2),
      QFFormula.evalTotal vecF2Structure reg x (caseGuard o ic) ↔
        ((∀ k, reg (regIdx o k) ≠ 0) ∧
          ∀ k₁ k₂, k₂ ≠ k₁ → reg (regIdx o k₁) ≠ reg (regIdx o k₂)) ∧
        match ic with
        | .inl () => x = 0
        | .inr (.inl k) => x = reg (regIdx o k)
        | .inr (.inr ()) => x ≠ 0 ∧ ∀ k : Fin (d o), x ≠ reg (regIdx o k) := by
    intro o ic reg x
    rw [QFFormula.evalTotal_conjList, List.forall_mem_append, List.forall_mem_append]
    refine and_congr (and_congr ?_ ?_) ?_
    · simp [nzGuards, QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure]
    · refine ⟨fun h k₁ k₂ hk => h _ (List.mem_flatMap.mpr
        ⟨k₁, List.mem_finRange _, List.mem_map.mpr ⟨k₂, by simpa using hk, rfl⟩⟩), fun h φ hφ => ?_⟩
      obtain ⟨k₁, -, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨k₂, hk, rfl⟩ := List.mem_map.mp hφ
      exact h k₁ k₂ (by simpa using hk)
    · rcases ic with ⟨⟩ | (k | ⟨⟩) <;>
        simp [inputGuards, QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure]
  -- Mutual exclusivity of `caseGuard o ic₁` and `caseGuard o ic₂` for `ic₁ ≠ ic₂`!
  have hnot_sat_ne : ∀ (o : Q_syn) {ic₁ ic₂ : InputCase o}, ic₁ ≠ ic₂ →
      ¬ QFFormula.Satisfiable vecF2Structure (.and (caseGuard o ic₁) (caseGuard o ic₂)) := by
    intro o ic₁ ic₂ hne ⟨reg, x, h₁, h₂⟩
    rw [hcase_iff] at h₁ h₂
    rcases ic₁ with ⟨⟩ | (k₁ | ⟨⟩) <;> rcases ic₂ with ⟨⟩ | (k₂ | ⟨⟩)
    · exact hne rfl
    · exact h₁.1.1 k₂ (h₂.2.symm.trans h₁.2)
    · exact h₂.2.1 h₁.2
    · exact h₁.1.1 k₁ (h₁.2.symm.trans h₂.2)
    · exact h₁.1.2 k₁ k₂ (fun h => hne (h ▸ rfl)) (h₁.2.symm.trans h₂.2)
    · exact h₂.2.2 k₁ h₁.2
    · exact h₁.2.1 h₂.2
    · exact h₁.2.2 k₂ h₂.2
    · exact hne rfl
  -- Evaluation of `caseGuard o ic` at `canonRegs o`!
  have heval_canon_iff : ∀ (o : Q_syn) (x : VecF2) (ic : InputCase o),
      QFFormula.evalPartial vecF2Structure (canonRegs o) x (caseGuard o ic) ↔
        match ic with
        | .inl () => x = 0
        | .inr (.inl k) => x = vec o k
        | .inr (.inr ()) => x ≠ 0 ∧ ∀ k : Fin (d o), x ≠ vec o k := by
    intro o x ic
    have hused : ∀ i ∈ (caseGuard o ic).usedRegs, (canonRegs o i).isSome := by
      intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, regIdx o k = i := by
        rcases ic with ⟨⟩ | (k | ⟨⟩) <;>
          simp [caseGuard, QFFormula.mem_usedRegs_conjList, nzGuards, neqGuards, inputGuards,
            QFFormula.usedRegs, or_and_right, exists_or] at hi <;> tauto
      simp [hcanon_regIdx]
    rw [QFFormula.evalPartial, and_iff_right hused, hcase_iff]
    simp only [hcanon_regIdx, Option.getD_some]
    exact and_iff_right ⟨hvec_ne0 o, fun _ _ h h' => h (hvec_inj o h').symm⟩
  -- Transitivity on fresh inputs fixing `sys.clSupp o.1` pointwise!
  have hex_fresh_fix : ∀ (o : Q_syn) {x₀ : VecF2},
      x₀ ≠ 0 → (∀ k : Fin (d o), x₀ ≠ vec o k) →
      ∃ σ : VecF2Aut, (∀ v ∈ sys.clSupp o.1, σ • v = v) ∧ σ • freshVec o = x₀ := by
    intro o x₀ hx0 hxk
    have hx₀_not : x₀ ∉ sys.clSupp o.1 := by
      intro hx_cl
      have hx_nz : x₀ ∈ nzSupp o.1 := Finset.mem_erase.mpr ⟨hx0, hx_cl⟩
      let k₀ := (enum o).symm ⟨x₀, hx_nz⟩
      have hk₀ : vec o k₀ = x₀ := congrArg Subtype.val ((enum o).apply_symm_apply ⟨x₀, hx_nz⟩)
      exact hxk k₀ hk₀.symm
    let M_top := (((sys.clSupp o.1 ∪ {freshVec o, x₀}).biUnion Finsupp.support).sup id) + 1
    have hvan : ∀ v ∈ sys.clSupp o.1 ∪ {freshVec o, x₀}, v M_top = 0 := by
      intro v hv
      by_contra hne
      have hm : M_top ≤ ((sys.clSupp o.1 ∪ {freshVec o, x₀}).biUnion Finsupp.support).sup id :=
        Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨v, hv, Finsupp.mem_support_iff.mpr hne⟩)
      omega
    obtain ⟨τ₁, hτ₁_fix, hτ₁_fr⟩ := VecF2.exists_aut_move_to_fresh_basis (hclSupp_isSub o.1)
      (hfreshVec_notMem o) (k := M_top)
      (fun u hu => hvan u (Finset.mem_union_left _ hu))
      (hvan _ (Finset.mem_union_right _ (by simp)))
    obtain ⟨τ₂, hτ₂_fix, hτ₂_x₀⟩ := VecF2.exists_aut_move_to_fresh_basis (hclSupp_isSub o.1)
      hx₀_not (k := M_top)
      (fun u hu => hvan u (Finset.mem_union_left _ hu))
      (hvan _ (Finset.mem_union_right _ (by simp)))
    refine ⟨τ₂⁻¹ * τ₁, fun v hv => ?_, ?_⟩
    · rw [mul_smul, hτ₁_fix v hv, inv_smul_eq_iff, hτ₂_fix v hv]
    · rw [mul_smul, hτ₁_fr, inv_smul_eq_iff, hτ₂_x₀]
  -- Transition target `(dstOf o s ic, updOf o s ic)` for each `(o, s, ic)`!
  have hstep_choice : ∀ (o : Q_syn) (s : S) (ic : InputCase o),
      ∃ (o' : Q_syn) (upd : Fin R → StepExpr R) (τ : VecF2Aut),
        τ • o'.1 = o.1.step (s, repInput o ic) ∧
        LinearTermRA.applyUpd (canonRegs o) upd (repInput o ic) = τ • canonRegs o' := by
    intro o s ic
    let b := repInput o ic
    obtain ⟨o'_val, ho'_mem, τ, hτ⟩ := hreps_cov (o.1.step (s, b))
    let o' : Q_syn := ⟨o'_val, ho'_mem⟩
    have hex_expr : ∀ i : Fin R,
        ∃ e : StepExpr R, StepExpr.eval (canonRegs o) b e = (τ • canonRegs o') i := by
      intro i
      change ∃ e : StepExpr R, StepExpr.eval (canonRegs o) b e = Option.map (τ • ·) (canonRegs o' i)
      by_cases hi : i.1 < d o'
      · have hrhs : Option.map (τ • ·) (canonRegs o' i) = some (τ • vec o' ⟨i.1, hi⟩) := by
          simp [canonRegs, hi]
        rw [hrhs]
        let w := τ • vec o' ⟨i.1, hi⟩
        have hw_nz : w ∈ nzSupp (o.1.step (s, b)) := by
          rw [← hτ, hnz_smul]
          exact Finset.mem_image_of_mem _ (hvec_mem o' ⟨i.1, hi⟩)
        rcases hnz_step o.1 s b hw_nz with hw_in | hw_eq | ⟨u, hu_in, hw_sum⟩
        · let k := (enum o).symm ⟨w, hw_in⟩
          have hk : vec o k = w := congrArg Subtype.val ((enum o).apply_symm_apply ⟨w, hw_in⟩)
          refine ⟨.keep (regIdx o k), ?_⟩
          change canonRegs o (regIdx o k) = some w
          rw [hcanon_regIdx, hk]
        · exact ⟨.input, congrArg some hw_eq.symm⟩
        · let k := (enum o).symm ⟨u, hu_in⟩
          have hk : vec o k = u := congrArg Subtype.val ((enum o).apply_symm_apply ⟨u, hu_in⟩)
          refine ⟨.addInput (regIdx o k), ?_⟩
          change (canonRegs o (regIdx o k)).map (· + b) = some w
          rw [hcanon_regIdx, Option.map_some, hk, hw_sum]
      · have hrhs : Option.map (τ • ·) (canonRegs o' i) = none := by simp [canonRegs, hi]
        rw [hrhs]
        exact ⟨.clear, rfl⟩
    choose upd hupd using hex_expr
    exact ⟨o', upd, τ, hτ, funext hupd⟩
  choose dstOf updOf tauOf htauOf hupdOf using hstep_choice
  -- Package all rules over the finite index type `Idx := Σ o : Q_syn, S × InputCase o`.
  let Idx := Σ o : Q_syn, S × InputCase o
  have _ : Finite Q_syn := inferInstance
  have _ : ∀ o : Q_syn, Finite (InputCase o) := fun _ => inferInstance
  have _ : Finite Idx := inferInstance
  let mkRule (idx : Idx) : LinearTermRule Q_syn S R :=
    ⟨idx.1, idx.2.1, caseGuard idx.1 idx.2.2,
      updOf idx.1 idx.2.1 idx.2.2, dstOf idx.1 idx.2.1 idx.2.2⟩
  let A : LinearTermRA S Q_syn R :=
    { init := {q₀}
      accept := {o | o.1 ∈ DataNerodeClass.Accepting L hL}
      rules := Set.range mkRule
      rules_finite := Set.finite_range mkRule }
  -- 1. `A` is syntactically deterministic!
  have hAdet : A.IsDeterministic := by
    refine ⟨⟨q₀, rfl, fun _ h => h⟩, ?_⟩
    rintro _ ⟨⟨o₁, s₁, ic₁⟩, rfl⟩ _ ⟨⟨o₂, s₂, ic₂⟩, rfl⟩ hsrc hlab hsat
    dsimp [mkRule] at hsrc hlab hsat ⊢
    subst hsrc; subst hlab
    by_cases hic : ic₁ = ic₂
    · subst hic; exact ⟨rfl, rfl⟩
    · exact absurd hsat (hnot_sat_ne o₁ hic)
  -- 2. Exact single-step characterization from canonical configurations `g • ⟨o, canonRegs o⟩`!
  have hstep_from_canon : ∀ (o : Q_syn) (g : VecF2Aut) (s : S) (x : VecF2),
      ∃ (o' : Q_syn) (g' : VecF2Aut),
        A.Step (g • ⟨o, canonRegs o⟩) (s, x) (g' • ⟨o', canonRegs o'⟩) ∧
        g' • o'.1 = (g • o.1).step (s, x) := by
    intro o g s x
    let x₀ := g⁻¹ • x
    -- Classify `x₀` into `ic : InputCase o` and pick `σ` fixing `clSupp o.1` with `σ • rep = x₀`:
    have hex_ic : ∃ (ic : InputCase o) (σ : VecF2Aut),
        QFFormula.evalPartial vecF2Structure (canonRegs o) x₀ (caseGuard o ic) ∧
        (∀ v ∈ sys.clSupp o.1, σ • v = v) ∧ σ • repInput o ic = x₀ := by
      by_cases hx0 : x₀ = 0
      · refine ⟨.inl (), 1, (heval_canon_iff o x₀ (.inl ())).mpr hx0,
          fun _ _ => one_smul _ _, by simp [repInput, hx0]⟩
      · by_cases hexk : ∃ k : Fin (d o), x₀ = vec o k
        · obtain ⟨k, hk⟩ := hexk
          refine ⟨.inr (.inl k), 1, (heval_canon_iff o x₀ (.inr (.inl k))).mpr hk,
            fun _ _ => one_smul _ _, by simp [repInput, hk]⟩
        · have hnek : ∀ k : Fin (d o), x₀ ≠ vec o k := fun k h => hexk ⟨k, h⟩
          obtain ⟨σ, hσ_fix, hσ_fr⟩ := hex_fresh_fix o hx0 hnek
          exact ⟨.inr (.inr ()), σ,
            (heval_canon_iff o x₀ (.inr (.inr ()))).mpr ⟨hx0, hnek⟩, hσ_fix, hσ_fr⟩
    obtain ⟨ic, σ, heval₀, hσ_fix, hσ_in⟩ := hex_ic
    have hσ_canon : σ • canonRegs o = canonRegs o := funext fun i => by
      change Option.map (σ • ·) (canonRegs o i) = canonRegs o i
      by_cases hi : i.1 < d o
      · simp only [canonRegs, hi, ↓reduceDIte, Option.map_some]
        exact congrArg some (hσ_fix _ (Finset.erase_subset 0 _ (hvec_mem o ⟨i.1, hi⟩)))
      · simp [canonRegs, hi]
    have hσ_o : σ • o.1 = o.1 := sys.clSupp_supports o.1 σ fun {v} hv =>
      hσ_fix v (Finset.mem_coe.mp hv)
    let o' := dstOf o s ic
    let τ := tauOf o s ic
    have hstep₀ : A.Step ⟨o, canonRegs o⟩ (s, x₀) ((σ * τ) • ⟨o', canonRegs o'⟩) := by
      refine ⟨mkRule ⟨o, s, ic⟩, ⟨⟨o, s, ic⟩, rfl⟩, rfl, rfl, rfl, heval₀, ?_⟩
      change (σ * τ) • canonRegs o' =
        LinearTermRA.applyUpd (canonRegs o) (updOf o s ic) x₀
      rw [← hσ_in, ← hσ_canon, LinearTermRA.applyUpd_smul, hupdOf o s ic, mul_smul]
    have hstep_g : A.Step (g • ⟨o, canonRegs o⟩) (s, x) ((g * σ * τ) • ⟨o', canonRegs o'⟩) := by
      have hx : actLetter g (s, x₀) = (s, x) := Prod.ext rfl (smul_inv_smul g x)
      rw [← hx, mul_assoc, mul_smul]
      exact (A.step_aut g).mpr hstep₀
    refine ⟨o', g * σ * τ, hstep_g, ?_⟩
    calc (g * σ * τ) • o'.1
        = g • (σ • (τ • o'.1)) := by simp [mul_smul]
      _ = g • (σ • (o.1.step (s, repInput o ic))) := by rw [htauOf o s ic]
      _ = g • ((σ • o.1).step (s, σ • repInput o ic)) := by
            rw [← DataNerodeClass.step_equivariant]; rfl
      _ = g • (o.1.step (s, x₀)) := by rw [hσ_o, hσ_in]
      _ = (g • o.1).step (s, x) := by
            rw [← DataNerodeClass.step_equivariant]
            change DataNerodeClass.step (g • o.1) (s, g • x₀) = _
            rw [smul_inv_smul]
  -- 3. By induction on `w`, `A` has a unique reachable configuration along `w`, tracking `[w]_L`!
  have hreach_exact : ∀ w : List (S × VecF2),
      ∃ (o : Q_syn) (g : VecF2Aut),
        A.reachable w = {g • ⟨o, canonRegs o⟩} ∧
        g • o.1 = DataNerodeClass.mkClass w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨q₀, 1, ?_, one_smul _ _⟩
      apply Set.eq_singleton_iff_unique_mem.mpr
      have hmem :
          (1 : VecF2Aut) • (⟨q₀, canonRegs q₀⟩ : Config Q_syn VecF2 R) ∈ A.reachable [] := by
        rw [one_smul]
        have hc : (⟨q₀, canonRegs q₀⟩ : Config Q_syn VecF2 R) = Config.init q₀ :=
          Config.ext rfl hcanon_q₀
        rw [hc]
        exact ⟨q₀, rfl, .nil _⟩
      exact ⟨hmem, fun c hc =>
        LinearTermRA.reachable_subsingleton_of_isDeterministic hAdet [] hc hmem⟩
    | append_singleton u p ih =>
      obtain ⟨o, g, hu_eq, hgo⟩ := ih
      obtain ⟨o', g', hstep, hg'o'⟩ := hstep_from_canon o g p.1 p.2
      have hcu : g • (⟨o, canonRegs o⟩ : Config Q_syn VecF2 R) ∈ A.reachable u := by
        rw [hu_eq]; exact rfl
      obtain ⟨qi, hqi, hrun_u⟩ := hcu
      have hmem' : g' • (⟨o', canonRegs o'⟩ : Config Q_syn VecF2 R) ∈ A.reachable (u ++ [p]) :=
        ⟨qi, hqi, LinearTermRA.run_append_iff.mpr
          ⟨_, hrun_u, .cons (by simpa using hstep) (.nil _)⟩⟩
      refine ⟨o', g', Set.eq_singleton_iff_unique_mem.mpr
        ⟨hmem', fun c hc =>
          LinearTermRA.reachable_subsingleton_of_isDeterministic hAdet _ hc hmem'⟩, ?_⟩
      rw [hg'o', hgo]
      exact DataNerodeClass.step_mkClass u p
  -- 4. Conclude `A.language = L`!
  have hAlang : A.language = L := by
    ext w
    obtain ⟨o, g, hreach_w, hgo⟩ := hreach_exact w
    have hmem_A : w ∈ A.language ↔ ∃ c ∈ A.reachable w, c.state ∈ A.accept := by
      change (∃ qi ∈ A.init, ∃ cf, A.Run (Config.init qi) w cf ∧ cf.state ∈ A.accept) ↔
        ∃ c ∈ A.reachable w, c.state ∈ A.accept
      exact ⟨fun ⟨qi, hqi, cf, hr, hacc⟩ => ⟨cf, ⟨qi, hqi, hr⟩, hacc⟩,
        fun ⟨cf, ⟨qi, hqi, hr⟩, hacc⟩ => ⟨qi, hqi, cf, hr, hacc⟩⟩
    rw [hmem_A, hreach_w]
    simp only [Set.mem_singleton_iff, exists_eq_left, Config.smul_state, A]
    change o.1 ∈ DataNerodeClass.Accepting L hL ↔ w ∈ L
    have hacc_eqv : g • o.1 ∈ DataNerodeClass.Accepting L hL ↔
        o.1 ∈ DataNerodeClass.Accepting L hL := by
      conv_lhs => rw [← DataNerodeClass.accepting_equivariant g]
      exact Set.smul_mem_smul_set_iff
    rw [← hacc_eqv, hgo, DataNerodeClass.mkClass_mem_accepting]
  rw [← hAlang]
  exact isLinearTermDRARecognizable_of_finite hR_pos A hAdet

/-! ### Orbit-finite Nerode characterization and
`LinearTermDRA = LinearTermNRA ∩ co-LinearTermNRA` -/

/-- **Myhill–Nerode characterization of `LinearTermDRA` over $(\mathbb{F}_2^{(\mathbb{N})}, +,
0)$.**
For a finite label set $S$ and an equivariant data language
$L$ over `vecF2Structure`, $L$ is recognized by a deterministic `LinearTermRA` if and only if its
Myhill–Nerode quotient is orbit-finite under $\mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$. -/
theorem linearTermDRA_iff_orbitFinite_nerodeClass_vecF2 {S : Type*} [Finite S]
    {L : Language (S × VecF2)} (hL : IsEquivariantLang VecF2Aut L) :
    IsLinearTermDRARecognizable L ↔
      OrbitFinite VecF2Aut VecF2 (Set.univ : Set (DataNerodeClass L hL)) := by
  refine ⟨fun hDRA => ?_, linearTermDRA_of_orbitFinite_nerodeClass_vecF2 hL⟩
  obtain ⟨_, hOF⟩ := orbitFinite_nerodeClass_of_linearTermDRA_vecF2 hDRA
  exact hOF

/-- For a finite label set $S$, the complement of a `LinearTermDRA`-recognizable data language over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ is `LinearTermDRA`-recognizable. -/
theorem IsLinearTermDRARecognizable.compl {S : Type*} [Finite S] {L : Language (S × VecF2)}
    (h : IsLinearTermDRARecognizable L) : IsLinearTermDRARecognizable Lᶜ := by
  obtain ⟨hEqv, hOF⟩ := orbitFinite_nerodeClass_of_linearTermDRA_vecF2 h
  have hEqv_c : IsEquivariantLang VecF2Aut Lᶜ := by
    rw [isEquivariantLang_iff] at hEqv ⊢
    intro g w; exact not_congr (hEqv g w)
  -- Isomorphism `DataNerodeClass L hEqv ≃ DataNerodeClass Lᶜ hEqv_c`!
  let e : DataNerodeClass L hEqv → DataNerodeClass Lᶜ hEqv_c := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => DataNerodeClass.mkClass (L := Lᶜ) (hL := hEqv_c) v)
      (fun u v huv => DataNerodeClass.ext (Quotient.sound (by
        ext z; exact not_congr ((nerodeRel_iff.mp huv) z))))
      q.toNerode
  have he_eqv : ∀ (g : VecF2Aut) q, e (g • q) = g • e q := by
    rintro g ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ _ => rfl
  have he_surj : e '' Set.univ = Set.univ := by
    ext ⟨q⟩
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    induction q using Quotient.inductionOn with
    | _ v => exact ⟨DataNerodeClass.mkClass v, rfl⟩
  obtain ⟨M, hM⟩ := (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mp hOF
  have hMc := hM.image he_eqv
  rw [he_surj] at hMc
  exact linearTermDRA_of_orbitFinite_nerodeClass_vecF2 hEqv_c
    ((orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr ⟨M, hMc⟩)

/-- **$\mathrm{LinearTermDRA} = \mathrm{LinearTermNRA} \cap \mathrm{coLinearTermNRA}$ over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.**
For a finite label set $S$, a data language $L$ over
`vecF2Structure` is recognized by a deterministic `LinearTermRA` if and only if $L$ and its
complement are both recognized by `LinearTermRA`s with a positive number of registers and finitely
many control states. -/
theorem linearTermDRA_iff_linearTermNra_and_coNra_vecF2 {S : Type*} [Finite S]
    {L : Language (S × VecF2)} :
    IsLinearTermDRARecognizable L ↔
      IsLinearTermNRARecognizable L ∧ IsLinearTermNRARecognizable Lᶜ := by
  refine ⟨fun h => ⟨h.toNRA, h.compl.toNRA⟩, fun ⟨hL, hLc⟩ => ?_⟩
  obtain ⟨hEqv, hOF⟩ := orbitFinite_nerodeClass_of_linearTermNra_and_coNra_vecF2 hL hLc
  exact linearTermDRA_of_orbitFinite_nerodeClass_vecF2 hEqv hOF

/-- **$\mathrm{NRA} \cap \mathrm{coNRA} \subseteq \mathrm{LinearTermDRA}$ over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.**
For a finite label set $S$, if a data language $L$ over
`vecF2Structure` and its complement are both NRA-recognizable (`IsNRARecognizable`), then $L$ and
its complement are both recognized by deterministic `LinearTermRA`s. The deterministic automaton may
store $r_j + x$ in a register, whereas a `RegisterAutomaton` stores only input letters. -/
theorem exists_linearTermDRA_of_nra_and_coNra_vecF2 {S : Type*} [Finite S]
    {L : Language (S × VecF2)}
    (hL : IsNRARecognizable vecF2Structure L)
    (hLc : IsNRARecognizable vecF2Structure Lᶜ) :
    IsLinearTermDRARecognizable L ∧ IsLinearTermDRARecognizable Lᶜ := by
  have hDRA := linearTermDRA_iff_linearTermNra_and_coNra_vecF2.mpr
    ⟨hL.toLinearTermNRA, hLc.toLinearTermNRA⟩
  exact ⟨hDRA, hDRA.compl⟩

/-! ### Strict separation of `LinearTermDRA` from store-only `NRA` and failure of relational
homogeneity on `(𝔽₂^(ℕ), +, 0)` -/

section FourSumSeparation

/-- The additive map sending `v` to the vector with coordinates `v` at `0, …, 3` and `0`
elsewhere. -/
private noncomputable def ofFin4 : (Fin 4 → ZMod 2) →+ VecF2 :=
  ∑ k : Fin 4, (Finsupp.singleAddHom k.1).comp (Pi.evalAddMonoidHom _ k)

private theorem ofFin4_injective : Function.Injective ofFin4 := fun v w h => funext fun k => by
  simpa [ofFin4, Finsupp.single_apply, Fin.val_inj] using DFunLike.congr_fun h k.1

/-- The coordinates of `quad b i` at `0, …, 3`: those of `e₀ + e₁ + e₂` if `i = 3` and `b = true`,
and those of `eᵢ` otherwise. -/
private def quadCoord (b : Bool) (i k : Fin 4) : ZMod 2 :=
  if i = 3 ∧ b then if k = 3 then 0 else 1 else if k = i then 1 else 0

/-- The basis vectors `e₀, e₁, e₂` followed by `e₀ + e₁ + e₂` (`b = true`) or `e₃` (`b = false`). -/
private noncomputable def quad (b : Bool) (i : Fin 4) : VecF2 := ofFin4 (quadCoord b i)

private theorem quad_inj {b : Bool} {i j : Fin 4} : quad b i = quad b j ↔ i = j := by
  rw [quad, quad, ofFin4_injective.eq_iff]
  decide +revert

/-- `quad true` and `quad false` satisfy the same equations `xᵢ + xⱼ = xₖ`. -/
private theorem quad_add_iff (i j k : Fin 4) : quad true i + quad true j = quad true k ↔
    quad false i + quad false j = quad false k := by
  simp only [quad, ← map_add, ofFin4_injective.eq_iff]
  decide +revert

private theorem quad_eq_of_ne {i : Fin 4} (hi : i ≠ 3) : quad true i = quad false i :=
  congrArg ofFin4 (by decide +revert)

private theorem quad_sum (b : Bool) : quad b 0 + quad b 1 + quad b 2 = quad true 3 := by
  simp only [quad, ← map_add, ofFin4_injective.eq_iff]
  decide +revert

private theorem quad_last_ne : quad true 3 ≠ quad false 3 :=
  ofFin4_injective.ne (by decide)

/-- **`vecF2Structure` is not homogeneous.** Some partial isomorphism of
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ defined on a finite set does not extend to an automorphism
(`¬ Homogeneous vecF2Structure`). -/
theorem not_homogeneous_vecF2Structure : ¬ Homogeneous vecF2Structure := by
  intro hHom
  have hdiag : SameDiagram vecF2Structure (quad true) (quad false) := by
    refine ⟨fun i j => quad_inj.trans quad_inj.symm, fun k R args => ?_⟩
    cases R <;> grind [vecF2Structure, quad_add_iff]
  obtain ⟨π, hπ⟩ := hHom.exists_relAut_of_sameDiagram hdiag
  have hπ' : ∀ i, π • quad true i = quad false i := congrFun hπ
  refine quad_last_ne ?_
  rw [← hπ' 3, ← quad_sum true, VecF2.aut_add, VecF2.aut_add, hπ', hπ', hπ', quad_sum, quad_sum]

/-- The data language over `Unit × VecF2` of the words of length $4$ whose input vectors
$v_1, v_2, v_3, v_4$ satisfy $v_1 + v_2 + v_3 + v_4 = 0$. -/
def fourSumZeroLang : Language (Unit × VecF2) :=
  {w | ∃ v₁ v₂ v₃ v₄ : VecF2,
    w = [((), v₁), ((), v₂), ((), v₃), ((), v₄)] ∧ v₁ + v₂ + v₃ + v₄ = 0}

/-- Deterministic 1-register `LinearTermRA` recognizing `fourSumZeroLang`. -/
def fourSumZeroDRA : LinearTermRA Unit (Fin 6) 1 where
  init := {0}
  accept := {4}
  rules :=
    { ⟨0, (), .top, fun _ => .input, 1⟩,
      ⟨1, (), .top, fun _ => .addInput 0, 2⟩,
      ⟨2, (), .top, fun _ => .addInput 0, 3⟩,
      ⟨3, (), .eq none (some 0), fun _ => .clear, 4⟩,
      ⟨3, (), .neg (.eq none (some 0)), fun _ => .clear, 5⟩,
      ⟨4, (), .top, fun _ => .clear, 5⟩,
      ⟨5, (), .top, fun _ => .clear, 5⟩ }
  rules_finite := by simp

theorem fourSumZeroDRA_isDeterministic : fourSumZeroDRA.IsDeterministic := by
  refine ⟨⟨0, rfl, fun _ h => h⟩, ?_⟩
  rintro t₁ ht₁ t₂ ht₂ hsrc _ ⟨reg, x, hg₁, hg₂⟩
  rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind [QFFormula.evalTotal]

theorem fourSumZeroDRA_language : fourSumZeroDRA.language = fourSumZeroLang := by
  ext w
  change (∃ q₀ ∈ fourSumZeroDRA.init, ∃ cf,
    fourSumZeroDRA.Run (Config.init q₀) w cf ∧ cf.state ∈ fourSumZeroDRA.accept) ↔
    w ∈ fourSumZeroLang
  constructor
  · rintro ⟨q₀, hq₀, cf, hr, hacc⟩
    rw [show q₀ = (0 : Fin 6) from hq₀] at hr
    have hacc4 : cf.state = 4 := hacc
    -- Unroll up to 5 steps from `(0, none)`:
    have hstep_from : ∀ {s : Fin 6} {rg : Fin 1 → Option VecF2} {p : Unit × VecF2}
        {c' : Config (Fin 6) VecF2 1},
        fourSumZeroDRA.Step ⟨s, rg⟩ p c' →
        match s with
        | 0 => c' = ⟨1, fun _ => some p.2⟩
        | 1 => c' = ⟨2, fun _ => (rg 0).map (· + p.2)⟩
        | 2 => c' = ⟨3, fun _ => (rg 0).map (· + p.2)⟩
        | 3 => (rg 0 = some p.2 ∧ c' = ⟨4, fun _ => none⟩) ∨ c'.state = 5
        | 4 => c'.state = 5
        | 5 => c'.state = 5 := by
      intro s rg p c' ⟨t, ht, hsrc, _, hdst, hg, hregs⟩
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> subst hsrc
      · exact Config.ext hdst.symm hregs
      · exact Config.ext hdst.symm (hregs.trans (funext fun i => by fin_cases i; rfl))
      · exact Config.ext hdst.symm (hregs.trans (funext fun i => by fin_cases i; rfl))
      · left
        have hdef : (rg 0).isSome := hg.1 0 (by
          simp [QFFormula.usedRegs])
        obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hdef
        have htot : p.2 = (rg 0).getD p.2 := hg.2
        rw [hval] at htot
        exact ⟨hval.trans (congrArg some htot.symm), Config.ext hdst.symm hregs⟩
      · right; exact hdst.symm
      · exact hdst.symm
      · exact hdst.symm
    have h5 : ∀ {u : List (Unit × VecF2)} {c c' : Config (Fin 6) VecF2 1}, c.state = 5 →
        fourSumZeroDRA.Run c u c' → c'.state ≠ 4 := by
      intro u
      induction u with
      | nil => intro c c' hc h; rw [← LinearTermRA.run_nil_iff.mp h, hc]; decide
      | cons p u ih =>
        rintro ⟨s, rg⟩ c' rfl h
        obtain ⟨cm, hs, h⟩ := LinearTermRA.run_cons_iff.mp h
        exact ih (hstep_from hs) h
    have hne : ∀ {s : Fin 6} {rg : Fin 1 → Option VecF2} {w : List (Unit × VecF2)}, s ≠ 4 →
        fourSumZeroDRA.Run ⟨s, rg⟩ w cf → ∃ v w', w = ((), v) :: w' ∧
          ∃ c, fourSumZeroDRA.Step ⟨s, rg⟩ ((), v) c ∧ fourSumZeroDRA.Run c w' cf := by
      intro s rg w hs h
      cases w with
      | nil => exact absurd ((congrArg _ (LinearTermRA.run_nil_iff.mp h)).trans hacc4) hs
      | cons p w => exact ⟨p.2, w, rfl, LinearTermRA.run_cons_iff.mp h⟩
    obtain ⟨v₁, w, rfl, c, hs, hr⟩ := hne (by decide) hr
    obtain rfl := hstep_from hs
    obtain ⟨v₂, w, rfl, c, hs, hr⟩ := hne (by decide) hr
    obtain rfl := hstep_from hs
    obtain ⟨v₃, w, rfl, c, hs, hr⟩ := hne (by decide) hr
    obtain rfl := hstep_from hs
    obtain ⟨v₄, w, rfl, c, hs, hr⟩ := hne (by decide) hr
    rcases hstep_from hs with ⟨hEq, rfl⟩ | hc
    · cases w with
      | nil =>
        simp only [Option.map_some, Option.some.injEq] at hEq
        exact ⟨v₁, v₂, v₃, v₄, rfl, by rw [← hEq, VecF2.add_self_vec]⟩
      | cons p w =>
        obtain ⟨c, hs, hr⟩ := LinearTermRA.run_cons_iff.mp hr
        exact absurd hacc4 (h5 (hstep_from hs) hr)
    · exact absurd hacc4 (h5 hc hr)
  · rintro ⟨v₁, v₂, v₃, v₄, rfl, hsum⟩
    have hv4 : v₄ = v₁ + v₂ + v₃ := by
      have h1 : (v₁ + v₂ + v₃) + (v₁ + v₂ + v₃ + v₄) = (v₁ + v₂ + v₃) + 0 :=
        congrArg ((v₁ + v₂ + v₃) + ·) hsum
      rw [add_zero, VecF2.add_cancel_left] at h1
      exact h1
    refine ⟨0, rfl, ⟨4, fun _ => none⟩, ?_, rfl⟩
    have htop_ev : ∀ (rg : Fin 1 → Option VecF2) (v : VecF2),
        QFFormula.evalPartial vecF2Structure rg v .top :=
      fun _ _ => ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩
    have hs : ∀ {t}, t ∈ fourSumZeroDRA.rules → ∀ {rg : Fin 1 → Option VecF2} {v : VecF2},
        QFFormula.evalPartial vecF2Structure rg v t.guard → fourSumZeroDRA.Step ⟨t.src, rg⟩ ((), v)
          ⟨t.dst, LinearTermRA.applyUpd rg t.upd v⟩ :=
      fun ht _ _ h => ⟨_, ht, rfl, rfl, rfl, h, rfl⟩
    exact .cons (hs (.inl rfl) (htop_ev _ v₁)) <| .cons (hs (.inr (.inl rfl)) (htop_ev _ v₂)) <|
      .cons (hs (.inr (.inr (.inl rfl))) (htop_ev _ v₃)) <|
      .cons (hs (.inr (.inr (.inr (.inl rfl)))) ⟨fun _ _ => rfl, hv4⟩) (.nil _)

/-- `fourSumZeroLang` is recognized by a deterministic `LinearTermRA`
(`IsLinearTermDRARecognizable`). -/
theorem isLinearTermDRARecognizable_fourSumZeroLang :
    IsLinearTermDRARecognizable fourSumZeroLang := by
  rw [← fourSumZeroDRA_language]
  exact isLinearTermDRARecognizable_of_finite (by decide)
    fourSumZeroDRA fourSumZeroDRA_isDeterministic

/-- `fourSumZeroLang` is not recognized by any register automaton over `vecF2Structure` with a
positive number of registers and finitely many control states
(`¬ IsNRARecognizable vecF2Structure fourSumZeroLang`). -/
theorem not_isNRARecognizable_fourSumZeroLang :
    ¬ IsNRARecognizable vecF2Structure fourSumZeroLang := by
  rintro ⟨r, _, Q, _, A, hAL⟩
  let u3 : List (Unit × VecF2) := [((), quad false 0), ((), quad false 1), ((), quad false 2)]
  have hw_good : u3 ++ [((), quad true 3)] ∈ A.language := by
    rw [hAL]
    exact ⟨_, _, _, _, rfl, by rw [quad_sum, VecF2.add_self_vec]⟩
  rw [RegisterAutomaton.mem_language_iff] at hw_good
  obtain ⟨q₀, hq₀, cf, hrun4, hacc⟩ := hw_good
  obtain ⟨c₃, hrun3, hlast⟩ := RegisterAutomaton.run_append_iff.mp hrun4
  cases hlast with
  | cons hstep4 hnil4 =>
    cases hnil4
    -- Every atom in `c₃.regs` came from `u3`, so is `quad true j = quad false j` for some `j`.
    have hatoms_sub : ∀ {c₀ c₁ : Config Q VecF2 r} {v : List (Unit × VecF2)}, A.Run c₀ v c₁ →
        (∀ i, ∀ a, c₀.regs i = some a → ∃ j, a = quad true j ∧ a = quad false j) →
        (∀ p ∈ v, ∃ j, p.2 = quad true j ∧ p.2 = quad false j) →
        ∀ i, ∀ a, c₁.regs i = some a → ∃ j, a = quad true j ∧ a = quad false j := by
      intro c₀ c₁ v hr
      induction hr with
      | nil _ => intro h0 _; exact h0
      | @cons c₀ cm c₁ p v hs _ ih =>
        intro h0 hv
        refine ih (fun i a hmi => ?_) (fun q hq => hv q (List.mem_cons_of_mem _ hq))
        obtain ⟨t, -, -, -, -, -, hregs⟩ := hs
        rw [hregs] at hmi
        cases hst : t.store with
        | none => exact h0 i a (by simpa [Config.update, hst] using hmi)
        | some j =>
          rw [hst, Config.update, Function.update_apply] at hmi
          split_ifs at hmi
          · exact Option.some.inj hmi ▸ hv p List.mem_cons_self
          · exact h0 i a hmi
    have hquad : ∀ j, j ≠ 3 → ∃ k, quad false j = quad true k ∧ quad false j = quad false k :=
      fun j hj => ⟨j, (quad_eq_of_ne hj).symm, rfl⟩
    have hc₃ : ∀ i, ∀ a, c₃.regs i = some a → ∃ j, a = quad true j ∧ a = quad false j :=
      hatoms_sub hrun3 (fun _ _ h => nomatch h) (by
        simp only [u3, List.forall_mem_cons]
        exact ⟨hquad 0 (by decide), hquad 1 (by decide), hquad 2 (by decide), by simp⟩)
    -- So `quad true 3` and `quad false 3` satisfy the same formulas over `c₃.regs` whose registers
    -- are all defined.
    have hvar : ∀ v : Option (Fin r), (∀ i ∈ v.toFinset, (c₃.regs i).isSome) → ∃ j, ∀ b,
        QFFormula.evalVar (fun i => (c₃.regs i).getD (quad b 3)) (quad b 3) v = quad b j := by
      intro v hv
      cases v with
      | none => exact ⟨3, fun _ => rfl⟩
      | some i =>
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hv i (by simp))
        obtain ⟨j, h₁, h₂⟩ := hc₃ i a ha
        exact ⟨j, fun b => by cases b <;> simpa [QFFormula.evalVar, ha]⟩
    have heval_iff : ∀ φ : QFFormula VecF2Sig r,
        (∀ i ∈ φ.usedRegs, (c₃.regs i).isSome) → (QFFormula.evalTotal vecF2Structure
            (fun i => (c₃.regs i).getD (quad true 3)) (quad true 3) φ ↔
          QFFormula.evalTotal vecF2Structure
            (fun i => (c₃.regs i).getD (quad false 3)) (quad false 3) φ) := by
      intro φ
      induction φ with
      | top => intro _; rfl
      | bot => intro _; rfl
      | neg ψ ih => intro hd; exact not_congr (ih hd)
      | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ =>
        grind [QFFormula.usedRegs, QFFormula.evalTotal]
      | eq v₁ v₂ =>
        intro hd
        obtain ⟨j₁, h₁⟩ := hvar v₁ fun i hi => hd i (Finset.mem_union_left _ hi)
        obtain ⟨j₂, h₂⟩ := hvar v₂ fun i hi => hd i (Finset.mem_union_right _ hi)
        simp only [QFFormula.evalTotal, h₁, h₂, quad_inj]
      | rel R args =>
        intro hd
        choose j hj using fun m => hvar (args m) fun i hi =>
          hd i (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hi⟩)
        cases R <;> grind [QFFormula.evalTotal, vecF2Structure, quad_add_iff]
    -- Fire the exact same 4th-step transition `t` on `((), quad false 3)`!
    obtain ⟨t, ht, hsrc, hlab, hdst, hg_s3, _⟩ := hstep4
    have hg_e3 : QFFormula.evalPartial vecF2Structure c₃.regs (quad false 3) t.guard :=
      ⟨hg_s3.1, (heval_iff t.guard hg_s3.1).mp hg_s3.2⟩
    let cf' : Config Q VecF2 r := ⟨t.dst, Config.update c₃.regs t.store (quad false 3)⟩
    have hstep4' : A.Step c₃ ((), quad false 3) cf' := ⟨t, ht, hsrc, hlab, rfl, hg_e3, rfl⟩
    have hrun4' : A.Run (Config.init q₀) (u3 ++ [((), quad false 3)]) cf' :=
      RegisterAutomaton.run_append_iff.mpr ⟨c₃, hrun3, .cons hstep4' (.nil _)⟩
    have hw_bad : u3 ++ [((), quad false 3)] ∈ fourSumZeroLang := by
      rw [← hAL, RegisterAutomaton.mem_language_iff]
      exact ⟨q₀, hq₀, cf', hrun4', show t.dst ∈ A.accept from hdst.symm ▸ hacc⟩
    obtain ⟨v₁, v₂, v₃, v₄, hEq_w, hsum0⟩ := hw_bad
    simp only [u3, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and,
      and_true] at hEq_w
    rcases hEq_w with ⟨rfl, rfl, rfl, rfl⟩
    have h := VecF2.add_cancel_right (quad true 3) (quad false 3)
    rw [← quad_sum false, hsum0, zero_add, quad_sum] at h
    exact quad_last_ne h.symm

end FourSumSeparation

end Cslib.Automata.Register
