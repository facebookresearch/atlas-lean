/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite-state model checking for CTL
-/
module

public import CSLibExt.Logics.CTL.Basic
public import MathlibExt.Order.FixedPoints.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Finite-state model checking for CTL

A decision procedure for CTL satisfaction on finite labelled transition
systems, continuing `CSLibExt.Logics.CTL.Basic`.  For every formula `φ`,
`sat lts valuation φ` computes the finite set of states satisfying `φ`,
and `mem_sat` proves membership in that set equivalent to `Satisfies`.
The existential until and globally fragments are computed by iterating
their monotone `Finset` functionals `Fintype.card State` times from `∅`
respectively `Finset.univ`; the iteration has stabilized by then, by a
cardinality argument on the strictly monotone chain (`Finset.lfpFin_fixed`,
`Finset.gfpFin_fixed`), and a bridge lemma identifies the finite iterates with
the iterates of the predicate functionals whose fixed points
`existsUntil_eq_lfp` and `Satisfies.existsGlobally_eq_gfp` characterize
satisfaction.

The universal until fragment is computed through the deadlock-correct
duality `Satisfies.forallUntil_iff_not`: on systems with deadlocked
states, `A[φ U ψ]` is the negation of `EG ¬ψ` and of
`E[¬ψ U (¬ψ ∧ (¬φ ∨ ¬EX ⊤))]`, where the `¬EX ⊤` disjunct catches finite
maximal paths ending at a deadlock before reaching `ψ`.  The classical
translation without that disjunct is unsound at deadlocks (see the
documentation of `CSLibExt.Logics.CTL.Basic`).

No CTL and no model checker exists upstream in `leanprover/cslib` at the
pinned revision `5b56df99362532c46e1175381fbbdd755bd56030` (its `Logics`
directory has HML, LinearLogic, Modal, and Propositional only), so this
file is new with `CSLibExt`, as is `Basic`.

The correctness proof `mem_sat` depends on `Classical.choice`, inherited
from the greatest-fixed-point characterization of `EG` in `Basic` and
from the construction of a maximal path in `exists_maximalPath`.  The
algorithm `sat` itself is computable under the stated decidability
hypotheses, and `check` packages it as a `Bool`-valued decision
procedure with a `Decidable` instance for `Satisfies`.
-/

@[expose] public section

namespace Cslib
namespace CTL

section Duality

variable {State Label Atom : Type*}
variable {lts : LTS State Label}
variable {valuation : State → Atom → Prop}

/-- **Every state starts a maximal path.** In a labelled transition system, for every state $s$
there is an infinite run $s_0, s_1, s_2, \dots$ with $s_0 = s$, or there are a sequence of states
$s_0, s_1, s_2, \dots$ with $s_0 = s$ and a $k$ such that $s_0, \dots, s_k$ is a finite run of
length $k$ and $s_k$ is deadlocked, that is, has no outgoing transition.

The proof iterates a chosen successor function and uses the axiom of choice. -/
theorem exists_maximalPath (s : State) :
    (∃ ss, ss 0 = s ∧ lts.OmegaRun ss) ∨
      (∃ ss k, ss 0 = s ∧ lts.FiniteRun ss k ∧
        ∀ label t, ¬lts.Tr (ss k) label t) := by
  by_cases hdead : ∃ t, lts.CanReach s t ∧ ∀ label u, ¬lts.Tr t label u
  · obtain ⟨t, hreach, hdead⟩ := hdead
    obtain ⟨ss, k, h0, rfl, hrun⟩ := LTS.exists_finiteRun_of_canReach hreach
    exact .inr ⟨ss, k, h0, hrun, hdead⟩
  · -- With no reachable deadlock, reachability is a post-fixed point of the EG functional.
    push Not at hdead
    let V : State → Unit → Prop := fun x _ => lts.CanReach s x
    have hle : lts.CanReach s ≤ (Satisfies.existsGloballyOrderHom lts V (.atom ())).gfp := by
      apply OrderHom.le_gfp
      intro x hx
      obtain ⟨label, u, hu⟩ := hdead x hx
      exact ⟨hx, label, u, hu, hx.trans ⟨[label], .single lts hu⟩⟩
    obtain ⟨ss, h0, hrun, -⟩ := (congrFun (Satisfies.existsGlobally_eq_gfp (.atom ())) s).mpr
      (hle s (LTS.CanReach.refl _ _))
    exact .inl ⟨ss, h0, hrun⟩

namespace Satisfies

/-- **Deadlocked states are exactly those satisfying ¬EX ⊤.** A state $s$ of a labelled transition
system satisfies the CTL formula $\neg\mathsf{EX}\,\top$, under any valuation of the atoms, if and
only if $s$ is deadlocked: there is no label $a$ and state $t$ with a transition from $s$ to $t$
labelled $a$. -/
theorem not_existsNext_top_iff {s : State} :
    Satisfies lts valuation s (.not (.existsNext .top)) ↔
      ∀ label t, ¬lts.Tr s label t := by
  simp

/-- **Bad target of the deadlock-correct until duality.** Let $\varphi$ and $\psi$ be CTL
formulas, and write $t \models \chi$ when the state $t$ of a labelled transition system satisfies
the formula $\chi$ under a given valuation of the atoms. Then
$t \models \neg\psi \land (\neg\varphi \lor \neg\mathsf{EX}\,\top)$ if and only if
$t \not\models \psi$ and either $t \not\models \varphi$ or $t$ is deadlocked, that is, there is no
label $a$ and state $u$ with a transition from $t$ to $u$ labelled $a$. -/
theorem forallUntil_bad_iff {φ ψ : Formula Atom} {t : State} :
    Satisfies lts valuation t
        (.and (.not ψ) (Formula.or (.not φ) (.not (.existsNext .top)))) ↔
      ¬Satisfies lts valuation t ψ ∧
        (¬Satisfies lts valuation t φ ∨
          ∀ label u, ¬lts.Tr t label u) := by
  rw [and_iff, or_iff, not_existsNext_top_iff, not_iff, not_iff]

/-- **One-step unfolding of universal until, forward direction.** Let $\varphi$ and $\psi$ be CTL
formulas, and write $s \models \chi$ when the state $s$ of a labelled transition system satisfies
the formula $\chi$ under a given valuation of the atoms. If
$s \models \mathsf{A}[\varphi \mathbin{\mathsf{U}} \psi]$, then either $s \models \psi$, or
$s \models \varphi$, $s$ has at least one outgoing transition, and every state $t$ reached from $s$
by a single transition with any label satisfies
$t \models \mathsf{A}[\varphi \mathbin{\mathsf{U}} \psi]$. -/
theorem forallUntil_expansion_forward {s : State} {φ ψ : Formula Atom}
    (hAU : Satisfies lts valuation s (.forallUntil φ ψ)) :
    Satisfies lts valuation s ψ ∨
      (Satisfies lts valuation s φ ∧ (∃ label t, lts.Tr s label t) ∧
        ∀ label t, lts.Tr s label t →
          Satisfies lts valuation t (.forallUntil φ ψ)) := by
  refine or_iff_not_imp_left.2 fun hψ => ⟨?_, ?_, fun label t hstep => ⟨?_, ?_⟩⟩
  · obtain ⟨ss, j, rfl, hψj, hφj⟩ : ∃ (ss : ℕ → State) (j : ℕ), ss 0 = s ∧
        Satisfies lts valuation (ss j) ψ ∧ ∀ i, i < j → Satisfies lts valuation (ss i) φ := by
      obtain ⟨ss, h0, hrun⟩ | ⟨ss, k, h0, hrun, hdead⟩ := exists_maximalPath (lts := lts) s
      · obtain ⟨j, hj⟩ := hAU.1 ss h0 hrun
        exact ⟨ss, j, h0, hj⟩
      · obtain ⟨j, -, hj⟩ := hAU.2 ss k h0 hrun hdead
        exact ⟨ss, j, h0, hj⟩
    exact hφj 0 (Nat.pos_of_ne_zero fun h => hψ (h ▸ hψj))
  · by_contra! hcon
    exact hψ ((forallUntil_deadlock hcon).mp hAU)
  · -- Prepend the transition to an infinite run. The witness for ψ cannot be at index zero.
    rintro ss rfl hrun
    obtain ⟨_ | k, hψk, hφk⟩ := hAU.1 (fun | 0 => s | i + 1 => ss i) rfl
      (fun | 0 => ⟨label, hstep⟩ | i + 1 => hrun i)
    · exact absurd hψk hψ
    · exact ⟨k, hψk, fun j hj => hφk (j + 1) (Nat.succ_lt_succ hj)⟩
  · -- Prepending to a finite maximal run preserves its deadlocked endpoint.
    rintro ss k rfl hrun hdead
    obtain ⟨_ | j, hjk, hψj, hφj⟩ := hAU.2 (fun | 0 => s | i + 1 => ss i) (k + 1) rfl
      (fun | 0, _ => ⟨label, hstep⟩ | i + 1, hi => hrun i (Nat.lt_of_succ_lt_succ hi)) hdead
    · exact absurd hψj hψ
    · exact ⟨j, Nat.le_of_succ_le_succ hjk, hψj, fun i hi => hφj (i + 1) (Nat.succ_lt_succ hi)⟩

/-- Let $s_0, s_1, s_2, \dots$ be a finite run of length $k$ with $s_0 = s$. If $\psi$ fails at
$s_i$ for every $i < k$ and $\varphi$ fails at $s_j$ for some $j < k$, then
$s \models \mathsf{E}[\neg\psi \mathbin{\mathsf{U}} (\neg\psi \land (\neg\varphi \lor
\neg\mathsf{EX}\,\top))]$. -/
private theorem existsUntil_bad_of_finiteRun {s : State} {φ ψ : Formula Atom}
    {ss : ℕ → State} {k : ℕ} (h0 : ss 0 = s) (hrun : lts.FiniteRun ss k)
    (hnoψ : ∀ i, i < k → ¬Satisfies lts valuation (ss i) ψ)
    (hnotall : ¬∀ j, j < k → Satisfies lts valuation (ss j) φ) :
    Satisfies lts valuation s
      (.existsUntil (.not ψ)
        (.and (.not ψ) (Formula.or (.not φ) (.not (.existsNext .top))))) := by
  push Not at hnotall
  obtain ⟨j, hjk, hnotφ⟩ := hnotall
  refine ⟨ss, j, h0, LTS.finiteRun_mono hrun hjk.le, ?_, ?_⟩
  · exact forallUntil_bad_iff.mpr ⟨hnoψ j hjk, Or.inl hnotφ⟩
  · intro i hi
    exact hnoψ i (by omega)

/-- **Deadlock-correct duality for universal until.** Let $\varphi$ and $\psi$ be CTL formulas,
and write $s \models \chi$ when the state $s$ of a labelled transition system satisfies the
formula $\chi$ under a given valuation of the atoms. Then
$s \models \mathsf{A}[\varphi \mathbin{\mathsf{U}} \psi]$ if and only if neither
$s \models \mathsf{E}[\neg\psi \mathbin{\mathsf{U}} (\neg\psi \land (\neg\varphi \lor
\neg\mathsf{EX}\,\top))]$ nor $s \models \mathsf{EG}\,\neg\psi$.

Here $\neg\mathsf{EX}\,\top$ holds exactly at the deadlocked states, those with no outgoing
transition. So $\mathsf{A}[\varphi \mathbin{\mathsf{U}} \psi]$ fails at $s$ exactly when some
infinite run starting at $s$ stays in $\neg\psi$ forever, or some finite run starting at $s$ stays
in $\neg\psi$ up to a $\neg\psi$-state at which $\varphi$ fails or which is deadlocked. -/
theorem forallUntil_iff_not {s : State} {φ ψ : Formula Atom} :
    Satisfies lts valuation s (.forallUntil φ ψ) ↔
      ¬(Satisfies lts valuation s
          (.existsUntil (.not ψ)
            (.and (.not ψ)
              (Formula.or (.not φ) (.not (.existsNext .top))))) ∨
        Satisfies lts valuation s (.existsGlobally (.not ψ))) := by
  classical
  constructor
  · rintro hAU (⟨ss, k, rfl, hrun, hχk, hside⟩ | ⟨ss, h0, hrun, hall⟩)
    · have hprop : ∀ i, i ≤ k → Satisfies lts valuation (ss i) (.forallUntil φ ψ) := by
        intro i hi
        induction i with
        | zero => exact hAU
        | succ i ih =>
            obtain ⟨label, hstep⟩ := hrun i hi
            obtain ⟨-, -, hnext⟩ :=
              (forallUntil_expansion_forward (ih (Nat.le_of_succ_le hi))).resolve_left (hside i hi)
            exact hnext label _ hstep
      obtain ⟨hnotψk, hbad⟩ := forallUntil_bad_iff.mp hχk
      obtain ⟨hφk, ⟨label, t, hstep⟩, -⟩ :=
        (forallUntil_expansion_forward (hprop k le_rfl)).resolve_left hnotψk
      exact hbad.elim (· hφk) fun hdead => hdead label t hstep
    · obtain ⟨k, hψk, -⟩ := hAU.1 ss h0 hrun
      exact hall k hψk
  · intro hnot
    refine ⟨fun ss h0 hrun => ?_, fun ss k h0 hrun hdead => ?_⟩ <;>
      by_contra hcon <;> refine hnot ?_
    · by_cases hex : ∃ i, Satisfies lts valuation (ss i) ψ
      · exact .inl (existsUntil_bad_of_finiteRun h0 (LTS.omegaRun_finiteRun hrun)
          (fun i => Nat.find_min hex) fun hall => hcon ⟨_, Nat.find_spec hex, hall⟩)
      · exact .inr ⟨ss, h0, hrun, not_exists.1 hex⟩
    · by_cases hex : ∃ i, i ≤ k ∧ Satisfies lts valuation (ss i) ψ
      · obtain ⟨hle, hψ⟩ := Nat.find_spec hex
        exact .inl (existsUntil_bad_of_finiteRun h0 (LTS.finiteRun_mono hrun hle)
          (fun i hi h => Nat.find_min hex hi ⟨hi.le.trans hle, h⟩)
          fun hall => hcon ⟨_, hle, hψ, hall⟩)
      · have hψ : ∀ i, i ≤ k → ¬Satisfies lts valuation (ss i) ψ := fun i hi h => hex ⟨i, hi, h⟩
        exact .inl ⟨ss, k, h0, hrun, forallUntil_bad_iff.mpr ⟨hψ k le_rfl, .inr hdead⟩,
          fun i hi => hψ i hi.le⟩

/-- **Congruence of existential until in its target.** In a labelled transition system with a
valuation of atoms, let $\rho$, $\alpha$ and $\beta$ be CTL formulas such that every state
satisfies $\alpha$ if and only if it satisfies $\beta$. Then every state $s$ satisfies
$\mathsf{E}[\rho \,\mathsf{U}\, \alpha]$ if and only if it satisfies
$\mathsf{E}[\rho \,\mathsf{U}\, \beta]$. -/
theorem existsUntil_congr {ρ α β : Formula Atom}
    (h : ∀ t, Satisfies lts valuation t α ↔ Satisfies lts valuation t β)
    {s : State} :
    Satisfies lts valuation s (.existsUntil ρ α) ↔
      Satisfies lts valuation s (.existsUntil ρ β) := by
  simp only [existsUntil_iff, h]

/-- **Deadlock-correct duality for AF.** In a labelled transition system with a valuation of
atoms, let $\varphi$ be a CTL formula. A state $s$ satisfies $\mathsf{AF}\,\varphi$ if and only
if $s$ satisfies neither $\mathsf{E}[\neg\varphi \,\mathsf{U}\, (\neg\varphi \wedge
\neg\mathsf{EX}\,\top)]$ nor $\mathsf{EG}\,\neg\varphi$.

This is the case $\mathsf{A}[\top \,\mathsf{U}\, \varphi]$ of the duality for universal until.
The formula $\neg\mathsf{EX}\,\top$ holds exactly at deadlocked states, so the first disjunct
catches finite maximal paths that end at a deadlock without reaching $\varphi$. -/
theorem forallFinally_iff_not {s : State} {φ : Formula Atom} :
    Satisfies lts valuation s φ.forallFinally ↔
      ¬(Satisfies lts valuation s
          (.existsUntil (.not φ)
            (.and (.not φ) (.not (.existsNext .top)))) ∨
        Satisfies lts valuation s (.existsGlobally (.not φ))) := by
  rw [Formula.forallFinally, forallUntil_iff_not]
  simp [or_iff]

/-- **Existential next via the predecessor operator.** In a labelled transition system with a
valuation of atoms, let $\varphi$ be a CTL formula and write $\mathrm{Sat}(\varphi)$ for the set
of states satisfying $\varphi$. A state $s$ satisfies $\mathsf{EX}\,\varphi$ if and only if $s$
belongs to the existential predecessor set of $\mathrm{Sat}(\varphi)$, that is, some transition
leads from $s$ to a state satisfying $\varphi$. -/
theorem existsNext_iff_preExists {s : State} {φ : Formula Atom} :
    Satisfies lts valuation s (.existsNext φ) ↔
      PreExists lts (fun t => Satisfies lts valuation t φ) s := Iff.rfl

/-- **The existential-until functional.** In a labelled transition system with a valuation of
atoms, let $\varphi$ and $\psi$ be CTL formulas. The existential-until functional sends a set $Z$
of states to the set of states $s$ such that either $s$ satisfies $\psi$, or $s$ satisfies
$\varphi$ and some transition leads from $s$ to a state in $Z$.

Its least fixed point is the set of states satisfying $\mathsf{E}[\varphi \,\mathsf{U}\, \psi]$. -/
def existsUntilFun (lts : LTS State Label)
    (valuation : State → Atom → Prop) (φ ψ : Formula Atom)
    (Z : State → Prop) : State → Prop :=
  fun s => Satisfies lts valuation s ψ ∨
    (Satisfies lts valuation s φ ∧ PreExists lts Z s)

theorem existsUntilFun_mono (lts : LTS State Label)
    (valuation : State → Atom → Prop) (φ ψ : Formula Atom) :
    Monotone (existsUntilFun lts valuation φ ψ) :=
  fun _ _ hle _ => .imp_right fun ⟨hφ, label, t, hstep, hZ⟩ => ⟨hφ, label, t, hstep, hle t hZ⟩

/-- **The existential-until functional as a monotone map.** In a labelled transition system with
a valuation of atoms, let $\varphi$ and $\psi$ be CTL formulas. The map sending a set $Z$ of
states to the set of states $s$ such that either $s$ satisfies $\psi$, or $s$ satisfies $\varphi$
and some transition leads from $s$ to a state in $Z$, is monotone for inclusion; this is that
map, regarded as an order-preserving map on sets of states. -/
def existsUntilOrderHom (lts : LTS State Label)
    (valuation : State → Atom → Prop) (φ ψ : Formula Atom) :
    (State → Prop) →o (State → Prop) :=
  ⟨existsUntilFun lts valuation φ ψ,
    existsUntilFun_mono lts valuation φ ψ⟩

/-- **Existential until as a least fixed point.** In a labelled transition system with a
valuation of atoms, let $\varphi$ and $\psi$ be CTL formulas, write $\mathrm{Sat}(\chi)$ for the
set of states satisfying a formula $\chi$, and write $\mathrm{Pre}_\exists(Z)$ for the set of
states having a transition into a set $Z$ of states. Then the set of states satisfying
$\mathsf{E}[\varphi \,\mathsf{U}\, \psi]$ is the least fixed point of the monotone map
$Z \mapsto \mathrm{Sat}(\psi) \cup (\mathrm{Sat}(\varphi) \cap \mathrm{Pre}_\exists(Z))$ on sets
of states.

One inclusion is Park induction via the one-step expansion of
$\mathsf{E}[\varphi \,\mathsf{U}\, \psi]$; the other is induction on the length of the
witnessing finite run, unfolding the fixed point once per step. -/
theorem existsUntil_eq_lfp (φ ψ : Formula Atom) :
    (fun s => Satisfies lts valuation s (.existsUntil φ ψ)) =
      (existsUntilOrderHom lts valuation φ ψ).lfp := by
  refine le_antisymm ?_ (OrderHom.lfp_le _ fun s hs => existsUntil_expansion.mpr hs)
  rintro s ⟨ss, k, rfl, hrun, hψ, hφ⟩
  induction k generalizing ss with
  | zero =>
      rw [← OrderHom.map_lfp]
      exact .inl hψ
  | succ n ih =>
      rw [← OrderHom.map_lfp]
      obtain ⟨label, hstep⟩ := hrun 0 n.succ_pos
      refine .inr ⟨hφ 0 n.succ_pos, label, ss 1, hstep, ih (Semantics.shiftSeq ss 1) ?_ hψ ?_⟩
      · exact LTS.finiteRun_shift (by rwa [Nat.add_comm])
      · exact fun j hj => hφ (j + 1) (Nat.succ_lt_succ hj)

end Satisfies

end Duality

section Checker

variable {State Label Atom : Type*}

variable [Fintype State]

variable [Fintype Label] {lts : LTS State Label}
  {valuation : State → Atom → Prop}
variable [∀ s μ t, Decidable (lts.Tr s μ t)]

/-- **Finite existential predecessor set.** Let a labelled transition system have finitely many
states and finitely many labels, with decidable transitions. For a finite set $Z$ of states, its
existential predecessor set is the finite set of states $s$ for which there are a label $a$ and a
state $t \in Z$ with a transition from $s$ to $t$ labelled $a$.

It agrees with the existential predecessor operator applied to membership in $Z$. -/
def preExistsFin (lts : LTS State Label)
    [∀ s μ t, Decidable (lts.Tr s μ t)] (Z : Finset State) :
    Finset State :=
  Finset.univ.filter (fun s => ∃ μ, ∃ t ∈ Z, lts.Tr s μ t)

theorem mem_preExistsFin {Z : Finset State} {s : State} :
    s ∈ preExistsFin lts Z ↔ PreExists lts (fun t => t ∈ Z) s := by
  simp [preExistsFin, PreExists, and_comm]

theorem preExistsFin_mono {Z₁ Z₂ : Finset State} (h : Z₁ ⊆ Z₂) :
    preExistsFin lts Z₁ ⊆ preExistsFin lts Z₂ := by
  intro s hs
  rw [mem_preExistsFin] at hs ⊢
  obtain ⟨μ, t, hstep, ht⟩ := hs
  exact ⟨μ, t, hstep, h ht⟩

variable [DecidableEq State]

/-- **Finite existential-until set.** Let $\mathcal{T}$ be a labelled transition system with
finitely many states and finitely many labels, decidable transitions and decidable equality of
states, and let $A$ and $B$ be sets of states. For a set $Z$ of states write
$\mathrm{Pre}_\exists(Z)$ for the set of states having a transition into $Z$. The
existential-until set with side set $A$ and target set $B$ is obtained by applying the map
$Z \mapsto B \cup (A \cap \mathrm{Pre}_\exists(Z))$ to the empty set $n$ times, where $n$ is the
number of states.

Since this map is monotone, the iteration has stabilized after $n$ steps and the result is its
least fixed point. -/
def eUntilFin (lts : LTS State Label)
    [∀ s μ t, Decidable (lts.Tr s μ t)] (A B : Finset State) :
    Finset State :=
  Finset.lfpFin (fun Z => B ∪ (A ∩ preExistsFin lts Z))

/-- **Finite existential-globally set.** Let $\mathcal{T}$ be a labelled transition system with
finitely many states and finitely many labels, decidable transitions and decidable equality of
states, and let $A$ be a set of states. For a set $Z$ of states write
$\mathrm{Pre}_\exists(Z)$ for the set of states having a transition into $Z$. The
existential-globally set of $A$ is obtained by applying the map
$Z \mapsto A \cap \mathrm{Pre}_\exists(Z)$ to the set of all states $n$ times, where $n$ is the
number of states.

Since this map is monotone, the iteration has stabilized after $n$ steps and the result is its
greatest fixed point. -/
def eGloballyFin (lts : LTS State Label)
    [∀ s μ t, Decidable (lts.Tr s μ t)] (A : Finset State) :
    Finset State :=
  Finset.gfpFin (fun Z => A ∩ preExistsFin lts Z)

theorem eUntilFin_fun_mono (lts : LTS State Label)
    [∀ s μ t, Decidable (lts.Tr s μ t)] (A B : Finset State) :
    Monotone (fun Z => B ∪ (A ∩ preExistsFin lts Z)) := by
  intro Z₁ Z₂ hZ
  exact Finset.union_subset_union (Finset.Subset.refl _)
    (Finset.inter_subset_inter (Finset.Subset.refl _)
      (preExistsFin_mono hZ))

theorem eGloballyFin_fun_mono (lts : LTS State Label)
    [∀ s μ t, Decidable (lts.Tr s μ t)] (A : Finset State) :
    Monotone (fun Z => A ∩ preExistsFin lts Z) := by
  intro Z₁ Z₂ hZ
  exact Finset.inter_subset_inter (Finset.Subset.refl _)
    (preExistsFin_mono hZ)

/-- **Correctness of the finite fixed-point computation of EU.** Let a labelled transition system
have finitely many states and finitely many labels, with decidable transitions and decidable
equality of states, and fix a valuation of the atoms. For a finite set $Z$ of states let
$\mathrm{Pre}_\exists(Z)$ be the set of states with a transition into $Z$, and for finite sets
$A$ and $B$ of states let $\mathrm{EU}_{\mathrm{fin}}(A, B)$ be the least fixed point of
$Z \mapsto B \cup (A \cap \mathrm{Pre}_\exists(Z))$, computed by finite iteration. Let $\varphi$
and $\psi$ be CTL formulas and $A$ and $B$ finite sets of states such that a state lies in $A$
exactly when it satisfies $\varphi$, and lies in $B$ exactly when it satisfies $\psi$. Then every
state $s$ lies in $\mathrm{EU}_{\mathrm{fin}}(A, B)$ if and only if $s$ satisfies
$\mathsf{E}[\varphi \mathbin{\mathsf{U}} \psi]$. -/
theorem mem_eUntilFin_iff {A B : Finset State} {φ ψ : Formula Atom}
    (hA : ∀ t, t ∈ A ↔ Satisfies lts valuation t φ)
    (hB : ∀ t, t ∈ B ↔ Satisfies lts valuation t ψ) (s : State) :
    s ∈ eUntilFin lts A B ↔
      Satisfies lts valuation s (.existsUntil φ ψ) :=
  (Finset.mem_lfpFin_iff_lfp (eUntilFin_fun_mono lts A B)
    (Satisfies.existsUntilFun_mono lts valuation φ ψ)
    (fun Z t => by simp [Satisfies.existsUntilFun, hA, hB, mem_preExistsFin]) s).trans
    (iff_of_eq (congrFun (Satisfies.existsUntil_eq_lfp φ ψ) s)).symm

/-- **Correctness of the finite fixed-point computation of EG.** Let a labelled transition system
have finitely many states and finitely many labels, with decidable transitions and decidable
equality of states, and fix a valuation of the atoms. For a finite set $Z$ of states let
$\mathrm{Pre}_\exists(Z)$ be the set of states with a transition into $Z$, and for a finite set
$A$ of states let $\mathrm{EG}_{\mathrm{fin}}(A)$ be the greatest fixed point of
$Z \mapsto A \cap \mathrm{Pre}_\exists(Z)$, computed by finite iteration. Let $\varphi$ be a CTL
formula and $A$ a finite set of states such that a state lies in $A$ exactly when it satisfies
$\varphi$. Then every state $s$ lies in $\mathrm{EG}_{\mathrm{fin}}(A)$ if and only if $s$
satisfies $\mathsf{EG}\,\varphi$. -/
theorem mem_eGloballyFin_iff {A : Finset State} {φ : Formula Atom}
    (hA : ∀ t, t ∈ A ↔ Satisfies lts valuation t φ) (s : State) :
    s ∈ eGloballyFin lts A ↔
      Satisfies lts valuation s (.existsGlobally φ) :=
  (Finset.mem_gfpFin_iff_gfp (eGloballyFin_fun_mono lts A)
    (Satisfies.existsGloballyFun_mono lts valuation φ)
    (fun Z t => by simp [Satisfies.existsGloballyFun, hA, mem_preExistsFin]) s).trans
    (iff_of_eq (congrFun (Satisfies.existsGlobally_eq_gfp φ) s)).symm

variable [∀ s a, Decidable (valuation s a)]

/-- The set of states satisfying a CTL formula in a finite system,
computed by structural recursion: atoms by filtering the valuation,
`EX` by `preExistsFin`, `EU` and `EG` by the finite fixed points
`eUntilFin` and `eGloballyFin`, and `AU` by complementing the
deadlock-correct duality of `Satisfies.forallUntil_iff_not` (the
bad-target set is built from the complement sets of the subformulas
and `preExistsFin lts Finset.univ`, the set of non-deadlocked
states). -/
def sat (lts : LTS State Label)
    (valuation : State → Atom → Prop)
    [∀ s μ t, Decidable (lts.Tr s μ t)]
    [∀ s a, Decidable (valuation s a)] :
    Formula Atom → Finset State
  | .atom a => Finset.univ.filter (fun s => valuation s a)
  | .top => Finset.univ
  | .not φ => Finset.univ \ sat lts valuation φ
  | .and φ ψ => sat lts valuation φ ∩ sat lts valuation ψ
  | .existsNext φ => preExistsFin lts (sat lts valuation φ)
  | .existsUntil φ ψ =>
      eUntilFin lts (sat lts valuation φ) (sat lts valuation ψ)
  | .existsGlobally φ => eGloballyFin lts (sat lts valuation φ)
  | .forallUntil φ ψ =>
      let satφ := sat lts valuation φ
      let satψ := sat lts valuation ψ
      let notψ := Finset.univ \ satψ
      let badTarget := notψ ∩
        ((Finset.univ \ satφ) ∪
          (Finset.univ \ preExistsFin lts Finset.univ))
      Finset.univ \
        (eUntilFin lts notψ badTarget ∪ eGloballyFin lts notψ)

/-- **Correctness of the CTL model checker.** Let a labelled transition system have finitely many
states and finitely many labels, with decidable transitions and decidable equality of states, and
let the valuation of the atoms be decidable. For every CTL formula $\varphi$ and every state $s$,
the state $s$ lies in the set $\mathrm{sat}(\varphi)$ computed by the model checker if and only if
$s$ satisfies $\varphi$.

The proof is by induction on $\varphi$. The temporal cases use the correctness of the finite
fixed-point computations of $\mathsf{EU}$ and $\mathsf{EG}$, and the $\mathsf{AU}$ case also
identifies the computed bad-target set with the states satisfying the bad-target formula. -/
theorem mem_sat {φ : Formula Atom} {s : State} :
    s ∈ sat lts valuation φ ↔ Satisfies lts valuation s φ := by
  induction φ generalizing s with
  | atom a => simp [sat]
  | top => simp [sat]
  | not φ ih => simp [sat, ih]
  | and φ ψ ihφ ihψ => simp [sat, ihφ, ihψ]
  | existsNext φ ih => simp [sat, mem_preExistsFin, PreExists, ih]
  | existsUntil φ ψ ihφ ihψ => exact mem_eUntilFin_iff (fun _ => ihφ) (fun _ => ihψ) s
  | existsGlobally φ ih => exact mem_eGloballyFin_iff (fun _ => ih) s
  | forallUntil φ ψ ihφ ihψ =>
      have hA : ∀ t, t ∈ Finset.univ \ sat lts valuation ψ ↔
          Satisfies lts valuation t (.not ψ) := fun t => by simp [ihψ]
      have hbad : ∀ t, t ∈ (Finset.univ \ sat lts valuation ψ) ∩
            ((Finset.univ \ sat lts valuation φ) ∪
              (Finset.univ \ preExistsFin lts Finset.univ)) ↔
          Satisfies lts valuation t
            (.and (.not ψ) (Formula.or (.not φ) (.not (.existsNext .top)))) := fun t => by
        rw [Satisfies.forallUntil_bad_iff]
        simp [ihφ, ihψ, mem_preExistsFin, PreExists]
      rw [Satisfies.forallUntil_iff_not, ← mem_eUntilFin_iff hA hbad, ← mem_eGloballyFin_iff hA]
      simp [sat]

/-- **The CTL model checker as a Boolean decision procedure.** Let $\mathcal{T}$ be a labelled
transition system with finitely many states and finitely many labels, decidable transitions and
decidable equality of states, and let $V$ be a decidable valuation of atoms at states. For a state
$s$ and a CTL formula $\varphi$, the model checker returns true exactly when $s$ belongs to the
set of states that the satisfaction-set algorithm computes for $\varphi$ in $\mathcal{T}$ under
$V$. -/
def check (lts : LTS State Label)
    (valuation : State → Atom → Prop)
    [∀ s μ t, Decidable (lts.Tr s μ t)]
    [∀ s a, Decidable (valuation s a)] (s : State)
    (φ : Formula Atom) : Bool :=
  decide (s ∈ sat lts valuation φ)

theorem check_iff {s : State} {φ : Formula Atom} :
    check lts valuation s φ = true ↔ Satisfies lts valuation s φ :=
  decide_eq_true_iff.trans mem_sat

/-- Satisfaction in a finite, decidable system is decidable, by
`mem_sat`. -/
instance {s : State} {φ : Formula Atom} :
    Decidable (Satisfies lts valuation s φ) :=
  decidable_of_iff (s ∈ sat lts valuation φ) mem_sat

end Checker

end CTL
end Cslib
