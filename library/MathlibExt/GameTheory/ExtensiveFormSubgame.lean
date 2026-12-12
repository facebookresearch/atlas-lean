/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Occurrences and subgame roots of finite extensive-form games

A node of an `ExtensiveFormGame` is represented by its history from the root, an
`Occurrence`, and not by the subtree hanging below it: two histories can reach equal subtrees
or equal payoffs and still be different nodes. A terminal history `Leaf` determines a terminal
occurrence, and distinct terminal histories give distinct occurrences.

Two decision occurrences lie in the same information cell when they carry the same player
and information-set label. An occurrence `r` other than the root is a subgame root when

* if `r` is a decision occurrence, no other occurrence has its information label
  (*singleton entry*); chance and terminal occurrences have no label, so this condition is vacuous;
* no information cell is cut: every cell-mate of an occurrence below `r` is again below `r`.

Following the usual convention, the whole game is a subgame, so the root qualifies
unconditionally. The two conditions are independent: a cell repeated along a single path
can satisfy the second without the first, and a singleton entry can lead into a cell shared
with a history outside its subtree. In a perfect-information tree every occurrence is a
subgame root. A pure profile is subgame perfect when it is a Nash equilibrium of the
strategic form of every subgame; complete plans are indexed by information sets, so the
restriction of a plan to a subgame is the plan itself.

A pure profile induces a law on terminal payoff vectors, computed node by node; when that law
is a point mass, it gives every player's strategic-form payoff.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994,
  Definitions 97.1–97.2 (subgames and subgame perfect equilibrium for extensive games with
  perfect information, where every history starts a subgame).
* R. Gibbons, *A Primer in Game Theory* (1992), §2.4.B, pp. 122–123: a proper subgame with
  a player decision at its root starts at a singleton cell, includes all its successors and
  cuts no cell. Gibbons excludes the whole game by convention. Here we include it, and also
  allow a continuation at a chance node or terminal leaf, as in `PerfectInfoChanceGame`.
  These latter nodes have no player information cell: a non-root chance node qualifies exactly
  when it cuts no cell, and a terminal leaf always qualifies.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-- A node occurrence of `t`: the root (`none`, or the unit at a terminal tree), or a first
branch together with an occurrence in the selected child. -/
def Occurrence : ExtensiveFormGame ι I A → Type w
  | .terminal _ => PUnit
  | .chance _ next => Option (Σ a, Occurrence (next a))
  | .decision _ _ next => Option (Σ a, Occurrence (next a))

/-- There are finitely many occurrences when each action type is finite. -/
noncomputable instance instFintypeOccurrence [∀ i h, Fintype (A i h)]
    (t : ExtensiveFormGame ι I A) : Fintype t.Occurrence := by
  induction t with
  | terminal _ => exact inferInstanceAs (Fintype PUnit)
  | chance _ next ih =>
    let _ : ∀ a, Fintype (next a).Occurrence := ih
    exact inferInstanceAs (Fintype (Option (Σ a, (next a).Occurrence)))
  | decision i h next ih =>
    let _ : ∀ a, Fintype (next a).Occurrence := ih
    exact inferInstanceAs (Fintype (Option (Σ a : A i h, (next a).Occurrence)))

/-- The empty history. -/
def root : (t : ExtensiveFormGame ι I A) → t.Occurrence
  | .terminal _ => PUnit.unit
  | .chance _ _ => none
  | .decision _ _ _ => none

/-- The subtree below an occurrence. -/
def subtreeAt : (t : ExtensiveFormGame ι I A) → t.Occurrence → ExtensiveFormGame ι I A
  | .terminal v, _ => .terminal v
  | .chance law next, none => .chance law next
  | .chance _ next, some o => subtreeAt (next o.1) o.2
  | .decision i h next, none => .decision i h next
  | .decision _ _ next, some o => subtreeAt (next o.1) o.2

/-- Extend the history `r` by a history `s` of the subtree at `r`. -/
def graft : (t : ExtensiveFormGame ι I A) → (r : t.Occurrence) →
    (t.subtreeAt r).Occurrence → t.Occurrence
  | .terminal _, _, s => s
  | .chance _ _, none, s => s
  | .chance _ next, some r, s => some ⟨r.1, graft (next r.1) r.2 s⟩
  | .decision _ _ _, none, s => s
  | .decision _ _ next, some r, s => some ⟨r.1, graft (next r.1) r.2 s⟩

/-- The player and information-set label at the root of a tree, if it is a decision. -/
def rootLabel : ExtensiveFormGame ι I A → Option (Σ i, I i)
  | .terminal _ => none
  | .chance _ _ => none
  | .decision i h _ => some ⟨i, h⟩

/-- The occurrence reached by a terminal history. -/
def leafOccurrence : (t : ExtensiveFormGame ι I A) → t.Leaf → t.Occurrence
  | .terminal _, _ => PUnit.unit
  | .chance _ next, l => some ⟨l.1, leafOccurrence (next l.1) l.2⟩
  | .decision _ _ next, l => some ⟨l.1, leafOccurrence (next l.1) l.2⟩

/-- `o` lies in the subtree at `r`: it extends the history `r`. -/
def IsBelow (t : ExtensiveFormGame ι I A) (r o : t.Occurrence) : Prop :=
  ∃ s, t.graft r s = o

/-- Two decision occurrences carry the same player and information-set label. -/
def SameCell (t : ExtensiveFormGame ι I A) (o o' : t.Occurrence) : Prop :=
  ∃ x, (t.subtreeAt o).rootLabel = some x ∧ (t.subtreeAt o').rootLabel = some x

/-- Singleton entry: no other occurrence shares the information cell of `r`. -/
def IsSingletonEntry (t : ExtensiveFormGame ι I A) (r : t.Occurrence) : Prop :=
  ∀ o, t.SameCell r o → o = r

/-- No information cell is cut by the subtree at `r`. -/
def NoCellCut (t : ExtensiveFormGame ι I A) (r : t.Occurrence) : Prop :=
  ∀ o o', t.IsBelow r o → t.SameCell o o' → t.IsBelow r o'

/-- The admissible subgame roots: the root, and every singleton entry that cuts no cell. -/
def IsSubgameRoot (t : ExtensiveFormGame ι I A) (r : t.Occurrence) : Prop :=
  r = t.root ∨ (t.IsSingletonEntry r ∧ t.NoCellCut r)

/-- Perfect information: every information cell has a single occurrence. -/
def IsPerfectInformation (t : ExtensiveFormGame ι I A) : Prop :=
  ∀ o o', t.SameCell o o' → o = o'

/-- Sharing an information cell is symmetric. -/
theorem SameCell.symm {t : ExtensiveFormGame ι I A} {o o' : t.Occurrence}
    (h : t.SameCell o o') : t.SameCell o' o :=
  let ⟨x, hx, hx'⟩ := h
  ⟨x, hx', hx⟩

@[simp]
theorem subtreeAt_root (t : ExtensiveFormGame ι I A) : t.subtreeAt t.root = t := by
  cases t <;> rfl

/-- The subtree at an extended history is the subtree of the subtree. -/
theorem subtreeAt_graft : (t : ExtensiveFormGame ι I A) → (r : t.Occurrence) →
    (s : (t.subtreeAt r).Occurrence) →
    t.subtreeAt (t.graft r s) = (t.subtreeAt r).subtreeAt s
  | .terminal _, _, _ => rfl
  | .chance _ _, none, _ => rfl
  | .chance _ next, some r, s => subtreeAt_graft (next r.1) r.2 s
  | .decision _ _ _, none, _ => rfl
  | .decision _ _ next, some r, s => subtreeAt_graft (next r.1) r.2 s

/-- Extending a history by the empty history leaves it unchanged. -/
theorem graft_root : (t : ExtensiveFormGame ι I A) → (r : t.Occurrence) →
    t.graft r (t.subtreeAt r).root = r
  | .terminal _, _ => rfl
  | .chance _ _, none => rfl
  | .chance _ next, some r =>
    congrArg (fun x : (next r.1).Occurrence => (some ⟨r.1, x⟩ : Option (Σ a, (next a).Occurrence)))
      (graft_root (next r.1) r.2)
  | .decision _ _ _, none => rfl
  | .decision _ _ next, some r =>
    congrArg (fun x : (next r.1).Occurrence => (some ⟨r.1, x⟩ : Option (Σ a, (next a).Occurrence)))
      (graft_root (next r.1) r.2)

theorem isBelow_refl (t : ExtensiveFormGame ι I A) (r : t.Occurrence) : t.IsBelow r r :=
  ⟨_, t.graft_root r⟩

theorem isBelow_root (t : ExtensiveFormGame ι I A) (o : t.Occurrence) : t.IsBelow t.root o := by
  cases t <;> exact ⟨o, rfl⟩

/-- A terminal history reaches a terminal subtree carrying that history's payoff. -/
theorem subtreeAt_leafOccurrence : (t : ExtensiveFormGame ι I A) → (l : t.Leaf) →
    t.subtreeAt (t.leafOccurrence l) = .terminal (t.leafPayoff l)
  | .terminal _, _ => rfl
  | .chance _ next, l => subtreeAt_leafOccurrence (next l.1) l.2
  | .decision _ _ next, l => subtreeAt_leafOccurrence (next l.1) l.2

/-- Distinct terminal histories are distinct occurrences, whatever their payoffs. -/
theorem leafOccurrence_injective (t : ExtensiveFormGame ι I A) :
    Function.Injective t.leafOccurrence := by
  induction t with
  | terminal _ => intro l l' _; rfl
  | chance _ next ih =>
    rintro ⟨a, l⟩ ⟨b, l'⟩ h
    obtain ⟨hab, hl⟩ := Sigma.mk.inj (Option.some.inj h)
    subst hab
    have hl' : l = l' := ih a (eq_of_heq hl)
    subst hl'
    rfl
  | decision _ _ next ih =>
    rintro ⟨a, l⟩ ⟨b, l'⟩ h
    obtain ⟨hab, hl⟩ := Sigma.mk.inj (Option.some.inj h)
    subst hab
    have hl' : l = l' := ih a (eq_of_heq hl)
    subst hl'
    rfl

/-- The whole game is a subgame. -/
theorem isSubgameRoot_root (t : ExtensiveFormGame ι I A) : t.IsSubgameRoot t.root :=
  Or.inl rfl

/-- The root cuts no information cell. -/
theorem noCellCut_root (t : ExtensiveFormGame ι I A) : t.NoCellCut t.root :=
  fun _ o' _ _ => t.isBelow_root o'

/-- If `r` cuts no cell, every cell-mate of `r` lies below `r`. -/
theorem NoCellCut.isBelow_of_sameCell {t : ExtensiveFormGame ι I A} {r o : t.Occurrence}
    (hr : t.NoCellCut r) (h : t.SameCell r o) : t.IsBelow r o :=
  hr r o (t.isBelow_refl r) h

/-- In a perfect-information tree every occurrence is a subgame root. -/
theorem IsPerfectInformation.isSubgameRoot {t : ExtensiveFormGame ι I A}
    (ht : t.IsPerfectInformation) (r : t.Occurrence) : t.IsSubgameRoot r := by
  refine Or.inr ⟨fun o h => (ht r o h).symm, fun o o' ho h => ?_⟩
  rw [← ht o o' h]
  exact ho

/-- The law of the payoff vector at the end of play under a pure profile. -/
noncomputable def payoffLaw (t : ExtensiveFormGame ι I A) (σ : ∀ i, PureStrategy A i) :
    PMF (ι → ℝ) :=
  (t.pureDistribution σ).map t.leafPayoff

theorem payoffLaw_terminal (v : ι → ℝ) (σ : ∀ i, PureStrategy A i) :
    (terminal v : ExtensiveFormGame ι I A).payoffLaw σ = PMF.pure v := by
  exact PMF.pure_map _ _

theorem payoffLaw_chance {n : ℕ} (law : PMF (Fin n)) (next : Fin n → ExtensiveFormGame ι I A)
    (σ : ∀ i, PureStrategy A i) :
    (chance law next).payoffLaw σ = law.bind fun a => (next a).payoffLaw σ := by
  simp only [payoffLaw, pureDistribution, behaviorDistribution, PMF.map_bind]
  exact congrArg law.bind (funext fun a => PMF.map_comp _ _ _)

theorem payoffLaw_decision (i : ι) (h : I i) (next : A i h → ExtensiveFormGame ι I A)
    (σ : ∀ i, PureStrategy A i) :
    (decision i h next).payoffLaw σ = (next (σ i h)).payoffLaw σ := by
  simp only [payoffLaw, pureDistribution, behaviorDistribution, PMF.pure_bind]
  exact PMF.map_comp _ _ _

/-- If the payoff vector has law concentrated at `v`, every player's expected payoff is `v i`. -/
theorem expectedPayoff_eq_of_map_eq_pure [∀ i h, Fintype (A i h)] {t : ExtensiveFormGame ι I A}
    {law : PMF t.Leaf} {v : ι → ℝ} (h : law.map t.leafPayoff = PMF.pure v) (i : ι) :
    t.expectedPayoff law i = v i := by
  classical
  have hsupp (l : t.Leaf) (hl : law l ≠ 0) : t.leafPayoff l = v := by
    have hmem : t.leafPayoff l ∈ (law.map t.leafPayoff).support := by
      rw [PMF.support_map]
      exact ⟨l, (PMF.mem_support_iff _ _).2 hl, rfl⟩
    rwa [h, PMF.support_pure] at hmem
  have hsum : ∑ l, law l = 1 := by
    simpa only [tsum_fintype] using law.tsum_coe
  unfold expectedPayoff
  calc ∑ l, (law l).toReal * t.leafPayoff l i = ∑ l, (law l).toReal * v i := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : law l = 0
        · simp [hl]
        · rw [hsupp l hl]
    _ = v i := by
        rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun l _ => law.apply_ne_top l, hsum,
          ENNReal.toReal_one, one_mul]

/-- A point-mass payoff law gives the strategic-form payoffs. -/
theorem toStrategicGame_payoff_of_payoffLaw [∀ i h, Fintype (A i h)] [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {σ : ∀ i, PureStrategy A i} {v : ι → ℝ}
    (h : t.payoffLaw σ = PMF.pure v) (i : ι) : t.toStrategicGame.payoff i σ = v i :=
  expectedPayoff_eq_of_map_eq_pure h i

/-- A pure profile is subgame perfect when it is a Nash equilibrium of the strategic form of
the subtree at every subgame root. -/
def IsSubgamePerfect [DecidableEq ι] [∀ i h, Fintype (A i h)] [∀ i h, Nonempty (A i h)]
    (t : ExtensiveFormGame ι I A) (σ : ∀ i, PureStrategy A i) : Prop :=
  ∀ r, t.IsSubgameRoot r → (t.subtreeAt r).toStrategicGame.IsNash σ

/-- A subgame-perfect profile is a Nash equilibrium of the whole game. -/
theorem IsSubgamePerfect.isNash [DecidableEq ι] [∀ i h, Fintype (A i h)]
    [∀ i h, Nonempty (A i h)] {t : ExtensiveFormGame ι I A} {σ : ∀ i, PureStrategy A i}
    (h : t.IsSubgamePerfect σ) : t.toStrategicGame.IsNash σ := by
  simpa only [subtreeAt_root] using h t.root t.isSubgameRoot_root

end ExtensiveFormGame

end MathlibExt.GameTheory
