/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.TermSymbolMembership
public import Mathlib.Data.Set.Finite.Basic
import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
import Mathlib.Data.Finset.Image

/-!
# Answer sets of normal programs with function symbols

A finite normal program has rules with at most one head atom and finite positive and negative
bodies. Every variable in a safe rule occurs in its positive body. We use Mathlib's arity-indexed
first-order language and terms, so the countably infinite stock of names in the source can be
represented by `ℕ` for variables and for each arity of symbols (arity zero for constants).

The Herbrand universe uses only the function symbols actually occurring in the program. Grounding
substitutes for the variables of each rule, so an already ground rule has one instance even when
the universe of ground terms is empty. The grounding is a set, not necessarily finite. Ground
answer sets are models with a natural-number level mapping that proves every atom using a rule
whose positive body has strictly smaller levels. This is equivalent to being a minimal model of
the Gelfond–Lifschitz reduct, including for infinite groundings and in the presence of constraints.

## References

- Lukas Gerlach, David Carral and Markus Hecher, *Finite Groundings for ASP with Functions:
  A Journey through Consistency*, IJCAI 2024, pp. 3386–3394, §2 (p. 3387) and §4,
  Definition 4 (p. 3389). <https://doi.org/10.24963/ijcai.2024/375>
- Michael Gelfond and Vladimir Lifschitz, *The Stable Model Semantics for Logic Programming*,
  Logic Programming: Proceedings of the Fifth International Conference and Symposium on Logic
  Programming, MIT Press, 1988, pp. 1070–1080, §2 (the reduct construction for headed rules).
-/

public section

namespace Cslib.LogicProgramming

open FirstOrder FirstOrder.Language

variable {α : Type*} {L : Language} {V : Type*}

/-- **First-order rule atom.** A relation symbol of arity $n$ applied to $n$ first-order terms
with variables in $V$. Constants in the argument terms are nullary function symbols of $L$. -/
structure RuleAtom (L : Language) (V : Type*) where
  /-- The number of arguments of the relation. -/
  arity : ℕ
  /-- The relation symbol of that arity. -/
  rel : L.Relations arity
  /-- The argument terms, in order. -/
  args : Fin arity → L.Term V

/-- **Normal rule.** A rule over atoms of type $\alpha$, with a head of at most one atom and
finite sets of positive and negative body atoms. A rule with no head is a constraint.
(Gerlach, Carral and Hecher, IJCAI 2024, §2.) -/
structure NormalRule (α : Type*) where
  /-- The single head atom, or `none` for a constraint. -/
  head : Option α
  /-- The positive body atoms. -/
  pos : Finset α
  /-- The negative body atoms, before negation. -/
  neg : Finset α

private def NormalRule.atoms (r : NormalRule α) : Set α :=
  {a | r.head = some a ∨ a ∈ r.pos ∨ a ∈ r.neg}

open Classical in
/-- **Variables of a normal rule.** The variables occurring in any argument term of any atom in
its head, positive body or negative body. -/
noncomputable def NormalRule.variables (r : NormalRule (RuleAtom L V)) : Set V :=
  {x | ∃ a ∈ r.atoms, ∃ i, x ∈ (a.args i).varFinset}

open Classical in
/-- **Safety of a normal rule.** Every variable of the rule occurs in some positive body atom
(Gerlach, Carral and Hecher, IJCAI 2024, §2, p. 3387). -/
def NormalRule.IsSafe (r : NormalRule (RuleAtom L V)) : Prop :=
  ∀ x ∈ r.variables, ∃ a ∈ r.pos, ∃ i, x ∈ (a.args i).varFinset

open Classical in
/-- **Safety check.** It suffices, and is necessary, to check that each variable in a head or
negative body argument occurs in some positive body argument. -/
theorem NormalRule.isSafe_iff {r : NormalRule (RuleAtom L V)} : r.IsSafe ↔
    ∀ a, (r.head = some a ∨ a ∈ r.neg) → ∀ i, ∀ x ∈ (a.args i).varFinset,
      ∃ b ∈ r.pos, ∃ j, x ∈ (b.args j).varFinset := by
  constructor
  · intro h a ha i x hx
    exact h x ⟨a, ha.elim Or.inl (Or.inr ∘ Or.inr), i, hx⟩
  · rintro h x ⟨a, ha, i, hx⟩
    rcases ha with hh | hp | hn
    · exact h a (Or.inl hh) i x hx
    · exact ⟨a, hp, i, hx⟩
    · exact h a (Or.inr hn) i x hx

open Classical in
/-- **Variable membership.** A variable belongs to a rule's variable set exactly when it occurs
in a head or body argument term. -/
theorem NormalRule.mem_variables_iff {r : NormalRule (RuleAtom L V)} {x : V} :
    x ∈ r.variables ↔ ∃ a, (r.head = some a ∨ a ∈ r.pos ∨ a ∈ r.neg) ∧
      ∃ i, x ∈ (a.args i).varFinset := Iff.rfl

/-- **Safe normal program.** A finite set of safe normal rules in an arbitrary arity-indexed
first-order language, with variables in $V$ (Gerlach, Carral and Hecher, IJCAI 2024, §2). -/
structure SafeNormalProgram (L : Language) (V : Type*) where
  /-- The finite set of rules of the program. -/
  rules : Finset (NormalRule (RuleAtom L V))
  /-- Every variable of each rule occurs in its positive body. -/
  safe : ∀ r ∈ rules, r.IsSafe

/-- **Function symbol occurrence in a program.** A symbol occurs if it occurs in a term in
some rule's head, positive body or negative body. Arity zero includes the constants. -/
def SafeNormalProgram.UsesFunction (P : SafeNormalProgram L V) {n : ℕ}
    (f : L.Functions n) : Prop :=
  ∃ r ∈ P.rules, ∃ a ∈ r.atoms, ∃ i,
    Sum.inl ⟨n, f⟩ ∈ Cslib.Logic.FOL.termSymbols ((a.args i).relabel (Sum.inl (β := Fin 0)))

/-- **Function occurrence check.** A function symbol is used by a program exactly when it occurs
in an argument of an atom in some rule's head or either of its bodies. -/
theorem SafeNormalProgram.usesFunction_iff {P : SafeNormalProgram L V} {n : ℕ} {f : L.Functions n} :
    P.UsesFunction f ↔ ∃ r ∈ P.rules, ∃ a,
      (r.head = some a ∨ a ∈ r.pos ∨ a ∈ r.neg) ∧ ∃ i,
        Sum.inl ⟨n, f⟩ ∈ Cslib.Logic.FOL.termSymbols ((a.args i).relabel (Sum.inl (β := Fin 0))) :=
  Iff.rfl

/-- **Herbrand universe.** The set of variable-free terms using only the constants and
function symbols that occur somewhere in the program. No fresh constant is added if the
program uses none (Gerlach, Carral and Hecher, IJCAI 2024, §2, p. 3387). -/
def SafeNormalProgram.herbrandUniverse (P : SafeNormalProgram L V) : Set (L.Term Empty) :=
  {t | ∀ ⦃n : ℕ⦄ (f : L.Functions n),
    Sum.inl ⟨n, f⟩ ∈ Cslib.Logic.FOL.termSymbols (t.relabel (Sum.inl (β := Fin 0))) →
      P.UsesFunction f}

/-- **Herbrand universe application.** A ground application belongs to the universe exactly when
its outer function symbol is used in the program and all its arguments belong to the universe.
For a constant the argument condition is vacuous. -/
theorem SafeNormalProgram.func_mem_herbrandUniverse_iff {P : SafeNormalProgram L V} {n : ℕ}
    {f : L.Functions n} {ts : Fin n → L.Term Empty} :
    Term.func f ts ∈ P.herbrandUniverse ↔ P.UsesFunction f ∧ ∀ i, ts i ∈ P.herbrandUniverse := by
  simp only [SafeNormalProgram.herbrandUniverse, Set.mem_ofPred_eq, Term.relabel,
    Cslib.Logic.FOL.mem_termSymbols_func_iff]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun i _ g hg ↦ h g (Or.inr ⟨i, hg⟩)⟩
  · rintro ⟨hf, ht⟩ m g (he | ⟨i, hi⟩)
    · have h : (⟨m, g⟩ : Σ k, L.Functions k) = ⟨n, f⟩ := Sum.inl.inj he
      cases h
      exact hf
    · exact ht i g hi

open Classical in
private theorem var_mem_variables {r : NormalRule (RuleAtom L V)} {a : RuleAtom L V}
    (ha : a ∈ r.atoms) (i : Fin a.arity) :
    ((a.args i).varFinset : Set V) ⊆ r.variables := fun _ hx ↦ ⟨a, ha, i, hx⟩

open Classical in
private noncomputable def groundAtom (r : NormalRule (RuleAtom L V))
    (σ : r.variables → L.Term Empty) (a : r.atoms) : RuleAtom L Empty :=
  ⟨a.val.arity, a.val.rel, fun i ↦
    ((a.val.args i).restrictVar (Set.inclusion (var_mem_variables a.property i))).subst σ⟩

open Classical in
/-- **Ground rule instance.** Simultaneously replace each variable of the rule with the assigned
variable-free term, preserving the head (or lack of one) and both signs of the body atoms. The
assignment need only be defined on variables occurring in the rule. -/
noncomputable def NormalRule.groundInstance (r : NormalRule (RuleAtom L V))
    (σ : r.variables → L.Term Empty) : NormalRule (RuleAtom L Empty) :=
  { head := r.head.attach.map (fun a ↦ groundAtom r σ ⟨a.val, Or.inl a.property⟩)
    pos := r.pos.attach.image (fun (a : {a // a ∈ r.pos}) ↦
      groundAtom r σ ⟨a.val, Or.inr (Or.inl a.property)⟩)
    neg := r.neg.attach.image (fun (a : {a // a ∈ r.neg}) ↦
      groundAtom r σ ⟨a.val, Or.inr (Or.inr a.property)⟩) }

private theorem restrictVar_subst_of_total [DecidableEq V] (t : L.Term V)
    (σ : V → L.Term Empty) {S : Set V} (ht : (t.varFinset : Set V) ⊆ S) :
    (t.restrictVar (Set.inclusion ht)).subst (σ ∘ Subtype.val) = t.subst σ := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp only [Term.restrictVar, Term.subst]
    congr 1
    funext i
    exact ih i (fun _ hb ↦ ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hb⟩))

open Classical in
/-- **Grounding with a total assignment.** If a rule's assignment is the restriction of a
function defined on all variables, its ground instance is obtained by ordinary Mathlib term
substitution on the head and both finite bodies. -/
theorem NormalRule.groundInstance_of_total (r : NormalRule (RuleAtom L V))
    (σ : V → L.Term Empty) :
    let substAtom (a : RuleAtom L V) : RuleAtom L Empty :=
      ⟨a.arity, a.rel, fun i ↦ (a.args i).subst σ⟩
    r.groundInstance (σ ∘ Subtype.val) =
      ⟨r.head.map substAtom, r.pos.image substAtom, r.neg.image substAtom⟩ := by
  dsimp only
  have hatom (a : r.atoms) : groundAtom r (σ ∘ Subtype.val) a =
      ⟨a.val.arity, a.val.rel, fun i ↦ (a.val.args i).subst σ⟩ := by
    unfold groundAtom
    congr 1
    funext i
    exact restrictVar_subst_of_total _ _ _
  unfold groundInstance
  congr 1
  · simpa only [hatom] using Option.attach_map_val r.head
      (fun a ↦ (⟨a.arity, a.rel, fun i ↦ (a.args i).subst σ⟩ : RuleAtom L Empty))
  · ext a
    simp only [hatom, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, exists_prop]
  · ext a
    simp only [hatom, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, exists_prop]

/-- **Grounding a safe normal program.** The possibly infinite set of rule instances obtained by
assigning the variables of each rule ground terms from the Herbrand universe of the whole program.
A variable-free rule has one instance even when that universe is empty (Gerlach, Carral and
Hecher, IJCAI 2024, §2, p. 3387). -/
def SafeNormalProgram.ground (P : SafeNormalProgram L V) : Set (NormalRule (RuleAtom L Empty)) :=
  {s | ∃ r ∈ P.rules, ∃ σ : r.variables → P.herbrandUniverse,
    r.groundInstance (Subtype.val ∘ σ) = s}

/-- **Ground rule membership.** A rule lies in the grounding exactly when it is an instance of a
program rule under an assignment of its variables into the program's Herbrand universe. -/
theorem SafeNormalProgram.mem_ground_iff {P : SafeNormalProgram L V}
    {s : NormalRule (RuleAtom L Empty)} : s ∈ P.ground ↔
    ∃ r ∈ P.rules, ∃ σ : r.variables → P.herbrandUniverse,
      r.groundInstance (Subtype.val ∘ σ) = s := Iff.rfl

/-- **Satisfaction of a normal rule.** If all positive body atoms are in $I$ and all negative
body atoms are absent, the head must be present in $I$. Hence a constraint is satisfied exactly
when its body is not true in $I$ (Gerlach, Carral and Hecher, IJCAI 2024, §2). -/
def NormalRule.Satisfies (r : NormalRule α) (I : Set α) : Prop :=
  (∀ b ∈ r.pos, b ∈ I) → (∀ b ∈ r.neg, b ∉ I) → ∃ a ∈ I, r.head = some a

/-- **Model of a ground normal program.** A set of atoms satisfying each of the ground rules.
The set of rules and the interpretation need not be finite (Gerlach, Carral and Hecher,
IJCAI 2024, §2). -/
def GroundIsModel (G : Set (NormalRule α)) (I : Set α) : Prop :=
  ∀ r ∈ G, r.Satisfies I

/-- **Ground model test.** In each rule either the head contains an atom of $I$, some negative
body atom is in $I$, or some positive body atom is missing from $I$. This also applies to
constraints and empty bodies. -/
theorem groundIsModel_iff {G : Set (NormalRule α)} {I : Set α} : GroundIsModel G I ↔
    ∀ r ∈ G, (∃ a ∈ I, r.head = some a) ∨ (∃ b ∈ r.neg, b ∈ I) ∨ (∃ b ∈ r.pos, b ∉ I) := by
  classical
  unfold GroundIsModel NormalRule.Satisfies
  constructor
  · intro h r hr
    by_cases hp : ∀ b ∈ r.pos, b ∈ I
    · by_cases hn : ∀ b ∈ r.neg, b ∉ I
      · exact Or.inl (h r hr hp hn)
      · exact Or.inr (Or.inl (by
          simpa only [not_forall, Classical.not_imp, not_not, exists_prop] using hn))
    · exact Or.inr (Or.inr (by
        simpa only [not_forall, Classical.not_imp, exists_prop] using hp))
  · intro h r hr hp hn
    rcases h r hr with hhead | ⟨b, hb, hbI⟩ | ⟨b, hb, hbI⟩
    · exact hhead
    · exact (hn b hb hbI).elim
    · exact (hbI (hp b hb)).elim

/-- **Answer set of a ground normal program.** An interpretation $I$ is a model and admits a
level mapping $\varphi : I \to \mathbb{N}$. Every $a \in I$ has a supporting rule headed by $a$
with no negative body atom in $I$ and with every positive body atom in $I$ at a strictly smaller
level than $a$. Neither the program nor $I$ is required to be finite (Gerlach, Carral and Hecher,
IJCAI 2024, §2, p. 3387). -/
def GroundIsAnswerSet (G : Set (NormalRule α)) (I : Set α) : Prop :=
  GroundIsModel G I ∧ ∃ φ : I → ℕ, ∀ a : I, ∃ r ∈ G,
    r.head = some a.val ∧ (∀ b ∈ r.neg, b ∉ I) ∧
      ∀ b ∈ r.pos, ∃ hb : b ∈ I, φ ⟨b, hb⟩ < φ a

/-- **Ambient rank characterization.** An interpretation $I$ is an answer set of a ground
normal program $G$ if and only if it is a model of $G$ and there is one map
$\varphi : \alpha \to \mathbb{N}$ such that every $a \in I$ has a supporting rule in $G$
headed by $a$, with all negative premises absent from $I$ and all positive premises $b$
in $I$ satisfying $\varphi(b) < \varphi(a)$. The rank outside $I$ is unrestricted. -/
theorem groundIsAnswerSet_iff {G : Set (NormalRule α)} {I : Set α} : GroundIsAnswerSet G I ↔
    GroundIsModel G I ∧ ∃ φ : α → ℕ, ∀ a ∈ I, ∃ r ∈ G,
      r.head = some a ∧ (∀ b ∈ r.neg, b ∉ I) ∧ ∀ b ∈ r.pos, b ∈ I ∧ φ b < φ a := by
  classical
  constructor
  · rintro ⟨hI, φ, hφ⟩
    refine ⟨hI, fun a ↦ if ha : a ∈ I then φ ⟨a, ha⟩ else 0, fun a ha ↦ ?_⟩
    obtain ⟨r, hr, hhead, hn, hp⟩ := hφ ⟨a, ha⟩
    refine ⟨r, hr, hhead, hn, fun b hb ↦ ?_⟩
    obtain ⟨hbI, hbφ⟩ := hp b hb
    exact ⟨hbI, by simpa only [dite_eq_left ha, dite_eq_left hbI] using hbφ⟩
  · rintro ⟨hI, φ, hφ⟩
    refine ⟨hI, φ ∘ Subtype.val, fun a ↦ ?_⟩
    obtain ⟨r, hr, hh, hn, hp⟩ := hφ a.val a.property
    exact ⟨r, hr, hh, hn, fun b hb ↦ ⟨(hp b hb).1, (hp b hb).2⟩⟩

/-- **Gelfond–Lifschitz reduct of a ground normal program.** Discard rules with a negative body
atom in $I$, and erase the negative bodies of the remaining rules. This extends the reduct for
headed rules of Gelfond and Lifschitz (ICLP/SLP 1988, §2) by treating headless constraints in the
same way: a surviving constraint still has no head. -/
def groundReduct (G : Set (NormalRule α)) (I : Set α) : Set (NormalRule α) :=
  {s | ∃ r ∈ G, (∀ b ∈ r.neg, b ∉ I) ∧ s = { r with neg := ∅ }}

/-- **Membership in the ground reduct.** A rule belongs to the reduct at $I$ exactly when its
negative body is empty and a rule of the original program has the same optional head and positive
body, with none of its negative premises in $I$. -/
theorem mem_groundReduct_iff {G : Set (NormalRule α)} {I : Set α} {s : NormalRule α} :
    s ∈ groundReduct G I ↔ s.neg = ∅ ∧ ∃ r ∈ G,
      r.head = s.head ∧ r.pos = s.pos ∧ ∀ b ∈ r.neg, b ∉ I := by
  constructor
  · rintro ⟨r, hr, hn, rfl⟩
    exact ⟨rfl, r, hr, rfl, rfl, hn⟩
  · rintro ⟨hn, r, hr, hh, hp, hrn⟩
    refine ⟨r, hr, hrn, ?_⟩
    cases s
    cases r
    simp_all

private theorem groundIsModel_reduct_self {G : Set (NormalRule α)} {I : Set α} :
    GroundIsModel (groundReduct G I) I ↔ GroundIsModel G I := by
  constructor
  · intro h r hr hp hn
    exact h { r with neg := ∅ } ⟨r, hr, hn, rfl⟩ hp (by simp)
  · rintro h _ ⟨r, hr, hn, rfl⟩ hp _
    exact h r hr hp hn

/-- **Equivalence with stable model semantics.** For any set of ground normal rules and any
interpretation $I$, the rank-based answer set condition is equivalent to $I$ being a
subset-minimal model of the Gelfond–Lifschitz reduct at $I$. This holds for infinite programs
and interpretations, and for rules with or without heads. In the reverse direction, the proof
chooses an atom's first stage of the finite-stage consequence iteration as its rank. -/
theorem groundIsAnswerSet_iff_minimal_reduct {G : Set (NormalRule α)} {I : Set α} :
    GroundIsAnswerSet G I ↔ Minimal (GroundIsModel (groundReduct G I)) I := by
  rw [groundIsAnswerSet_iff]
  constructor
  · rintro ⟨hI, φ, hφ⟩
    refine ⟨groundIsModel_reduct_self.mpr hI, fun J hJ _ a ha ↦ ?_⟩
    induction hn : φ a using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      obtain ⟨r, hr, hh, hneg, hpos⟩ := hφ a ha
      have hposJ : ∀ b ∈ r.pos, b ∈ J := by
        intro b hb
        obtain ⟨hbI, hlt⟩ := hpos b hb
        exact ih (φ b) (hn ▸ hlt) b hbI rfl
      obtain ⟨a', ha', he⟩ := hJ { r with neg := ∅ } ⟨r, hr, hneg, rfl⟩ hposJ (by simp)
      exact (Option.some.inj (hh.symm.trans he)).symm ▸ ha'
  · rintro ⟨hI, hmin⟩
    classical
    let Q : Set (DefiniteClause α) := {c | ∃ r ∈ G,
      (∀ b ∈ r.neg, b ∉ I) ∧ r.head = some c.head ∧ c.body = r.pos.toList}
    have closedI : IsModel Q I := by
      rintro c ⟨r, hr, hn, hh, hbody⟩ hc
      have hp : ∀ b ∈ r.pos, b ∈ I := fun b hb ↦ hc b (hbody ▸ Finset.mem_toList.mpr hb)
      obtain ⟨a, ha, he⟩ := hI { r with neg := ∅ } ⟨r, hr, hn, rfl⟩ hp (by simp)
      exact (Option.some.inj (hh.symm.trans he)).symm ▸ ha
    obtain ⟨_, hleast, _, hiter⟩ := leastModel_characterization Q
    have hsub : leastModel Q ⊆ I := hleast.2 closedI
    have hred : GroundIsModel (groundReduct G I) (leastModel Q) := by
      rintro _ ⟨r, hr, hn, rfl⟩ hp _
      obtain ⟨a, -, hh⟩ := hI { r with neg := ∅ } ⟨r, hr, hn, rfl⟩
        (fun b hb ↦ hsub (hp b hb)) (by simp)
      refine ⟨a, hleast.1 ⟨a, r.pos.toList⟩ ⟨r, hr, hn, hh, rfl⟩ ?_, hh⟩
      exact fun b hb ↦ hp b (Finset.mem_toList.mp hb)
    have hEq : leastModel Q = I := le_antisymm hsub (hmin hred hsub)
    have hstage (a : I) : ∃ n : ℕ, a.val ∈ (immediateConsequence Q)^[n] ∅ :=
      Set.mem_iUnion.mp (hiter ▸ hEq.symm ▸ a.property)
    have hrank (a : I) : ∃ r ∈ G, r.head = some a.val ∧ (∀ b ∈ r.neg, b ∉ I) ∧
        ∀ b ∈ r.pos, ∃ hb : b ∈ I, Nat.find (hstage ⟨b, hb⟩) < Nat.find (hstage a) := by
      classical
      have ha := Nat.find_spec (hstage a)
      cases he : Nat.find (hstage a) with
      | zero => simp [he] at ha
      | succ n =>
        rw [he, Function.iterate_succ_apply'] at ha
        obtain ⟨c, ⟨r, hr, hn, hh, hbody⟩, hc, hpos⟩ := ha
        refine ⟨r, hr, hh.trans (congrArg some hc), hn, fun b hb ↦ ?_⟩
        have hbn := hpos b (hbody ▸ Finset.mem_toList.mpr hb)
        have hbI : b ∈ I := hEq ▸ hiter.symm ▸ Set.mem_iUnion.mpr ⟨n, hbn⟩
        exact ⟨hbI, Nat.lt_succ_of_le (Nat.find_min' (hstage ⟨b, hbI⟩) hbn)⟩
    have hAnswer : GroundIsAnswerSet G I :=
      ⟨groundIsModel_reduct_self.mp hI, fun a ↦ Nat.find (hstage a), hrank⟩
    exact groundIsAnswerSet_iff.mp hAnswer

/-- **Answer set of a safe normal program.** A set of ground atoms is an answer set if it is an
answer set of the program's grounding (Gerlach, Carral and Hecher, IJCAI 2024, §2). -/
def SafeNormalProgram.IsAnswerSet (P : SafeNormalProgram L V) (I : Set (RuleAtom L Empty)) : Prop :=
  GroundIsAnswerSet P.ground I

/-- **Rank characterization after grounding.** An interpretation $I$ is an answer set of a
safe normal program if and only if $I$ models its grounding and there is a single map
$\varphi$ from the ambient ground atom type to $\mathbb{N}$ such that every $a \in I$ has a
ground instance headed by $a$, whose negative premises are all absent from $I$ and whose
positive premises $b$ all belong to $I$ and satisfy $\varphi(b) < \varphi(a)$. -/
theorem SafeNormalProgram.isAnswerSet_iff {P : SafeNormalProgram L V} {I : Set (RuleAtom L Empty)} :
    P.IsAnswerSet I ↔ GroundIsModel P.ground I ∧
      ∃ φ : RuleAtom L Empty → ℕ, ∀ a ∈ I, ∃ r ∈ P.ground,
        r.head = some a ∧ (∀ b ∈ r.neg, b ∉ I) ∧ ∀ b ∈ r.pos, b ∈ I ∧ φ b < φ a :=
  groundIsAnswerSet_iff

/-- **Consistency.** A safe normal program is consistent if it has at least one answer set
(Gerlach, Carral and Hecher, IJCAI 2024, §2). -/
def SafeNormalProgram.IsConsistent (P : SafeNormalProgram L V) : Prop := ∃ I, P.IsAnswerSet I

/-- **Frugality.** A safe normal program is frugal if every answer set is finite. A program with
no answer sets is frugal (Gerlach, Carral and Hecher, IJCAI 2024, Definition 4). -/
def SafeNormalProgram.IsFrugal (P : SafeNormalProgram L V) : Prop :=
  ∀ I, P.IsAnswerSet I → I.Finite

/-- **Non-proliferation.** A safe normal program is non-proliferous if the family of its finite
answer sets is finite; infinite answer sets do not count (Gerlach, Carral and Hecher, IJCAI 2024,
Definition 4). -/
def SafeNormalProgram.IsNonProliferous (P : SafeNormalProgram L V) : Prop :=
  {I | P.IsAnswerSet I ∧ I.Finite}.Finite

/-- **Consistency from an answer set.** Any single answer set witnesses consistency. -/
theorem SafeNormalProgram.IsAnswerSet.isConsistent {P : SafeNormalProgram L V}
    {I : Set (RuleAtom L Empty)} (h : P.IsAnswerSet I) : P.IsConsistent := ⟨I, h⟩

/-- **Frugality and non-proliferation for a prescribed answer-set family.** If the answer sets
are exactly the members of $S$, then the program is frugal exactly when $S$ consists of finite
sets, and non-proliferous exactly when the finite members of $S$ form a finite family. -/
theorem SafeNormalProgram.finiteness_iff_of_answerSets {P : SafeNormalProgram L V}
    {S : Set (Set (RuleAtom L Empty))} (h : ∀ I, P.IsAnswerSet I ↔ I ∈ S) :
    (P.IsFrugal ↔ ∀ I ∈ S, I.Finite) ∧
      (P.IsNonProliferous ↔ (S ∩ {I | I.Finite}).Finite) := by
  have heq : {I | P.IsAnswerSet I ∧ I.Finite} = S ∩ {I | I.Finite} := by
    ext I
    exact and_congr_left' (h I)
  exact ⟨forall_congr' fun I ↦ imp_congr (h I) Iff.rfl, by rw [IsNonProliferous, heq]⟩

end Cslib.LogicProgramming
