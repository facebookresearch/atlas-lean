/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Basic

/-!
# Small-witness runs of atom transition systems

This module isolates the combinatorial core behind the effectiveness claims of Section 9 of Klin,
Lasota, and Toruńczyk (FoSSaCS 2021) ("the proof of our main result ... is effective"): over
equality atoms, a run of a register-automaton-like system whose configurations carry at most `k`
atoms can be renamed, one step at a time, into a run whose input atoms all lie in any fixed pool
`P` of more than `k` atoms. Emptiness questions about such systems therefore reduce to a finite
search over configurations whose atoms lie in `P`.

The statements are about an abstract `AtomTS`: a step relation on a `Equiv.Perm Atom`-set of
configurations, where each configuration carries a finite set of atoms that determines how
permutations act on it, steps are equivariant, and a step on input `(s, a)` introduces no atom
other than `a`. Synchronous products (`AtomTS.prod`) and the totalization of a system
(`AtomTS.total`, which records that the system has blocked) are again atom transition systems, so
the pool lemma applies to products of register automata with any number of registers, including
the product of an NRA with the complement of a DRA.

## Main definitions

* `Cslib.Automata.Register.EffectiveSynthesis.AtomTS`: atom transition systems.
* `AtomTS.Run`: multi-step runs along a data word.
* `AtomTS.prod`: the synchronous product of two atom transition systems.
* `AtomTS.total`: the totalization of an atom transition system on `Option X`, moving to `none`
  exactly when the system has no step.

## Main results

* `AtomTS.exists_run_in_pool`: every run can be renamed into a run whose input atoms lie in a pool
  `P` with more than `k` atoms, where `k` bounds the atoms of every configuration.
* `AtomTS.exists_accepting_run_iff_pool`: an equivariant acceptance condition is reachable iff it
  is reachable along a word with atoms in `P`.
* `AtomTS.run_prod_iff`: runs of a product are pairs of runs on the same word.
* `AtomTS.run_total_some_iff`: for a functional system, the totalized run from `some x` ends in
  `some y` exactly for the run to `y`, and in `none` exactly when no run exists.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 9.
-/

@[expose] public section

namespace Cslib.Automata.Register.EffectiveSynthesis

/-- An *atom transition system* over equality atoms: configurations `X` with an action of
`Equiv.Perm Atom`, a finite set of atoms per configuration that determines the action, and an
equivariant step relation on labeled input letters `S × Atom` that introduces no atom other than
the input atom. -/
structure AtomTS (Atom S X : Type*) [DecidableEq Atom] [MulAction (Equiv.Perm Atom) X] where
  /-- The finite set of atoms carried by a configuration. -/
  atoms : X → Finset Atom
  /-- The one-step transition relation. -/
  step : X → S × Atom → X → Prop
  /-- Two permutations agreeing on the atoms of `x` act equally on `x`. -/
  smul_eq_of_eqOn : ∀ (π σ : Equiv.Perm Atom) (x : X), (∀ a ∈ atoms x, π a = σ a) → π • x = σ • x
  /-- The atoms of `π • x` are the image of the atoms of `x`. -/
  atoms_smul : ∀ (π : Equiv.Perm Atom) (x : X), atoms (π • x) = (atoms x).image π
  /-- Steps are equivariant. -/
  step_smul : ∀ (π : Equiv.Perm Atom) {x y : X} {p : S × Atom},
    step x p y → step (π • x) (p.1, π p.2) (π • y)
  /-- A step on input `(s, a)` introduces no atom other than `a`. -/
  atoms_step : ∀ {x y : X} {p : S × Atom}, step x p y → atoms y ⊆ insert p.2 (atoms x)

namespace AtomTS

variable {Atom S X Y : Type*} [DecidableEq Atom]
variable [MulAction (Equiv.Perm Atom) X] [MulAction (Equiv.Perm Atom) Y]

/-- Multi-step runs of an atom transition system along a data word. -/
inductive Run (T : AtomTS Atom S X) : X → List (S × Atom) → X → Prop
  | nil (x : X) : Run T x [] x
  | cons {x y z : X} {p : S × Atom} {w : List (S × Atom)} :
      T.step x p y → Run T y w z → Run T x (p :: w) z

theorem run_nil_iff (T : AtomTS Atom S X) {x y : X} : T.Run x [] y ↔ x = y := by
  constructor
  · rintro ⟨⟩
    rfl
  · rintro rfl
    exact .nil _

theorem run_cons_iff (T : AtomTS Atom S X) {x z : X} {p : S × Atom} {w : List (S × Atom)} :
    T.Run x (p :: w) z ↔ ∃ y, T.step x p y ∧ T.Run y w z := by
  constructor
  · rintro (_ | ⟨hs, hr⟩)
    exact ⟨_, hs, hr⟩
  · rintro ⟨y, hs, hr⟩
    exact .cons hs hr

theorem mem_atoms_smul (T : AtomTS Atom S X) (π : Equiv.Perm Atom) {x : X} {a : Atom}
    (ha : a ∈ T.atoms x) : π a ∈ T.atoms (π • x) := by
  rw [T.atoms_smul]
  exact Finset.mem_image_of_mem _ ha

/-- **Pool lemma.** Let every configuration carry at most `k` atoms and let `P` contain more than
`k` atoms. If `x` runs to `y` along `w` and `π • x` has its atoms in `P`, then `π • x` runs along a
word `w'` with the same labels and all atoms in `P` to some renaming `σ • y` of `y`. -/
theorem exists_run_in_pool (T : AtomTS Atom S X) {P : Finset Atom} {k : ℕ}
    (hk : ∀ x, (T.atoms x).card ≤ k) (hP : k < P.card) {x y : X} {w : List (S × Atom)}
    (h : T.Run x w y) (π : Equiv.Perm Atom) (hx : T.atoms (π • x) ⊆ P) :
    ∃ (σ : Equiv.Perm Atom) (w' : List (S × Atom)), T.Run (π • x) w' (σ • y) ∧
      (∀ p ∈ w', p.2 ∈ P) ∧ w'.map Prod.fst = w.map Prod.fst := by
  induction h generalizing π with
  | nil x => exact ⟨π, [], .nil _, by simp, rfl⟩
  | @cons x y z p w hs _ ih =>
    obtain ⟨π', hagree, hp⟩ :
        ∃ π' : Equiv.Perm Atom, (∀ a ∈ T.atoms x, π' a = π a) ∧ π' p.2 ∈ P := by
      by_cases hmem : p.2 ∈ T.atoms x
      · exact ⟨π, fun _ _ => rfl, hx (T.mem_atoms_smul π hmem)⟩
      · have hlt : (T.atoms (π • x)).card < P.card := (hk _).trans_lt hP
        obtain ⟨b, hbP, hbx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨Equiv.swap (π p.2) b * π, fun a ha => ?_, ?_⟩
        · have h1 : π a ∈ T.atoms (π • x) := T.mem_atoms_smul π ha
          have h2 : π a ≠ π p.2 := fun hEq => hmem (π.injective hEq ▸ ha)
          have h3 : π a ≠ b := fun hEq => hbx (hEq ▸ h1)
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3]
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          exact hbP
    have hxeq : π' • x = π • x := T.smul_eq_of_eqOn π' π x hagree
    have hs' := T.step_smul π' hs
    rw [hxeq] at hs'
    have hy : T.atoms (π' • y) ⊆ P := by
      rw [T.atoms_smul]
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      rcases Finset.mem_insert.mp (T.atoms_step hs ha) with rfl | ha'
      · exact hp
      · rw [hagree a ha']
        exact hx (T.mem_atoms_smul π ha')
    obtain ⟨σ, w', hr, hw', hlab⟩ := ih π' hy
    refine ⟨σ, (p.1, π' p.2) :: w', .cons hs' hr, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hw' q hq
    · simp [hlab]

/-- **Pool lemma, acceptance form.** If every state carries at most `k` atoms, `k < P.card`,
`T.atoms x₀ ⊆ P`, and `acc` is equivariant, then a state satisfying `acc` is reachable from `x₀`
iff one is reachable along a word whose atoms lie in `P`. -/
theorem exists_accepting_run_iff_pool (T : AtomTS Atom S X) (acc : X → Prop)
    (hacc : ∀ (π : Equiv.Perm Atom) (x : X), acc (π • x) ↔ acc x) {P : Finset Atom} {k : ℕ}
    (hk : ∀ x, (T.atoms x).card ≤ k) (hP : k < P.card) {x₀ : X} (hx₀ : T.atoms x₀ ⊆ P) :
    (∃ w y, T.Run x₀ w y ∧ acc y) ↔ ∃ w y, (∀ p ∈ w, p.2 ∈ P) ∧ T.Run x₀ w y ∧ acc y := by
  constructor
  · rintro ⟨w, y, hr, hy⟩
    have hx₀' : T.atoms ((1 : Equiv.Perm Atom) • x₀) ⊆ P := by rwa [one_smul]
    obtain ⟨σ, w', hr', hw', -⟩ := T.exists_run_in_pool hk hP hr 1 hx₀'
    rw [one_smul] at hr'
    exact ⟨w', σ • y, hw', hr', (hacc σ y).mpr hy⟩
  · rintro ⟨w, y, -, hr, hy⟩
    exact ⟨w, y, hr, hy⟩

/-! ### Synchronous products -/

/-- The synchronous product of two atom transition systems: both components read the same
letter. -/
def prod (T₁ : AtomTS Atom S X) (T₂ : AtomTS Atom S Y) : AtomTS Atom S (X × Y) where
  atoms z := T₁.atoms z.1 ∪ T₂.atoms z.2
  step z p z' := T₁.step z.1 p z'.1 ∧ T₂.step z.2 p z'.2
  smul_eq_of_eqOn π σ z h :=
    Prod.ext (T₁.smul_eq_of_eqOn π σ z.1 fun a ha => h a (Finset.mem_union_left _ ha))
      (T₂.smul_eq_of_eqOn π σ z.2 fun a ha => h a (Finset.mem_union_right _ ha))
  atoms_smul π z := by
    rw [Prod.smul_fst, Prod.smul_snd, T₁.atoms_smul, T₂.atoms_smul, Finset.image_union]
  step_smul π _ _ _ h := ⟨T₁.step_smul π h.1, T₂.step_smul π h.2⟩
  atoms_step h := Finset.union_subset
    ((T₁.atoms_step h.1).trans (Finset.insert_subset_insert _ Finset.subset_union_left))
    ((T₂.atoms_step h.2).trans (Finset.insert_subset_insert _ Finset.subset_union_right))

theorem card_atoms_prod_le (T₁ : AtomTS Atom S X) (T₂ : AtomTS Atom S Y) {k₁ k₂ : ℕ}
    (h₁ : ∀ x, (T₁.atoms x).card ≤ k₁) (h₂ : ∀ y, (T₂.atoms y).card ≤ k₂) (z : X × Y) :
    ((T₁.prod T₂).atoms z).card ≤ k₁ + k₂ :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (h₁ z.1) (h₂ z.2))

/-- Runs of a synchronous product are pairs of runs on the same word. -/
theorem run_prod_iff (T₁ : AtomTS Atom S X) (T₂ : AtomTS Atom S Y) {z z' : X × Y}
    {w : List (S × Atom)} :
    (T₁.prod T₂).Run z w z' ↔ T₁.Run z.1 w z'.1 ∧ T₂.Run z.2 w z'.2 := by
  induction w generalizing z with
  | nil =>
    simp only [run_nil_iff]
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂⟩
  | cons p w ih =>
    simp only [run_cons_iff]
    constructor
    · rintro ⟨y, ⟨hs₁, hs₂⟩, hr⟩
      obtain ⟨hr₁, hr₂⟩ := ih.mp hr
      exact ⟨⟨y.1, hs₁, hr₁⟩, ⟨y.2, hs₂, hr₂⟩⟩
    · rintro ⟨⟨y₁, hs₁, hr₁⟩, ⟨y₂, hs₂, hr₂⟩⟩
      exact ⟨(y₁, y₂), ⟨hs₁, hs₂⟩, ih.mpr ⟨hr₁, hr₂⟩⟩

/-! ### Totalization -/

/-- The step relation of `AtomTS.total`. -/
def totalStep (T : AtomTS Atom S X) : Option X → S × Atom → Option X → Prop
  | some x, p, some y => T.step x p y
  | some x, p, none => ∀ y, ¬T.step x p y
  | none, _, none => True
  | none, _, some _ => False

/-- The totalization of an atom transition system on `Option X`: from `some x` it follows the
steps of the system, and it moves to the sink `none` exactly when the system has no step. -/
def total (T : AtomTS Atom S X) : AtomTS Atom S (Option X) where
  atoms
    | none => ∅
    | some x => T.atoms x
  step := T.totalStep
  smul_eq_of_eqOn π σ o h := by
    cases o with
    | none => rfl
    | some x =>
      rw [Option.smul_some, Option.smul_some, T.smul_eq_of_eqOn π σ x h]
  atoms_smul π o := by
    cases o with
    | none => rfl
    | some x =>
      rw [Option.smul_some]
      exact T.atoms_smul π x
  step_smul π o o' p h := by
    cases o with
    | none =>
      cases o' with
      | none => trivial
      | some _ => exact h.elim
    | some x =>
      cases o' with
      | none =>
        intro y hy
        have hy' := T.step_smul π⁻¹ hy
        rw [inv_smul_smul] at hy'
        have hp : ((p.1, π⁻¹ (π p.2)) : S × Atom) = p := by
          simp
        exact h _ (hp ▸ hy')
      | some y => exact T.step_smul π h
  atoms_step {o o' p} h := by
    cases o with
    | none =>
      cases o' with
      | none => exact Finset.empty_subset _
      | some _ => exact h.elim
    | some x =>
      cases o' with
      | none => exact Finset.empty_subset _
      | some y => exact T.atoms_step h

theorem card_atoms_total_le (T : AtomTS Atom S X) {k : ℕ} (h : ∀ x, (T.atoms x).card ≤ k)
    (o : Option X) : (T.total.atoms o).card ≤ k := by
  cases o with
  | none => exact Nat.zero_le _
  | some x => exact h x

/-- An atom transition system is *functional* if every configuration has at most one successor
on every letter. -/
def Functional (T : AtomTS Atom S X) : Prop :=
  ∀ (x y₁ y₂ : X) (p : S × Atom), T.step x p y₁ → T.step x p y₂ → y₁ = y₂

theorem run_total_none_iff (T : AtomTS Atom S X) {w : List (S × Atom)} {o : Option X} :
    T.total.Run none w o ↔ o = none := by
  induction w with
  | nil => exact (run_nil_iff T.total).trans eq_comm
  | cons p w ih =>
    rw [run_cons_iff]
    constructor
    · rintro ⟨o₁, hs, hr⟩
      cases o₁ with
      | none => exact ih.mp hr
      | some _ => exact hs.elim
    · rintro rfl
      exact ⟨none, trivial, ih.mpr rfl⟩

/-- For a functional system, the totalized run from `some x` along `w` ends in `some y` exactly
when `x` runs to `y`, and in `none` exactly when `x` has no run along `w`. -/
theorem run_total_some_iff (T : AtomTS Atom S X) (hT : T.Functional) {x : X}
    {w : List (S × Atom)} {o : Option X} :
    T.total.Run (some x) w o ↔
      (∃ y, o = some y ∧ T.Run x w y) ∨ (o = none ∧ ∀ y, ¬T.Run x w y) := by
  induction w generalizing x with
  | nil =>
    rw [run_nil_iff]
    constructor
    · rintro rfl
      exact Or.inl ⟨x, rfl, .nil _⟩
    · rintro (⟨y, rfl, hr⟩ | ⟨rfl, hno⟩)
      · rw [(run_nil_iff T).mp hr]
      · exact (hno x (.nil _)).elim
  | cons p w ih =>
    rw [run_cons_iff]
    constructor
    · rintro ⟨o₁, hs, hr⟩
      cases o₁ with
      | none =>
        have ho : o = none := (run_total_none_iff T).mp hr
        refine Or.inr ⟨ho, fun y hy => ?_⟩
        obtain ⟨y₁, hs₁, -⟩ := (run_cons_iff T).mp hy
        exact hs y₁ hs₁
      | some x₁ =>
        rcases ih.mp hr with ⟨y, rfl, hr'⟩ | ⟨rfl, hno⟩
        · exact Or.inl ⟨y, rfl, .cons hs hr'⟩
        · refine Or.inr ⟨rfl, fun y hy => ?_⟩
          obtain ⟨y₁, hs₁, hr₁⟩ := (run_cons_iff T).mp hy
          have hEq : y₁ = x₁ := hT _ _ _ _ hs₁ hs
          subst hEq
          exact hno y hr₁
    · rintro (⟨y, rfl, hr⟩ | ⟨rfl, hno⟩)
      · obtain ⟨x₁, hs₁, hr₁⟩ := (run_cons_iff T).mp hr
        exact ⟨some x₁, hs₁, ih.mpr (Or.inl ⟨y, rfl, hr₁⟩)⟩
      · by_cases hex : ∃ x₁, T.step x p x₁
        · obtain ⟨x₁, hs₁⟩ := hex
          refine ⟨some x₁, hs₁, ih.mpr (Or.inr ⟨rfl, fun y hy => hno y (.cons hs₁ hy)⟩)⟩
        · simp only [not_exists] at hex
          exact ⟨none, hex, (run_total_none_iff T).mpr rfl⟩

end AtomTS

end Cslib.Automata.Register.EffectiveSynthesis
