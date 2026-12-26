/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.KripkeStructure
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Set.BooleanAlgebra

@[expose] public section

namespace Cslib.HMuWanted

universe u v

abbrev Trace (Atom : Type u) := ℕ → Set Atom
abbrev Position (n : ℕ) := Fin n → ℕ
abbrev Assignment (Atom : Type u) (n : ℕ) := Fin n → Trace Atom
abbrev Environment (n : ℕ) := ℕ → Set (Position n)

inductive Body (Atom : Type u) (n : ℕ) where
  | atom : Atom → Fin n → Body Atom n
  | pred : ℕ → Body Atom n
  | next : Fin n → Body Atom n → Body Atom n
  | disj : Body Atom n → Body Atom n → Body Atom n
  | neg : Body Atom n → Body Atom n
  | least : Body Atom n → Body Atom n

/-- Predicate indices are de Bruijn indices. The predicate holds when every occurrence of the
predicate variable with index $x$ (shifted under each least fixpoint) lies under an even number of
negations if the polarity flag is true and under an odd number if it is false, and has a next
operator as its immediate parent (for an occurrence at the root, the guard flag says whether the
enclosing parent is a next). An intervening Boolean connective or fixpoint therefore does not count
as a direct next guard. -/
def Body.positiveGuarded {Atom : Type u} {n : ℕ} :
    Body Atom n → ℕ → Bool → Bool → Prop
  | .atom _ _, _, _, _ => True
  | .pred y, x, positive, guarded => y = x → positive = true ∧ guarded = true
  | .next _ b, x, positive, _ => b.positiveGuarded x positive true
  | .disj b c, x, positive, _ =>
      b.positiveGuarded x positive false ∧ c.positiveGuarded x positive false
  | .neg b, x, positive, _ => b.positiveGuarded x (!positive) false
  | .least b, x, positive, _ => b.positiveGuarded (x + 1) positive false

def Body.wellFormed {Atom : Type u} {n : ℕ} : Body Atom n → Prop
  | .atom _ _ | .pred _ => True
  | .next _ b | .neg b => b.wellFormed
  | .disj b c => b.wellFormed ∧ c.wellFormed
  | .least b => b.wellFormed ∧ b.positiveGuarded 0 true false

def Body.bound {Atom : Type u} {n : ℕ} : Body Atom n → ℕ → Prop
  | .atom _ _, _ => True
  | .pred x, depth => x < depth
  | .next _ b, depth | .neg b, depth => b.bound depth
  | .disj b c, depth => b.bound depth ∧ c.bound depth
  | .least b, depth => b.bound (depth + 1)

def Body.conj {Atom : Type u} {n : ℕ} (b c : Body Atom n) : Body Atom n :=
  .neg (.disj (.neg b) (.neg c))

def Body.lift {Atom : Type u} {n : ℕ} : Body Atom n → ℕ → Body Atom n
  | .atom a p, _ => .atom a p
  | .pred x, cutoff => .pred (if cutoff ≤ x then x + 1 else x)
  | .next p b, cutoff => .next p (b.lift cutoff)
  | .disj b c, cutoff => .disj (b.lift cutoff) (c.lift cutoff)
  | .neg b, cutoff => .neg (b.lift cutoff)
  | .least b, cutoff => .least (b.lift (cutoff + 1))

/-- Complement a free predicate, moving its negation outside its immediate next guard. -/
def Body.complementPred {Atom : Type u} {n : ℕ} : Body Atom n → ℕ → Body Atom n
  | .atom a p, _ => .atom a p
  | .pred y, x => if y = x then .neg (.pred y) else .pred y
  | .next p (.pred y), x =>
      if y = x then .neg (.next p (.pred y)) else .next p (.pred y)
  | .next p b, x => .next p (b.complementPred x)
  | .disj b c, x => .disj (b.complementPred x) (c.complementPred x)
  | .neg b, x => .neg (b.complementPred x)
  | .least b, x => .least (b.complementPred (x + 1))

def Body.greatest {Atom : Type u} {n : ℕ} (b : Body Atom n) : Body Atom n :=
  .neg (.least (.neg (b.complementPred 0)))

def Body.globally {Atom : Type u} {n : ℕ} (p : Fin n) (b : Body Atom n) : Body Atom n :=
  (Body.conj (b.lift 0) (.next p (.pred 0))).greatest

def Body.eventually {Atom : Type u} {n : ℕ} (p : Fin n) (b : Body Atom n) : Body Atom n :=
  .least (.disj (b.lift 0) (.next p (.pred 0)))

def advance {n : ℕ} (p : Fin n) (k : ℕ) (j : Position n) : Position n :=
  Function.update j p (j p + k)

def push {n : ℕ} (s : Set (Position n)) (ρ : Environment n) : Environment n
  | 0 => s
  | x + 1 => ρ x

inductive Prefix (Matrix : ℕ → Type u) : ℕ → Type u where
  | matrix {n : ℕ} : Matrix n → Prefix Matrix n
  | existsPath {n : ℕ} : Prefix Matrix (n + 1) → Prefix Matrix n
  | forallPath {n : ℕ} : Prefix Matrix (n + 1) → Prefix Matrix n

def Prefix.valid {Matrix : ℕ → Type u} (validMatrix : {n : ℕ} → Matrix n → Prop) :
    {n : ℕ} → Prefix Matrix n → Prop
  | _, .matrix b => validMatrix b
  | _, .existsPath φ | _, .forallPath φ => φ.valid validMatrix

abbrev Formula (Atom : Type u) (n : ℕ) := Prefix (Body Atom) n

def closed {Atom : Type u} (φ : Formula Atom 0) : Prop :=
  φ.valid (fun b => b.bound 0)

abbrev ClosedFormula (Atom : Type u) :=
  {φ : Formula Atom 0 // φ.valid (fun b => b.wellFormed) ∧ closed φ}

def satisfies {Atom : Type u}
    (denote : {n : ℕ} → Body Atom n → Assignment Atom n → Environment n → Set (Position n))
    (traces : Set (Trace Atom)) : {n : ℕ} → Formula Atom n → Assignment Atom n → Prop
  | _, .matrix b, paths => (fun _ => 0) ∈ denote b paths (fun _ => ∅)
  | _, .existsPath φ, paths => ∃ t ∈ traces, satisfies denote traces φ (Fin.cons t paths)
  | _, .forallPath φ, paths => ∀ t ∈ traces, satisfies denote traces φ (Fin.cons t paths)

/-- A Kripke structure with finitely many states, a single initial state and a total transition
relation, in which every state has a successor; this is the form of Kripke structure the source
uses. -/
structure FiniteModel (State : Type v) (Atom : Type u) where
  kripke : Cslib.KripkeStructure State Atom
  initialState : State
  finite : Finite State
  initial_eq : kripke.initial = {initialState}
  serial : ∀ s, ∃ t, kripke.lts.Tr s () t

def modelTraces {State : Type v} {Atom : Type u} (K : FiniteModel State Atom) :
    Set (Trace Atom) :=
  {t | ∃ run : ℕ → State, run 0 = K.initialState ∧ K.kripke.lts.OmegaRun run ∧
    t = fun k => {a | K.kripke.label (run k) a}}

def modelChecking {State : Type v} {Atom : Type u}
    (denote : {n : ℕ} → Body Atom n → Assignment Atom n → Environment n → Set (Position n))
    (K : FiniteModel State Atom) (φ : ClosedFormula Atom) : Prop :=
  satisfies denote (modelTraces K) φ.val Fin.elim0

def satisfiable {Atom : Type u}
    (denote : {n : ℕ} → Body Atom n → Assignment Atom n → Environment n → Set (Position n))
    (φ : ClosedFormula Atom) : Prop :=
  ∃ traces : Set (Trace Atom), traces.Nonempty ∧ satisfies denote traces φ.val Fin.elim0

inductive SynchronousBody (Atom : Type u) (n : ℕ) where
  | atom : Atom → Fin n → SynchronousBody Atom n
  | next : SynchronousBody Atom n → SynchronousBody Atom n
  | until : SynchronousBody Atom n → SynchronousBody Atom n → SynchronousBody Atom n
  | disj : SynchronousBody Atom n → SynchronousBody Atom n → SynchronousBody Atom n
  | neg : SynchronousBody Atom n → SynchronousBody Atom n

def synchronousDenote {Atom : Type u} {n : ℕ} :
    SynchronousBody Atom n → Assignment Atom n → Set (Position n)
  | .atom a p, paths => {j | a ∈ paths p (j p)}
  | .next b, paths => {j | (fun p => j p + 1) ∈ synchronousDenote b paths}
  | .until b c, paths => {j | ∃ k : ℕ,
      (fun p => j p + k) ∈ synchronousDenote c paths ∧
      ∀ l < k, (fun p => j p + l) ∈ synchronousDenote b paths}
  | .disj b c, paths => synchronousDenote b paths ∪ synchronousDenote c paths
  | .neg b, paths => (synchronousDenote b paths)ᶜ

def hyperLTLSatisfies {Atom : Type u} (traces : Set (Trace Atom)) :
    {n : ℕ} → Prefix (SynchronousBody Atom) n → Assignment Atom n → Prop
  | _, .matrix b, paths => (fun _ => 0) ∈ synchronousDenote b paths
  | _, .existsPath φ, paths => ∃ t ∈ traces, hyperLTLSatisfies traces φ (Fin.cons t paths)
  | _, .forallPath φ, paths => ∀ t ∈ traces, hyperLTLSatisfies traces φ (Fin.cons t paths)

def translatePrefix {Atom : Type u}
    (translate : {n : ℕ} → SynchronousBody Atom n → Body Atom n) :
    {n : ℕ} → Prefix (SynchronousBody Atom) n → Formula Atom n
  | _, .matrix b => .matrix (translate b)
  | _, .existsPath φ => .existsPath (translatePrefix translate φ)
  | _, .forallPath φ => .forallPath (translatePrefix translate φ)

structure Calculus (Atom : Type u) where
  denote : {n : ℕ} → Body Atom n → Assignment Atom n → Environment n → Set (Position n)
  atom_eq : ∀ (n : ℕ) (a : Atom) (p : Fin n) (paths : Assignment Atom n) (ρ : Environment n),
    denote (.atom a p) paths ρ = {j | a ∈ paths p (j p)}
  pred_eq : ∀ (n x : ℕ) (paths : Assignment Atom n) (ρ : Environment n),
    denote (.pred x) paths ρ = ρ x
  next_eq : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n)
      (paths : Assignment Atom n) (ρ : Environment n),
    denote (.next p b) paths ρ = {j | advance p 1 j ∈ denote b paths ρ}
  disj_eq : ∀ (n : ℕ) (b c : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n),
    denote (.disj b c) paths ρ = denote b paths ρ ∪ denote c paths ρ
  neg_eq : ∀ (n : ℕ) (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n),
    denote (.neg b) paths ρ = (denote b paths ρ)ᶜ
  monotone_body : ∀ (n : ℕ) (b : Body Atom n)
      (paths : Assignment Atom n) (ρ : Environment n),
    b.wellFormed → b.positiveGuarded 0 true false →
      Monotone (fun s => denote b paths (push s ρ))
  least_eq : ∀ (n : ℕ) (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n)
      (hw : b.wellFormed) (hg : b.positiveGuarded 0 true false),
    denote (.least b) paths ρ =
      (⟨fun s => denote b paths (push s ρ), monotone_body n b paths ρ hw hg⟩ :
        Set (Position n) →o Set (Position n)).lfp
  greatest_valid : ∀ (n : ℕ) (b : Body Atom n),
    b.wellFormed → b.positiveGuarded 0 true false → b.greatest.wellFormed
  greatest_eq : ∀ (n : ℕ) (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n)
      (hw : b.wellFormed) (hg : b.positiveGuarded 0 true false),
    denote b.greatest paths ρ =
      (⟨fun s => denote b paths (push s ρ), monotone_body n b paths ρ hw hg⟩ :
        Set (Position n) →o Set (Position n)).gfp
  globally_valid : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n),
    b.wellFormed → (Body.globally p b).wellFormed
  eventually_valid : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n),
    b.wellFormed → (Body.eventually p b).wellFormed
  globally_eq : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n)
      (paths : Assignment Atom n) (ρ : Environment n), b.wellFormed →
    denote (Body.globally p b) paths ρ = {j | ∀ k : ℕ, advance p k j ∈ denote b paths ρ}
  eventually_eq : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n)
      (paths : Assignment Atom n) (ρ : Environment n), b.wellFormed →
    denote (Body.eventually p b) paths ρ = {j | ∃ k : ℕ, advance p k j ∈ denote b paths ρ}
  translate : {n : ℕ} → SynchronousBody Atom n → Body Atom n
  translate_valid : ∀ (n : ℕ) (b : SynchronousBody Atom n),
    (translate b).wellFormed ∧ (translate b).bound 0
  translate_eq : ∀ (n : ℕ) (b : SynchronousBody Atom n)
      (paths : Assignment Atom n) (ρ : Environment n),
    denote (translate b) paths ρ = synchronousDenote b paths
  hyperltl_eq : ∀ (n : ℕ) (traces : Set (Trace Atom))
      (φ : Prefix (SynchronousBody Atom) n) (paths : Assignment Atom n),
    satisfies denote traces (translatePrefix translate φ) paths ↔ hyperLTLSatisfies traces φ paths

end Cslib.HMuWanted

end

namespace Cslib.HMuWanted

universe u

private def denoteBody {Atom : Type u} {n : ℕ} :
    Body Atom n → Assignment Atom n → Environment n → Set (Position n)
  | .atom a p, paths, _ => {j | a ∈ paths p (j p)}
  | .pred x, _, ρ => ρ x
  | .next p b, paths, ρ => advance p 1 ⁻¹' denoteBody b paths ρ
  | .disj b c, paths, ρ => denoteBody b paths ρ ∪ denoteBody c paths ρ
  | .neg b, paths, ρ => (denoteBody b paths ρ)ᶜ
  | .least b, paths, ρ => sInf {s | denoteBody b paths (push s ρ) ⊆ s}

section

variable {Atom : Type u} {n : ℕ}

private theorem denote_polarity (b : Body Atom n) (paths : Assignment Atom n) (x : ℕ)
    (positive guarded : Bool) {ρ σ : Environment n}
    (heq : ∀ y ≠ x, ρ y = σ y) (hle : if positive then ρ x ⊆ σ x else σ x ⊆ ρ x)
    (hg : b.positiveGuarded x positive guarded) :
    denoteBody b paths ρ ⊆ denoteBody b paths σ := by
  induction b generalizing x positive guarded ρ σ with
  | atom => exact le_rfl
  | pred y =>
    by_cases hy : y = x
    · subst y
      simpa only [denoteBody, (hg rfl).1, ite_true] using hle
    · rw [denoteBody, denoteBody, heq y hy]
  | next p b ih => exact Set.preimage_mono (ih x positive true heq hle hg)
  | disj b c ihb ihc =>
    exact Set.union_subset_union (ihb x positive false heq hle hg.1)
      (ihc x positive false heq hle hg.2)
  | neg b ih =>
    apply Set.compl_subset_compl.mpr (ih x (!positive) false (fun y hy => (heq y hy).symm) ?_ hg)
    cases positive <;> exact hle
  | least b ih =>
    apply sInf_le_sInf
    intro s hs
    exact (ih (x + 1) positive false (ρ := push s ρ) (σ := push s σ)
      (by
        intro y hy
        cases y with
        | zero => rfl
        | succ y => exact heq y (fun h => hy (congrArg Nat.succ h))) hle hg).trans hs

private theorem denote_mono (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n)
    (hg : b.positiveGuarded 0 true false) : Monotone (fun s => denoteBody b paths (push s ρ)) := by
  intro s t hst
  refine denote_polarity b paths 0 true false ?_ hst hg
  intro i hi
  cases i with
  | zero => exact (hi rfl).elim
  | succ => rfl

private def bodyMap (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n)
    (hg : b.positiveGuarded 0 true false) : Set (Position n) →o Set (Position n) :=
  ⟨fun s => denoteBody b paths (push s ρ), denote_mono b paths ρ hg⟩

private theorem denote_least (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n)
    (hg : b.positiveGuarded 0 true false) : denoteBody (.least b) paths ρ =
      (bodyMap b paths ρ hg).lfp := rfl

private def liftIndex (cutoff x : ℕ) : ℕ := if cutoff ≤ x then x + 1 else x

private theorem liftIndex_succ (k x : ℕ) : liftIndex (k + 1) (x + 1) = liftIndex k x + 1 := by
  simp only [liftIndex, Nat.succ_le_succ_iff]
  split <;> rfl

private theorem guarded_lift (b : Body Atom n) (k y : ℕ) (q g : Bool)
    (h : ∀ x, liftIndex k x = y → b.positiveGuarded x q g) :
    (b.lift k).positiveGuarded y q g := by
  induction b generalizing k y q g with
  | atom => trivial
  | pred x => exact fun hx => h x hx rfl
  | next p b ih => exact ih k y q true h
  | disj b c ihb ihc => exact
      ⟨ihb k y q false (fun x hx => (h x hx).1), ihc k y q false (fun x hx => (h x hx).2)⟩
  | neg b ih => exact ih k y (!q) false h
  | least b ih =>
    refine ih (k + 1) (y + 1) q false ?_
    intro x hx
    cases x with
    | zero => simp [liftIndex] at hx
    | succ x => exact h x (Nat.succ.inj (by simpa only [liftIndex_succ] using hx))

private theorem lift_valid (b : Body Atom n) (k : ℕ) (h : b.wellFormed) :
    (b.lift k).wellFormed := by
  induction b generalizing k with
  | atom | pred => trivial
  | next p b ih | neg b ih => exact ih k h
  | disj b c ihb ihc => exact ⟨ihb k h.1, ihc k h.2⟩
  | least b ih =>
    refine ⟨ih (k + 1) h.1, guarded_lift b (k + 1) 0 true false fun x hx => ?_⟩
    have hx0 : x = 0 := by
      unfold liftIndex at hx
      split at hx <;> omega
    exact hx0 ▸ h.2

private theorem lift_guard_gap (b : Body Atom n) (k : ℕ) (q g : Bool) :
    (b.lift k).positiveGuarded k q g :=
  guarded_lift b k k q g fun x hx => by
    unfold liftIndex at hx
    split at hx <;> omega

private theorem denote_lift (b : Body Atom n) (paths : Assignment Atom n) (k : ℕ)
    {ρ σ : Environment n} (h : ∀ x, σ (liftIndex k x) = ρ x) :
    denoteBody (b.lift k) paths σ = denoteBody b paths ρ := by
  induction b generalizing k ρ σ with
  | atom => rfl
  | pred x => exact h x
  | next p b ih | neg b ih => simp only [Body.lift, denoteBody, ih k h]
  | disj b c ihb ihc => simp only [Body.lift, denoteBody, ihb k h, ihc k h]
  | least b ih =>
    have hp (s : Set (Position n)) : ∀ x, push s σ (liftIndex (k + 1) x) = push s ρ x := by
      intro x
      cases x with
      | zero => rfl
      | succ x => simpa only [liftIndex_succ, push] using h x
    simp only [Body.lift, denoteBody, ih (k + 1) (hp _)]

private theorem denote_lift_zero (b : Body Atom n) (paths : Assignment Atom n)
    (ρ : Environment n) (s : Set (Position n)) :
    denoteBody (b.lift 0) paths (push s ρ) = denoteBody b paths ρ :=
  denote_lift b paths 0 (fun x => by simp [liftIndex, push])

private theorem guarded_complement (b : Body Atom n) (x y : ℕ) (q g : Bool)
    (hroot : g = true → b ≠ .pred x) (h : b.positiveGuarded y q g) :
    (b.complementPred x).positiveGuarded y (if y = x then !q else q) g := by
  induction b generalizing x y q g with
  | atom => trivial
  | pred z =>
    by_cases hz : z = x
    · subst z
      by_cases hy : y = x
      · subst y
        exact (hroot (h rfl).2 rfl).elim
      · simp [Body.complementPred, Body.positiveGuarded, Ne.symm hy]
    · simp only [Body.complementPred, ite_eq_right hz, Body.positiveGuarded]
      rintro rfl
      simpa only [ite_eq_right hz] using h rfl
  | next p b ih =>
    cases b with
    | pred z =>
      by_cases hz : z = x
      · subst z
        by_cases hy : y = x
        · subst y
          simpa [Body.complementPred, Body.positiveGuarded] using h
        · simp [Body.complementPred, Body.positiveGuarded, Ne.symm hy]
      · simp only [Body.complementPred, ite_eq_right hz, Body.positiveGuarded]
        rintro rfl
        simpa only [ite_eq_right hz] using h rfl
    | atom _ _ | next _ _ | disj _ _ | neg _ | least _ =>
      exact ih x y q true (fun _ h => by cases h) h
  | disj b c ihb ihc =>
    exact ⟨ihb x y q false (by simp) h.1, ihc x y q false (by simp) h.2⟩
  | neg b ih =>
    simpa only [Body.complementPred, Body.positiveGuarded, Bool.not_not, apply_ite] using
      ih x y (!q) false (by simp) h
  | least b ih =>
    simpa only [Body.complementPred, Body.positiveGuarded, Nat.add_right_cancel_iff] using
      ih (x + 1) (y + 1) q false (by simp) h

private theorem complement_valid (b : Body Atom n) (x : ℕ) (h : b.wellFormed) :
    (b.complementPred x).wellFormed := by
  induction b generalizing x with
  | atom => trivial
  | pred y => unfold Body.complementPred; split <;> trivial
  | next p b ih =>
    cases b with
    | pred y => unfold Body.complementPred; split <;> trivial
    | atom _ _ | next _ _ | disj _ _ | neg _ | least _ =>
      exact ih x h
  | disj b c ihb ihc => exact ⟨ihb x h.1, ihc x h.2⟩
  | neg b ih => exact ih x h
  | least b ih =>
    refine ⟨ih (x + 1) h.1, ?_⟩
    simpa using guarded_complement b (x + 1) 0 true false (by simp) h.2

private theorem greatest_valid (b : Body Atom n) (hw : b.wellFormed)
    (hg : b.positiveGuarded 0 true false) : b.greatest.wellFormed :=
  ⟨complement_valid b 0 hw, by
    change (b.complementPred 0).positiveGuarded 0 false false
    simpa using guarded_complement b 0 0 true false (by simp) hg⟩

private theorem denote_complement (b : Body Atom n) (paths : Assignment Atom n) (x : ℕ)
    {ρ σ : Environment n} (h : ∀ y, σ y = if y = x then (ρ y)ᶜ else ρ y) :
    denoteBody (b.complementPred x) paths ρ = denoteBody b paths σ := by
  induction b generalizing x ρ σ with
  | atom => rfl
  | pred y => by_cases hy : y = x <;> simp [Body.complementPred, denoteBody, h y, h x, hy]
  | next p b ih =>
    cases b with
    | pred y =>
      by_cases hy : y = x <;>
        simp [Body.complementPred, denoteBody, h y, h x, hy]
    | atom _ _ | next _ _ | disj _ _ | neg _ | least _ =>
      exact congrArg (fun s => advance p 1 ⁻¹' s) (ih x h)
  | disj b c ihb ihc => simp only [Body.complementPred, denoteBody, ihb x h, ihc x h]
  | neg b ih => simp only [Body.complementPred, denoteBody, ih x h]
  | least b ih =>
    have hp (s : Set (Position n)) (y : ℕ) :
        push s σ y = if y = x + 1 then (push s ρ y)ᶜ else push s ρ y := by
      cases y with
      | zero => simp [push]
      | succ y => simpa only [Nat.add_right_cancel_iff, push] using h y
    simp only [Body.complementPred, denoteBody, ih (x + 1) (hp _)]

private theorem denote_greatest (b : Body Atom n) (paths : Assignment Atom n)
    (ρ : Environment n) (hg : b.positiveGuarded 0 true false) :
    denoteBody b.greatest paths ρ = (bodyMap b paths ρ hg).gfp := by
  classical
  let f := bodyMap b paths ρ hg
  have hdual (s : Set (Position n)) :
      denoteBody (.neg (b.complementPred 0)) paths (push s ρ) = (f sᶜ)ᶜ := by
    change (denoteBody (b.complementPred 0) paths (push s ρ))ᶜ =
      (denoteBody b paths (push sᶜ ρ))ᶜ
    rw [denote_complement b paths 0 (σ := push sᶜ ρ)]
    intro y
    cases y <;> simp [push]
  ext j
  change (¬ ∀ s, denoteBody (.neg (b.complementPred 0)) paths (push s ρ) ⊆ s → j ∈ s) ↔
    j ∈ f.gfp
  simp only [hdual]
  constructor
  · intro h
    by_contra hj
    apply h
    intro s hs
    have hpost : sᶜ ⊆ f sᶜ := by simpa using Set.compl_subset_compl.mpr hs
    by_contra hjs
    exact hj (f.le_gfp hpost hjs)
  · intro hj h
    have hpre : (f ((f.gfp)ᶜ)ᶜ)ᶜ ⊆ (f.gfp)ᶜ := by rw [compl_compl, f.map_gfp]
    exact h (f.gfp)ᶜ hpre hj

private theorem conj_guarded (b c : Body Atom n) (x : ℕ)
    (hb : b.positiveGuarded x true false) (hc : c.positiveGuarded x true false) :
    (b.conj c).positiveGuarded x true false := ⟨hb, hc⟩

private theorem denote_conj (b c : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n) :
    denoteBody (b.conj c) paths ρ = denoteBody b paths ρ ∩ denoteBody c paths ρ := by
  simp only [Body.conj, denoteBody, Set.compl_union, compl_compl]

private theorem globally_guarded (p : Fin n) (b : Body Atom n) :
    ((b.lift 0).conj (.next p (.pred 0))).positiveGuarded 0 true false :=
  conj_guarded _ _ 0 (lift_guard_gap b 0 true false) (fun _ => ⟨rfl, rfl⟩)

private theorem eventually_guarded (p : Fin n) (b : Body Atom n) :
    (Body.disj (b.lift 0) (.next p (.pred 0))).positiveGuarded 0 true false :=
  ⟨lift_guard_gap b 0 true false, fun _ => ⟨rfl, rfl⟩⟩

private theorem globally_valid (p : Fin n) (b : Body Atom n) (hw : b.wellFormed) :
    (b.globally p).wellFormed :=
  greatest_valid _ ⟨lift_valid b 0 hw, trivial⟩ (globally_guarded p b)

private theorem eventually_valid (p : Fin n) (b : Body Atom n) (hw : b.wellFormed) :
    (b.eventually p).wellFormed :=
  ⟨⟨lift_valid b 0 hw, trivial⟩, eventually_guarded p b⟩

open Function

private theorem lfp_until {α : Type*} (f : Set α →o Set α) (step : α → α) (r t : Set α)
    (hf : ∀ s, f s = t ∪ (r ∩ step ⁻¹' s)) :
    f.lfp = {j | ∃ k : ℕ, step^[k] j ∈ t ∧ ∀ l < k, step^[l] j ∈ r} := by
  apply le_antisymm
  · apply f.lfp_le
    rw [hf]
    rintro j (hj | ⟨hr, k, hk, hall⟩)
    · exact ⟨0, hj, fun l hl => (Nat.not_lt_zero l hl).elim⟩
    · refine ⟨k + 1, ?_, ?_⟩
      · rwa [iterate_succ_apply]
      · intro l hl
        cases l with
        | zero => exact hr
        | succ l => rw [iterate_succ_apply]; exact hall l (Nat.lt_of_succ_lt_succ hl)
  · rintro j ⟨k, hk, hall⟩
    induction k generalizing j with
    | zero =>
      rw [← f.map_lfp, hf]
      exact Or.inl hk
    | succ k ih =>
      rw [← f.map_lfp, hf]
      refine Or.inr ⟨hall 0 (Nat.zero_lt_succ k), ih (j := step j) ?_ ?_⟩
      · rwa [← iterate_succ_apply]
      · intro l hl
        rw [← iterate_succ_apply]
        exact hall (l + 1) (Nat.succ_lt_succ hl)

private theorem gfp_always {α : Type*} (f : Set α →o Set α) (step : α → α) (r : Set α)
    (hf : ∀ s, f s = r ∩ step ⁻¹' s) :
    f.gfp = {j | ∀ k : ℕ, step^[k] j ∈ r} := by
  apply le_antisymm
  · have hfix : f.gfp ⊆ r ∩ step ⁻¹' f.gfp := by rw [← hf, f.map_gfp]
    intro j hj k
    induction k generalizing j with
    | zero => exact (hfix hj).1
    | succ k ih => rw [iterate_succ_apply]; exact ih (hfix hj).2
  · apply f.le_gfp
    rw [hf]
    intro j hj
    exact ⟨hj 0, fun k => by rw [← iterate_succ_apply]; exact hj (k + 1)⟩

private theorem iterate_advance (p : Fin n) (k : ℕ) (j : Position n) :
    (advance p 1)^[k] j = advance p k j := by
  induction k generalizing j with
  | zero => simp [advance]
  | succ k ih =>
    rw [iterate_succ_apply, ih]
    funext i
    by_cases hi : i = p
    · subst i
      simp [advance, Nat.add_right_comm, Nat.add_assoc]
    · simp [advance, Function.update_of_ne hi]

private theorem denote_globally (p : Fin n) (b : Body Atom n) (paths : Assignment Atom n)
    (ρ : Environment n) :
    denoteBody (b.globally p) paths ρ = {j | ∀ k : ℕ, advance p k j ∈ denoteBody b paths ρ} := by
  unfold Body.globally
  rw [denote_greatest _ paths ρ (globally_guarded p b), gfp_always _ (advance p 1)
    (denoteBody b paths ρ)]
  · simp only [iterate_advance]
  · intro s
    change denoteBody ((b.lift 0).conj (.next p (.pred 0))) paths (push s ρ) = _
    rw [denote_conj, denote_lift_zero]
    rfl

private theorem denote_eventually (p : Fin n) (b : Body Atom n) (paths : Assignment Atom n)
    (ρ : Environment n) :
    denoteBody (b.eventually p) paths ρ = {j | ∃ k : ℕ, advance p k j ∈ denoteBody b paths ρ} := by
  unfold Body.eventually
  rw [denote_least _ paths ρ (eventually_guarded p b), lfp_until _ (advance p 1) Set.univ
    (denoteBody b paths ρ)]
  · simp only [iterate_advance, Set.mem_univ, implies_true, and_true]
  · intro s
    change denoteBody (.disj (b.lift 0) (.next p (.pred 0))) paths (push s ρ) = _
    rw [denoteBody, denote_lift_zero, Set.univ_inter]
    rfl

-- Apply next once to each of the first k coordinates.
private def nextPrefix : ℕ → Body Atom n → Body Atom n
  | 0, b => b
  | k + 1, b => if h : k < n then .next ⟨k, h⟩ (nextPrefix k b) else nextPrefix k b

private theorem nextPrefix_valid (k d : ℕ) (b : Body Atom n)
    (h : b.wellFormed ∧ b.bound d) : (nextPrefix k b).wellFormed ∧ (nextPrefix k b).bound d := by
  induction k with
  | zero => exact h
  | succ k ih => unfold nextPrefix; split <;> exact ih

private theorem nextPrefix_guarded (k : ℕ) (hk : k ≤ n) (hpos : 0 < k) (g : Bool) :
    (nextPrefix k (.pred 0 : Body Atom n)).positiveGuarded 0 true g := by
  induction k generalizing g with
  | zero => omega
  | succ k ih =>
    rw [nextPrefix, dite_eq_left (Nat.lt_of_succ_le hk), Body.positiveGuarded]
    cases k with
    | zero => exact fun _ => ⟨rfl, rfl⟩
    | succ k => exact ih (by omega) (by omega) true

private theorem denote_nextPrefix (b : Body Atom n) (paths : Assignment Atom n)
    (ρ : Environment n) (k : ℕ) (hk : k ≤ n) : denoteBody (nextPrefix k b) paths ρ =
      (fun j (i : Fin n) => j i + (if i.val < k then 1 else 0)) ⁻¹' denoteBody b paths ρ := by
  induction k with
  | zero => simp [nextPrefix]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    rw [nextPrefix, dite_eq_left hkn, denoteBody, ih hkn.le, Set.preimage_preimage]
    congr 1
    funext j i
    by_cases hi : i = ⟨k, hkn⟩
    · subst i
      simp [advance]
    · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
      have hlt : i.val < k + 1 ↔ i.val < k := by omega
      simp [advance, Function.update_of_ne hi, hlt]

private def advanceAll (j : Position n) : Position n := fun p => j p + 1

private theorem denote_nextAll (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n) :
    denoteBody (nextPrefix n b) paths ρ = advanceAll ⁻¹' denoteBody b paths ρ := by
  simp only [denote_nextPrefix b paths ρ n le_rfl, Fin.isLt, ite_true]
  rfl

private theorem iterate_advanceAll (k : ℕ) (j : Position n) :
    advanceAll^[k] j = fun p => j p + k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, ih]
    funext p
    simp [advanceAll, Nat.add_assoc, Nat.add_comm 1 k]

private theorem bound_succ (b : Body Atom n) (d : ℕ) (h : b.bound d) : b.bound (d + 1) := by
  induction b generalizing d with
  | atom => trivial
  | pred x => exact Nat.lt_succ_of_lt h
  | next p b ih | neg b ih => exact ih d h
  | disj b c ihb ihc => exact ⟨ihb d h.1, ihc d h.2⟩
  | least b ih => exact ih (d + 1) h

private theorem lift_eq_of_bound (b : Body Atom n) (d : ℕ) (h : b.bound d) : b.lift d = b := by
  induction b generalizing d with
  | atom => rfl
  | pred x => simp [Body.lift, Nat.not_le_of_lt (show x < d from h)]
  | next p b ih | neg b ih => simp only [Body.lift, ih d h]
  | disj b c ihb ihc => simp only [Body.lift, ihb d h.1, ihc d h.2]
  | least b ih => simp only [Body.lift, ih (d + 1) h]

private theorem until_guarded (b c : Body Atom n) (hb : b.bound 0) (hc : c.bound 0)
    (hn : 0 < n) :
    (Body.disj c (b.conj (nextPrefix n (.pred 0)))).positiveGuarded 0 true false :=
  ⟨lift_eq_of_bound c 0 hc ▸ lift_guard_gap c 0 true false,
    conj_guarded _ _ 0 (lift_eq_of_bound b 0 hb ▸ lift_guard_gap b 0 true false)
      (nextPrefix_guarded n le_rfl hn false)⟩

private def translateBody : SynchronousBody Atom n → Body Atom n
  | .atom a p => .atom a p
  | .next b => nextPrefix n (translateBody b)
  | .until b c => .least (.disj (translateBody c) ((translateBody b).conj (nextPrefix n (.pred 0))))
  | .disj b c => .disj (translateBody b) (translateBody c)
  | .neg b => .neg (translateBody b)

private theorem synchronous_pos (b : SynchronousBody Atom n) : 0 < n := by
  induction b with
  | atom a p => exact Nat.zero_lt_of_lt p.isLt
  | next b ih | neg b ih => exact ih
  | «until» b c ihb ihc | disj b c ihb ihc => exact ihb

private theorem translateBody_valid (b : SynchronousBody Atom n) :
    (translateBody b).wellFormed ∧ (translateBody b).bound 0 := by
  induction b with
  | atom => exact ⟨trivial, trivial⟩
  | next b ih => exact nextPrefix_valid n 0 _ ih
  | «until» b c ihb ihc =>
    have hnext := nextPrefix_valid n 1 (.pred 0 : Body Atom n) ⟨trivial, Nat.zero_lt_succ 0⟩
    exact ⟨⟨⟨ihc.1, ihb.1, hnext.1⟩, until_guarded _ _ ihb.2 ihc.2 (synchronous_pos b)⟩,
      ⟨bound_succ _ 0 ihc.2, bound_succ _ 0 ihb.2, hnext.2⟩⟩
  | disj b c ihb ihc => exact ⟨⟨ihb.1, ihc.1⟩, ⟨ihb.2, ihc.2⟩⟩
  | neg b ih => exact ih

private theorem denote_until (b c : Body Atom n) (hb : b.bound 0) (hc : c.bound 0) (hn : 0 < n)
    (paths : Assignment Atom n) (ρ : Environment n) :
    denoteBody (.least (.disj c (b.conj (nextPrefix n (.pred 0))))) paths ρ =
      {j | ∃ k : ℕ, (fun p => j p + k) ∈ denoteBody c paths ρ ∧
        ∀ l < k, (fun p => j p + l) ∈ denoteBody b paths ρ} := by
  rw [denote_least _ paths ρ (until_guarded b c hb hc hn),
    lfp_until _ advanceAll (denoteBody b paths ρ) (denoteBody c paths ρ)]
  · simp only [iterate_advanceAll]
  · intro s
    have hclosed (d : Body Atom n) (hd : d.bound 0) :
        denoteBody d paths (push s ρ) = denoteBody d paths ρ :=
      by simpa only [lift_eq_of_bound d 0 hd] using denote_lift_zero d paths ρ s
    change denoteBody (.disj c (b.conj (nextPrefix n (.pred 0)))) paths (push s ρ) = _
    rw [denoteBody, denote_conj, hclosed b hb, hclosed c hc, denote_nextAll]
    rfl

private theorem translateBody_eq (b : SynchronousBody Atom n) (paths : Assignment Atom n)
    (ρ : Environment n) : denoteBody (translateBody b) paths ρ = synchronousDenote b paths := by
  induction b with
  | atom => rfl
  | next b ih => simp only [translateBody, denote_nextAll, ih, synchronousDenote]; rfl
  | «until» b c ihb ihc =>
    simp only [translateBody, denote_until _ _ (translateBody_valid b).2 (translateBody_valid c).2
      (synchronous_pos b), ihb, ihc, synchronousDenote]
  | disj b c ihb ihc => simp only [translateBody, denoteBody, synchronousDenote, ihb, ihc]
  | neg b ih => simp only [translateBody, denoteBody, synchronousDenote, ih]

end

private theorem translatePrefix_eq {Atom : Type u} (traces : Set (Trace Atom))
    {n : ℕ} (φ : Prefix (SynchronousBody Atom) n) (paths : Assignment Atom n) :
    satisfies denoteBody traces (translatePrefix translateBody φ) paths ↔
      hyperLTLSatisfies traces φ paths := by
  induction φ with
  | matrix b => simp only [translatePrefix, satisfies, hyperLTLSatisfies, translateBody_eq]
  | existsPath φ ih | forallPath φ ih =>
    simp only [translatePrefix, satisfies, hyperLTLSatisfies, ih]

/-- The fixpoint calculus H_μ for asynchronous hyperproperties, over a finite alphabet.
`Body` gives the atom, predicate, path-indexed next, disjunction, negation, and least-fixpoint
grammar; `Formula` adds the outer existential and universal path quantifiers. `closed` checks
predicate binding; path binding is enforced by the finite indices and the quantifier contexts.
`ClosedFormula` also requires positive, directly next-guarded fixpoints. Each denotation is a
set of vectors in ℕⁿ,
with Boolean set operations and least fixpoints of monotone operators. A next advances only
its own coordinate, allowing arbitrarily many steps on another path. Greatest fixpoints and
path-specific globally and eventually are derived without variable capture.

`satisfies` evaluates matrices at the zero vector and quantifies over the given trace set.
`modelChecking` uses labelled infinite runs from the unique initial state of `FiniteModel`;
the explicit finite-state, singleton-initial, and total-transition conditions match the
source's Kripke structures. `satisfiable` ranges over nonempty trace sets. `translate` preserves
the synchronous next/until semantics and path-quantifier prefix of HyperLTL.

Source: J. O. Gutsfeld, M. Müller-Olm, and C. Ohrem, “Automata and fixpoints for asynchronous
hyperproperties”, PACMPL 5 (POPL), 2021, pp. 1–29, doi:10.1145/3434319;
arXiv:2010.11605v1, preliminaries and “A μ-calculus for Hyperproperties”. -/
public def fixpointCalculus (Atom : Type u) [Finite Atom] : Calculus Atom where
  denote := denoteBody
  atom_eq _ _ _ _ _ := rfl
  pred_eq _ _ _ _ := rfl
  next_eq _ _ _ _ _ := rfl
  disj_eq _ _ _ _ _ := rfl
  neg_eq _ _ _ _ := rfl
  monotone_body _ b paths ρ _ hg := denote_mono b paths ρ hg
  least_eq _ b paths ρ _ hg := denote_least b paths ρ hg
  greatest_valid _ b hw hg := greatest_valid b hw hg
  greatest_eq _ b paths ρ _ hg := denote_greatest b paths ρ hg
  globally_valid _ p b hw := globally_valid p b hw
  eventually_valid _ p b hw := eventually_valid p b hw
  globally_eq _ p b paths ρ _ := denote_globally p b paths ρ
  eventually_eq _ p b paths ρ _ := denote_eventually p b paths ρ
  translate := translateBody
  translate_valid _ b := translateBody_valid b
  translate_eq _ b paths ρ := translateBody_eq b paths ρ
  hyperltl_eq _ traces φ paths := translatePrefix_eq traces φ paths

end Cslib.HMuWanted
