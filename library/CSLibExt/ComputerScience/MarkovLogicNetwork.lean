/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.MarkovRandomField
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.ModelTheory.Semantics
public import MathlibExt.ModelTheory.RelationalLanguage

/-!
# Finite relational Markov logic networks

First-order grounding semantics and Gibbs factorization of the resulting distribution.

A finite family of first-order formulas with real log-weights over a finite relational
vocabulary defines a strictly positive normalized log-linear distribution over Boolean worlds.
This module bundles the formulas and their log-weights in `MarkovLogicNetwork`. For a network
`L`, `L.trueGroundings` counts satisfying assignments, `L.worldWeight` gives the unnormalized
weight of a world, `L.partitionFunction` sums those weights and `L.probability` normalizes them.

The construction uses the relational vocabulary (`relationalLanguage`), ground atoms (`Atom`),
the world and named structures (`worldStructure`, `namedStructure`), term evaluation
(`termValue`), syntactic atom supports (`atomSupport`), truth indicators (`indicator`) and the
co-occurrence graph (`groundGraph`). The theorem `gibbsFactorization_probability` proves that
the distribution is strictly positive and normalized, that `L.graph` records exactly syntactic
co-occurrence, and that the grounding potentials give a Gibbs factorization.

## References

* Richardson and Domingos, *Markov Logic Networks*, Machine Learning 62 (2006),
  Definition 4.1; Kuželka, *Weighted First-Order Model Counting in the Two-Variable Fragment
  With Counting Quantifiers*, JAIR 70 (2021), §2.4.1, Eq. (1), doi:10.1613/jair.1.12320;
  Van den Broeck et al., *Lifted probabilistic inference by first-order knowledge compilation*,
  IJCAI 2011, §3.1, doi:10.5591/978-1-57735-516-8/IJCAI11-363.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

namespace MarkovLogicNetwork

/-- A relational vocabulary with one symbol for each predicate and its specified arity. -/
abbrev relationalLanguage {R : Type*} (arity : R → ℕ) : FirstOrder.Language :=
  FirstOrder.Language.ofArity arity

/-- Ground predicate atoms over the named domain. -/
abbrev Atom (C R : Type*) (arity : R → ℕ) := Σ r : R, Fin (arity r) → C

/-- The relational structure determined by a Boolean world. -/
@[instance_reducible]
def worldStructure {C R : Type*} (arity : R → ℕ) (x : Atom C R arity → Bool) :
    (relationalLanguage arity).Structure C where
  funMap := fun f => Empty.elim f
  RelMap := fun r cs => x ⟨r.1, fun j => cs (Fin.cast r.2 j)⟩ = true

/-- Add one constant name for every domain element, interpreted as that element. -/
@[instance_reducible]
def namedStructure {C R : Type*} (arity : R → ℕ) (x : Atom C R arity → Bool) :
    ((relationalLanguage arity).withConstants C).Structure C :=
  letI := worldStructure arity x
  inferInstance

/-- Evaluate a term using the fixed interpretation of the named constants. -/
def termValue {C R α : Type*} (arity : R → ℕ) (v : α → C)
    (t : ((relationalLanguage arity).withConstants C).Term α) : C :=
  letI := namedStructure (C := C) arity (fun _ => false)
  t.realize v

/-- Syntactically occurring atoms; a quantifier includes every domain instantiation. -/
def atomSupport {C R α : Type*} [Fintype C] [DecidableEq C] [DecidableEq R]
    (arity : R → ℕ) :
    ∀ {n : ℕ}, ((relationalLanguage arity).withConstants C).BoundedFormula α n →
      (α → C) → (Fin n → C) → Finset (Atom C R arity)
  | _, .falsum, _, _ => ∅
  | _, .equal _ _, _, _ => ∅
  | _, .rel r ts, v, xs =>
    r.elim (fun r => {⟨r.1, fun j =>
      termValue arity (Sum.elim v xs) (ts (Fin.cast r.2 j))⟩}) Empty.elim
  | _, .imp φ ψ, v, xs => atomSupport arity φ v xs ∪ atomSupport arity ψ v xs
  | _, .all φ, v, xs => Finset.univ.biUnion fun c => atomSupport arity φ v (Fin.snoc xs c)

/-- The indicator of first-order truth, with all quantifiers ranging over the named domain. -/
noncomputable def indicator {C R α : Type*} (arity : R → ℕ)
    (φ : ((relationalLanguage arity).withConstants C).Formula α)
    (v : α → C) (x : Atom C R arity → Bool) : ℕ := by
  classical
  letI := namedStructure arity x
  exact if φ.Realize v then 1 else 0

/-- Distinct atoms are adjacent precisely when they share a grounding support. -/
def groundGraph {A J : Type*} (S : J → Finset A) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ∃ j, a ∈ S j ∧ b ∈ S j
  symm := ⟨by
    intro a b h
    obtain ⟨hne, j, ha, hb⟩ := h
    exact ⟨hne.symm, j, hb, ha⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

end MarkovLogicNetwork

/-- **Markov logic network.** Over a finite set of predicates with given arities and a finite
nonempty domain `C` of distinct named constants, a network assigns a real log-weight to each
formula in a finite family indexed by `I`. The language has no other function symbols.
The free variables of each formula are numbered consecutively, with no unused positions. -/
structure MarkovLogicNetwork (C I : Type*) {R : Type*} (arity : R → ℕ)
    [Finite C] [Nonempty C] [Finite R] [Finite I] where
  /-- Number of distinct free variables of each formula. -/
  numVars : I → ℕ
  /-- Formulas over the relational vocabulary with constants naming the domain. -/
  formula : (i : I) →
    ((MarkovLogicNetwork.relationalLanguage arity).withConstants C).Formula (Fin (numVars i))
  /-- Every position in the grounding tuple corresponds to an occurring free variable. -/
  freeVars : ∀ i, (formula i).freeVarFinset = Finset.univ
  /-- The real log-weight shared by all groundings of each formula. -/
  weight : I → ℝ

namespace MarkovLogicNetwork

section Grounding

variable {C I R : Type*} {arity : R → ℕ} [Fintype C] [Nonempty C]

/-- **True groundings of a Markov logic formula.** For formula `i` of a Markov logic network
and a Boolean world `x`, count the assignments of its free variables that make it true in `x`.
All tuples of constants count, including those with repeated values and the single empty tuple
for a closed formula. Quantifiers range over the same domain. -/
noncomputable def trueGroundings [Finite R] [Finite I] (L : MarkovLogicNetwork C I arity)
    (i : I) (x : Atom C R arity → Bool) : ℕ :=
  ∑ v : Fin (L.numVars i) → C, indicator arity (L.formula i) v x

/-- **Ground graph of a Markov logic network.** The vertices are ground atoms. Distinct atoms
are adjacent exactly when they occur together in a grounding of some formula, with bound
variables instantiated over the whole domain. -/
def graph [Finite R] [Finite I] [DecidableEq C] [DecidableEq R]
    (L : MarkovLogicNetwork C I arity) : SimpleGraph (Atom C R arity) :=
  groundGraph fun j : Σ i : I, Fin (L.numVars i) → C =>
    atomSupport arity (L.formula j.1) j.2 Fin.elim0

/-- **World weight of a Markov logic network.** A world `x` has unnormalized weight
$\exp(\sum_i w_i n_i(x))$, where $w_i$ is the log-weight of formula $i$ and $n_i(x)$ counts
its true groundings in `x`. -/
noncomputable def worldWeight [Finite R] [Fintype I] (L : MarkovLogicNetwork C I arity)
    (x : Atom C R arity → Bool) : ℝ :=
  Real.exp (∑ i, L.weight i * L.trueGroundings i x)

variable [Fintype R] [Fintype I] [DecidableEq C] [DecidableEq R]

/-- **Partition function of a Markov logic network.** Sum the unnormalized weights over all
Boolean assignments to the ground atoms. -/
noncomputable def partitionFunction (L : MarkovLogicNetwork C I arity) : ℝ :=
  ∑ x, L.worldWeight x

/-- **World probability in a Markov logic network.** Divide the world's exponential weight
by the sum of those weights over all worlds. -/
noncomputable def probability (L : MarkovLogicNetwork C I arity) (x : Atom C R arity → Bool) : ℝ :=
  L.worldWeight x / L.partitionFunction

end Grounding

open FirstOrder.Language in
/-- Terms evaluate identically in every world: variables use the assignment and function
symbols are either absent (the base vocabulary has none) or named constants. -/
private theorem term_realize_congr {C R α : Type*} (arity : R → ℕ)
    {x y : Atom C R arity → Bool}
    (t : ((relationalLanguage arity).withConstants C).Term α) (w : α → C) :
    @Term.realize ((relationalLanguage arity).withConstants C) C
        (namedStructure arity x) α w t =
      @Term.realize ((relationalLanguage arity).withConstants C) C
        (namedStructure arity y) α w t := by
  induction t with
  | var k => rfl
  | @func l f ts ih =>
    simp only [Term.realize_func]
    have hargs : (fun i => @Term.realize ((relationalLanguage arity).withConstants C) C
        (namedStructure arity x) α w (ts i)) =
        fun i => @Term.realize ((relationalLanguage arity).withConstants C) C
        (namedStructure arity y) α w (ts i) := funext fun i => ih i
    rw [hargs]
    cases f with
    | inl f' => exact Empty.elim f'
    | inr c =>
      cases l with
      | zero => rfl
      | succ n => exact PEmpty.elim c

open FirstOrder.Language in
/-- Term evaluation in any world agrees with `termValue`. -/
private theorem term_realize_eq_termValue {C R α : Type*} (arity : R → ℕ)
    (x : Atom C R arity → Bool)
    (t : ((relationalLanguage arity).withConstants C).Term α) (w : α → C) :
    @Term.realize ((relationalLanguage arity).withConstants C) C
        (namedStructure arity x) α w t = termValue arity w t :=
  term_realize_congr (x := x) (y := fun _ => false) (arity := arity) t w

open scoped Classical in
/-- The indicator unfolds to a classical `if` over truth in the named world. -/
private theorem indicator_eq_ite {C R α : Type*} (arity : R → ℕ)
    (φ : ((relationalLanguage arity).withConstants C).Formula α) (v : α → C)
    (x : Atom C R arity → Bool) :
    indicator arity φ v x =
      (if (letI := namedStructure arity x; φ.Realize v) then (1 : ℕ) else 0) := rfl

open FirstOrder.Language FirstOrder.Language.Structure in
/-- In the named structure of a world `x`, the atomic formula applying a predicate `r` to
terms `ts`, evaluated under the free-variable assignment `v` and bound-variable assignment
`xs`, holds exactly when `x` makes true the ground atom of `r` whose arguments are the
`termValue`s of `ts` under those assignments. -/
private theorem realize_rel_iff {C R α : Type*} (arity : R → ℕ) {n l : ℕ}
    (r : (relationalLanguage arity).Relations l)
    (ts : Fin l → ((relationalLanguage arity).withConstants C).Term (α ⊕ Fin n))
    (v : α → C) (xs : Fin n → C) (x : Atom C R arity → Bool) :
    (letI := namedStructure arity x; (BoundedFormula.rel (Sum.inl r) ts).Realize v xs) ↔
      x ⟨r.1, fun j => termValue arity (Sum.elim v xs) (ts (Fin.cast r.2 j))⟩ = true := by
  simp only [BoundedFormula.Realize, term_realize_eq_termValue]
  exact Iff.rfl

open FirstOrder.Language FirstOrder.Language.Structure in
/-- Truth of a bounded formula in two worlds agrees whenever the worlds agree on the
atoms of its syntactic support, by induction on the formula. -/
private theorem realize_congr_iff {C R α : Type*} [Fintype C] [DecidableEq C] [DecidableEq R]
    (arity : R → ℕ) {n : ℕ}
    (φ : ((relationalLanguage arity).withConstants C).BoundedFormula α n)
    (v : α → C) (xs : Fin n → C) {x y : Atom C R arity → Bool}
    (h : ∀ a ∈ (↑(atomSupport arity φ v xs) : Set (Atom C R arity)), x a = y a) :
    (letI := namedStructure arity x; φ.Realize v xs) ↔
      (letI := namedStructure arity y; φ.Realize v xs) := by
  revert h
  induction φ generalizing v with
  | falsum => intro _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro _
    have e1 := term_realize_congr (arity := arity) (x := x) (y := y) t₁ (Sum.elim v xs)
    have e2 := term_realize_congr (arity := arity) (x := x) (y := y) t₂ (Sum.elim v xs)
    simp only [BoundedFormula.Realize]
    exact ⟨fun hh => e1.symm.trans (hh.trans e2), fun hh => e1.trans (hh.trans e2.symm)⟩
  | rel R ts =>
    cases R with
    | inr e => exact Empty.elim e
    | inl r =>
      intro h
      have hmem : (⟨r.1, fun j => termValue arity (Sum.elim v xs)
          (ts (Fin.cast r.2 j))⟩ : Atom C R arity) ∈
          (↑(atomSupport arity (BoundedFormula.rel (Sum.inl r) ts) v xs) :
            Set (Atom C R arity)) := by
        dsimp only [atomSupport, Sum.elim]
        rw [Finset.coe_singleton, Set.mem_singleton_iff]
      have hxy := h _ hmem
      rw [realize_rel_iff, realize_rel_iff, hxy]
  | imp φ ψ ihφ ihψ =>
    intro h
    have hφ : ∀ a ∈ (↑(atomSupport arity φ v xs) : Set (Atom C R arity)), x a = y a := by
      intro a ha
      apply h a
      dsimp only [atomSupport]
      rw [Finset.coe_union, Set.mem_union]
      exact Or.inl ha
    have hψ : ∀ a ∈ (↑(atomSupport arity ψ v xs) : Set (Atom C R arity)), x a = y a := by
      intro a ha
      apply h a
      dsimp only [atomSupport]
      rw [Finset.coe_union, Set.mem_union]
      exact Or.inr ha
    have eφ := ihφ v xs hφ
    have eψ := ihψ v xs hψ
    simp only [BoundedFormula.realize_imp]
    exact imp_congr eφ eψ
  | all θ ih =>
    intro h
    simp only [BoundedFormula.realize_all]
    apply forall_congr'
    intro c
    have hc : ∀ a ∈ (↑(atomSupport arity θ v (Fin.snoc xs c)) : Set (Atom C R arity)),
        x a = y a := by
      intro a ha
      apply h a
      dsimp only [atomSupport]
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨c, Finset.mem_univ c, Finset.mem_coe.mp ha⟩
    exact ih v (Fin.snoc xs c) hc

/-- The truth indicator of a formula depends only on the atoms of its support. -/
private theorem dependsOn_indicator {C R α : Type*} [Fintype C] [DecidableEq C]
    [DecidableEq R] (arity : R → ℕ)
    (φ : ((relationalLanguage arity).withConstants C).Formula α) (v : α → C) :
    DependsOn (indicator arity φ v)
      ↑(atomSupport arity φ v (Fin.elim0 : Fin 0 → C)) := by
  intro x y h
  have hiff := realize_congr_iff arity φ v Fin.elim0 h
  simp only [indicator_eq_ite]
  classical
  exact if_congr hiff rfl rfl

/-- **Finite relational Markov logic networks.** A finite family of first-order formulas with
real log-weights defines a strictly positive normalized log-linear distribution. Its graph is
exactly syntactic co-occurrence, and its grounding potentials give a Gibbs factorization.

The predicate vocabulary is finite, constants name the entire nonempty domain distinctly,
and there are no positive-arity function symbols. `hfree` fixes an ordering of exactly the
free variables: groundings are all tuples, including repeated values and the unique empty
tuple for a closed formula. Quantifiers use the same domain. Grounding factors remain indexed
individually even when their supports coincide; normalization may use the empty clique.

Sources: Richardson and Domingos, *Markov Logic Networks*, Machine Learning 62 (2006),
Definition 4.1; Kuželka, *Weighted First-Order Model Counting in the Two-Variable Fragment
With Counting Quantifiers*, JAIR 70 (2021), §2.4.1, Eq. (1), doi:10.1613/jair.1.12320;
Van den Broeck et al., *Lifted probabilistic inference by first-order knowledge compilation*,
IJCAI 2011, §3.1, doi:10.5591/978-1-57735-516-8/IJCAI11-363. -/
public theorem gibbsFactorization_probability
    {C R I : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype R] [DecidableEq R] [Fintype I]
    (arity : R → ℕ) (k : I → ℕ)
    (F : (i : I) → ((relationalLanguage arity).withConstants C).Formula (Fin (k i)))
    (hfree : ∀ i, (F i).freeVarFinset = Finset.univ) (w : I → ℝ) :
    let L : MarkovLogicNetwork C I arity := ⟨k, F, hfree, w⟩
    let J := Σ i : I, Fin (k i) → C
    let S : J → Finset (Atom C R arity) := fun j =>
      atomSupport arity (F j.1) j.2 Fin.elim0
    let f : J → (Atom C R arity → Bool) → ℕ := fun j => indicator arity (F j.1) j.2
    let n := L.trueGroundings
    let ψ : J → (Atom C R arity → Bool) → ℝ := fun j x => Real.exp (w j.1 * f j x)
    let q := L.worldWeight
    let Z := L.partitionFunction
    let p := L.probability
    let G := L.graph
    (Fintype.card (Atom C R arity) = ∑ r, Fintype.card C ^ arity r) ∧
    (Fintype.card (Atom C R arity → Bool) = 2 ^ Fintype.card (Atom C R arity)) ∧
    (∀ i, Fintype.card (Fin (k i) → C) = Fintype.card C ^ k i) ∧
    (∀ j x, f j x = 0 ∨ f j x = 1) ∧
    (∀ i x, n i x = (Finset.univ.filter fun v => indicator arity (F i) v x = 1).card) ∧
    (∀ j x, ψ j x = if f j x = 1 then Real.exp (w j.1) else 1) ∧
    (∀ i, (0 < w i → 1 < Real.exp (w i)) ∧ (w i < 0 → Real.exp (w i) < 1)) ∧
    (∀ x, q x = ∏ j : J, ψ j x) ∧
    0 < Z ∧ (∀ x, 0 < p x) ∧ (∑ x, p x = 1) ∧
    (∀ a b, G.Adj a b ↔ a ≠ b ∧ ∃ j : J, a ∈ S j ∧ b ∈ S j) ∧
    (∀ j, G.IsClique (S j : Set (Atom C R arity))) ∧
    (∀ j, DependsOn (f j) (S j : Set (Atom C R arity))) ∧
    (∀ j, DependsOn (ψ j) (S j : Set (Atom C R arity))) ∧
    (∀ x, p x = (1 / Z) * ∏ j : J, ψ j x) ∧
    GibbsFactorization G p
    := by
    have h1 : Fintype.card (Atom C R arity) = ∑ r, Fintype.card C ^ arity r := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro r _
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : Fintype.card (Atom C R arity → Bool)
        = 2 ^ Fintype.card (Atom C R arity) := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool]
    have h3 : ∀ i : I, Fintype.card (Fin (k i) → C) = Fintype.card C ^ k i := by
      intro i
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h4 : ∀ (j : Σ i : I, Fin (k i) → C) (x : Atom C R arity → Bool),
        indicator arity (F j.1) j.2 x = 0 ∨ indicator arity (F j.1) j.2 x = 1 := by
      intro j x
      rw [indicator_eq_ite]
      by_cases hx : (letI := namedStructure arity x; (F j.1).Realize j.2)
      · rw [ite_eq_left hx]
        exact Or.inr rfl
      · rw [ite_eq_right hx]
        exact Or.inl rfl
    have h5 : ∀ (i : I) (x : Atom C R arity → Bool),
        (∑ v : Fin (k i) → C, indicator arity (F i) v x)
          = (Finset.univ.filter fun v => indicator arity (F i) v x = 1).card := by
      intro i x
      have e : ∀ v : Fin (k i) → C, indicator arity (F i) v x =
          (if indicator arity (F i) v x = 1 then (1 : ℕ) else 0) := by
        intro v
        obtain h0 | h1 := h4 ⟨i, v⟩ x
        · simp [h0]
        · simp [h1]
      have esum : (∑ v : Fin (k i) → C, indicator arity (F i) v x)
          = ∑ v : Fin (k i) → C,
            (if indicator arity (F i) v x = 1 then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun v _ => e v)
      rw [esum]
      exact Finset.sum_boole _ _
    have h6 : ∀ (j : Σ i : I, Fin (k i) → C) (x : Atom C R arity → Bool),
        Real.exp (w j.1 * indicator arity (F j.1) j.2 x)
          = (if indicator arity (F j.1) j.2 x = 1 then Real.exp (w j.1) else 1) := by
      intro j x
      obtain h0 | h1 := h4 j x
      · rw [h0]
        simp
      · rw [h1]
        simp
    have h7 : ∀ i : I,
        (0 < w i → 1 < Real.exp (w i)) ∧ (w i < 0 → Real.exp (w i) < 1) :=
      fun i => ⟨fun hh => Real.one_lt_exp_iff.mpr hh, fun hh => Real.exp_lt_one_iff.mpr hh⟩
    have h8 : ∀ x : Atom C R arity → Bool,
        Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v x)
          = ∏ j : Σ i : I, Fin (k i) → C,
            Real.exp (w j.1 * indicator arity (F j.1) j.2 x) := by
      intro x
      rw [Real.exp_sum, Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Real.exp_sum _ _
    have hZ : 0 < ∑ x : Atom C R arity → Bool,
        Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v x) :=
      Finset.sum_pos (fun x _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
    have hppos : ∀ x : Atom C R arity → Bool, 0 <
        (Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v x)
          / ∑ y : Atom C R arity → Bool,
            Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v y)) :=
      fun x => div_pos (Real.exp_pos _) hZ
    have hsum : (∑ x : Atom C R arity → Bool,
        (Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v x)
          / ∑ y : Atom C R arity → Bool,
            Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v y))) = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hZ.ne'
    have h10 : ∀ a b : Atom C R arity,
        (groundGraph fun j : Σ i : I, Fin (k i) → C =>
            atomSupport arity (F j.1) j.2 Fin.elim0).Adj a b ↔
          a ≠ b ∧ ∃ j : Σ i : I, Fin (k i) → C,
            a ∈ atomSupport arity (F j.1) j.2 Fin.elim0 ∧
              b ∈ atomSupport arity (F j.1) j.2 Fin.elim0 :=
      fun a b => Iff.rfl
    have h11 : ∀ j : Σ i : I, Fin (k i) → C,
        (groundGraph fun j : Σ i : I, Fin (k i) → C =>
            atomSupport arity (F j.1) j.2 Fin.elim0).IsClique
          ↑(atomSupport arity (F j.1) j.2 Fin.elim0) := by
      intro j a ha b hb hne
      exact ⟨hne, j, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb⟩
    have h12 : ∀ j : Σ i : I, Fin (k i) → C,
        DependsOn (indicator arity (F j.1) j.2)
          ↑(atomSupport arity (F j.1) j.2 Fin.elim0) :=
      fun j => dependsOn_indicator arity (F j.1) j.2
    have h13 : ∀ j : Σ i : I, Fin (k i) → C,
        DependsOn
          (fun x : Atom C R arity → Bool =>
            Real.exp (w j.1 * indicator arity (F j.1) j.2 x))
          ↑(atomSupport arity (F j.1) j.2 Fin.elim0) := by
      intro j x y hh
      dsimp only
      rw [h12 j hh]
    have h14 : ∀ x : Atom C R arity → Bool,
        (Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v x)
          / ∑ y : Atom C R arity → Bool,
            Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v y))
        = ((1 / ∑ y : Atom C R arity → Bool,
              Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v y))
            * ∏ j : Σ i : I, Fin (k i) → C,
              Real.exp (w j.1 * indicator arity (F j.1) j.2 x)) := by
      intro x
      rw [h8 x, div_eq_mul_inv, one_div]
      exact mul_comm _ _
    have h15 : GibbsFactorization
        (groundGraph fun j : Σ i : I, Fin (k i) → C =>
          atomSupport arity (F j.1) j.2 Fin.elim0)
        (fun x : Atom C R arity → Bool =>
          Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v x)
            / ∑ y : Atom C R arity → Bool,
              Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v y)) := by
      classical
      have hprod : GibbsFactorization
          (groundGraph fun j : Σ i : I, Fin (k i) → C =>
            atomSupport arity (F j.1) j.2 Fin.elim0)
          (fun x => ∏ j : Σ i : I, Fin (k i) → C,
            Real.exp (w j.1 * indicator arity (F j.1) j.2 x)) := by
        refine ⟨Finset.univ.image
            (fun j : Σ i : I, Fin (k i) → C =>
              (↑(atomSupport arity (F j.1) j.2 Fin.elim0) : Set (Atom C R arity))),
          fun D x => ∏ j ∈ Finset.univ.filter
            (fun j : Σ i : I, Fin (k i) → C =>
              (↑(atomSupport arity (F j.1) j.2 Fin.elim0) : Set (Atom C R arity)) = D),
            Real.exp (w j.1 * indicator arity (F j.1) j.2 x), ?_, ?_, ?_, ?_⟩
        · intro D hD
          rw [Finset.mem_image] at hD
          obtain ⟨j, -, rfl⟩ := hD
          exact h11 j
        · intro D _ x
          dsimp only
          apply Finset.prod_nonneg
          intro j _
          exact Real.exp_nonneg _
        · intro D _ x y hxy
          dsimp only
          apply Finset.prod_congr rfl
          intro j hj
          rw [Finset.mem_filter] at hj
          have hdep := h13 j
          rw [hj.2] at hdep
          exact hdep hxy
        · funext x
          exact (Finset.prod_fiberwise_of_maps_to
            (fun j _ => Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) _).symm
      have hp_eq : (fun x : Atom C R arity → Bool =>
            Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v x)
              / ∑ y : Atom C R arity → Bool,
                Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v y))
          = fun x => ((1 / ∑ y : Atom C R arity → Bool,
              Real.exp (∑ i, w i * ∑ v : Fin (k i) → C, indicator arity (F i) v y))
            * ∏ j : Σ i : I, Fin (k i) → C,
              Real.exp (w j.1 * indicator arity (F j.1) j.2 x)) :=
        funext fun x => h14 x
      rw [hp_eq]
      exact GibbsFactorization.const_mul (div_nonneg zero_le_one hZ.le) hprod
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hZ, hppos, hsum, h10, h11, h12, h13, h14,
      h15⟩

end MarkovLogicNetwork

end Cslib.MachineLearning.GraphicalModels
