/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencyChaseUniversality
public import Mathlib.Data.Set.Countable

/-!
# Unrestricted implication of inclusion dependencies via the chase

For an inclusion dependency `σ = R[i₁, …, iₖ] ⊆ P[j₁, …, jₖ]` let `S_σ` be the set with the single
atom `R(x₁, …, x_ar(R))` of distinct variables. A set `Σ` of inclusion dependencies implies `σ`
without restriction over a countably infinite value domain exactly when the result of a chase
sequence of `S_σ` under `Σ` satisfies `σ`.

If the result satisfies `σ`, an instance satisfying `Σ` with a row on `R` receives a map of the
seed atom, which extends to the whole chase result (`exists_map_chase_result`), and the atom that
witnesses `σ` for the seed atom maps to a row witnessing `σ` for the given row. Conversely, the
result is countable and satisfies `Σ`; mapping its terms injectively into the domain gives an
instance satisfying `Σ`, hence `σ`, and injectivity carries `σ` back to the result.

Source: [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data* (preliminary version of 19 August 2022, definition of
the seed and Lemma 11.10, p. 82)][arenas2022pdm], where the seed is written $S_\sigma$.
-/

@[expose] public section

namespace Cslib.Databases.INDChase

variable {S : RelationalSchema}

open Classical in
/-- **The seed of an inclusion dependency.** For an inclusion dependency $\sigma$ whose left-hand
relation is $R$, of arity $n$, the seed $S_\sigma$ is the set with the single atom
$R(x_1, \dots, x_n)$, where $x_1, \dots, x_n$ are distinct variables, one for each position of $R$.

Source: [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data* (preliminary version of 19 August 2022, definition of
the seed, p. 82)][arenas2022pdm], where the seed is written $S_\sigma$. -/
noncomputable def seed (σ : IND S) : FDChase.AtomSet S Empty (S.Attr σ.source) :=
  ⟨Function.update (fun _ => ∅) σ.source {fun a => Sum.inr a}, fun R => by
    by_cases h : R = σ.source
    · subst h
      rw [Function.update_self]
      exact Set.finite_singleton _
    · rw [Function.update_of_ne h]
      exact Set.finite_empty⟩

theorem seed_val_source (σ : IND S) :
    (seed σ).val σ.source = {fun a => Sum.inr a} := by
  classical
  simp [seed]

/-- **Rows of the seed.** Let $\sigma$ be an inclusion dependency whose left-hand relation is $R$,
of arity $n$. If a tuple is in the seed $S_\sigma$ of $\sigma$, it belongs to the left-hand
relation $R$ and is its tuple $(x_1, \dots, x_n)$ of distinct position variables.

Source: derived here. -/
theorem mem_seed_val {σ : IND S} {R : S.Name} {t : S.Attr R → Empty ⊕ S.Attr σ.source}
    (ht : t ∈ (seed σ).val R) : ∃ h : R = σ.source, h ▸ t = fun a => Sum.inr a := by
  classical
  by_cases h : R = σ.source
  · subst h
    rw [seed_val_source] at ht
    exact ⟨rfl, ht⟩
  · simp [seed, Function.update_of_ne h] at ht

/-- The atoms of a finite atom set form a finite set. -/
private theorem atomsOf_finite {C V : Type*} (I : FDChase.AtomSet S C V) :
    (atomsOf I).Finite := by
  refine (Set.finite_iUnion fun R => (I.property R).image
    (fun t => (⟨R, Term.input ∘ t⟩ : Atom S (Term S C V)))).subset ?_
  rintro ⟨R, u⟩ ⟨t, ht, he⟩
  exact Set.mem_iUnion.mpr ⟨R, t, ht, by simp only at he; rw [he]⟩

/-- Every set of a chase sequence, up to its length, is finite. -/
private theorem sets_finite {C V : Type*} {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {sets : ℕ → Set (Atom S (Term S C V))} (h0 : sets 0 = atomsOf I) {n : ℕ}
    (hstep : ∀ i < n, Step deps (sets i) (sets (i + 1))) : ∀ i ≤ n, (sets i).Finite := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact atomsOf_finite I
  | succ i ih =>
    intro hi
    obtain ⟨σ, -, ū, -, he⟩ := hstep i hi
    rw [he]
    exact (ih (Nat.le_of_succ_le hi)).insert _

/-- The first set of a chase sequence is contained in every later set, up to its length. -/
private theorem sets_zero_subset {C V : Type*} {deps : Set (IND S)}
    {sets : ℕ → Set (Atom S (Term S C V))} {n : ℕ}
    (hstep : ∀ i < n, Step deps (sets i) (sets (i + 1))) : ∀ i ≤ n, sets 0 ⊆ sets i := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hi
    exact (ih (Nat.le_of_succ_le hi)).trans (hstep i hi).subset

/-- The core of the criterion, for a countable set of atoms that contains the seed atom,
satisfies the dependencies and maps into every instance satisfying them that receives the seed. -/
private theorem implies_iff_of_universal {W : Type*} (hW : Nonempty (ℕ ≃ W)) {deps : Set (IND S)}
    {σ : IND S} {X : Set (Atom S (Term S Empty (S.Attr σ.source)))} (hX : X.Countable)
    (hseed : ⟨σ.source, Term.input ∘ fun a => Sum.inr a⟩ ∈ X)
    (hsat : ∀ σ' ∈ deps, HoldsIn σ' X)
    (huniv : ∀ T : S.Instance W, (∀ σ' ∈ deps, σ'.HoldsIn T) →
      ∀ g : Empty ⊕ S.Attr σ.source → W, (∀ R, ∀ t ∈ (seed σ).val R, g ∘ t ∈ T R) →
        ∃ G : Term S Empty (S.Attr σ.source) → W, (∀ t, G (.input t) = g t) ∧
          ∀ A ∈ X, G ∘ A.2 ∈ T A.1) :
    Dependency.Implies W (Dependency.inclusion '' deps) (.inclusion σ) ↔ HoldsIn σ X := by
  obtain ⟨e₀⟩ := hW
  constructor
  · intro himp
    -- An injective map of the terms occurring in `X` into `W`.
    set occ : Set (Term S Empty (S.Attr σ.source)) := ⋃ A ∈ X, Set.range A.2 with hocc
    have hoccc : occ.Countable := hX.biUnion fun A _ => (Set.finite_range _).countable
    have : Countable occ := hoccc.to_subtype
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat occ
    classical
    let e : Term S Empty (S.Attr σ.source) → W := fun t =>
      if h : t ∈ occ then e₀ (f ⟨t, h⟩) else e₀ 0
    have he : ∀ t ∈ occ, ∀ t' ∈ occ, e t = e t' → t = t' := by
      intro t ht t' ht' htt
      simp only [e, ht, ht', ↓reduceDIte] at htt
      exact congrArg Subtype.val (hf (e₀.injective htt))
    have hmem : ∀ A ∈ X, ∀ a, A.2 a ∈ occ := fun A hA a =>
      Set.mem_biUnion hA (Set.mem_range_self a)
    let J : S.Instance W := fun R => {u | ∃ t, ⟨R, t⟩ ∈ X ∧ u = e ∘ t}
    have hJ : ∀ σ' ∈ deps, σ'.HoldsIn J := by
      intro σ' hσ'
      refine (σ'.holdsIn_iff_exists_row J).2 fun u ⟨t, ht, hu⟩ => ?_
      obtain ⟨r, hr, hrt⟩ := (σ'.holdsIn_iff_exists_row _).1 (hsat σ' hσ') t ht
      exact ⟨e ∘ r, ⟨r, hr, rfl⟩, fun i => by rw [hu]; exact congrArg e (hrt i)⟩
    have hJσ : σ.HoldsIn J := himp J (by rintro _ ⟨σ', hσ', rfl⟩; exact hJ σ' hσ')
    refine (σ.holdsIn_iff_exists_row _).2 fun t ht => ?_
    obtain ⟨u, ⟨r, hr, rfl⟩, hur⟩ := (σ.holdsIn_iff_exists_row J).1 hJσ (e ∘ t) ⟨t, ht, rfl⟩
    exact ⟨r, hr, fun i => he _ (hmem _ ht _) _ (hmem _ hr _) (hur i)⟩
  · intro hσX T hT
    have hT' : ∀ σ' ∈ deps, σ'.HoldsIn T := fun σ' hσ' => hT _ ⟨σ', hσ', rfl⟩
    change σ.HoldsIn T
    refine (σ.holdsIn_iff_exists_row T).2 fun u hu => ?_
    obtain ⟨G, hG, hGX⟩ := huniv T hT' (Sum.elim Empty.elim u) (by
      intro R t ht
      obtain ⟨rfl, rfl⟩ := mem_seed_val ht
      exact hu)
    obtain ⟨r, hr, hrt⟩ := (σ.holdsIn_iff_exists_row _).1 hσX _ hseed
    refine ⟨G ∘ r, hGX _ hr, fun i => ?_⟩
    have := congrArg G (hrt i)
    simp only [Function.comp_apply, hG, Sum.elim_inr] at this
    exact this

/-- **Unrestricted implication of inclusion dependencies via the chase.** Fix a countably
infinite value domain `W`, a set `deps` of inclusion dependencies and an inclusion dependency
`σ`, and let `seed σ` be the atom set `S_σ` with the single atom `R(x₁, …, x_ar(R))` of distinct
variables on the left-hand relation `R` of `σ`. Then `deps` implies `σ` without restriction over
`W`, that is, over all instances with values in `W`, whose relations may be infinite, if and
only if the result of a chase sequence of `S_σ` under `deps` satisfies `σ`; this holds for the
result of every finite and of every infinite chase sequence.

Source: [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data* (preliminary version of 19 August 2022, definition of
the seed and Lemma 11.10, p. 82)][arenas2022pdm], where the seed is written $S_\sigma$. -/
theorem implies_iff_holdsIn_chase_result {W : Type*} (hW : Nonempty (ℕ ≃ W))
    (deps : Set (IND S)) (σ : IND S) :
    (∀ s : FiniteChaseSequence deps (seed σ),
      Dependency.Implies W (Dependency.inclusion '' deps) (.inclusion σ) ↔
        HoldsIn σ s.result) ∧
    ∀ s : InfiniteChaseSequence deps (seed σ),
      Dependency.Implies W (Dependency.inclusion '' deps) (.inclusion σ) ↔
        HoldsIn σ s.result := by
  obtain ⟨e₀⟩ := hW
  have : Nonempty W := ⟨e₀ 0⟩
  have hseed0 : (⟨σ.source, Term.input ∘ fun a => Sum.inr a⟩ :
      Atom S (Term S Empty (S.Attr σ.source))) ∈ atomsOf (seed σ) :=
    ⟨fun a => Sum.inr a, by rw [seed_val_source]; rfl, rfl⟩
  refine ⟨fun s => implies_iff_of_universal ⟨e₀⟩ ?_ ?_ ?_ ?_,
    fun s => implies_iff_of_universal ⟨e₀⟩ ?_ ?_ ?_ ?_⟩
  · exact Set.Finite.countable (sets_finite s.sets_zero s.step s.length le_rfl)
  · have h := sets_zero_subset s.step s.length le_rfl
    rw [s.sets_zero] at h
    exact h hseed0
  · exact fun σ' hσ' => s.holdsIn_result hσ'
  · intro T hT g hg
    obtain ⟨G, hG, hfin, -⟩ := exists_map_chase_result T hT g hg
    exact ⟨G, hG, hfin s⟩
  · exact Set.countable_iUnion fun i =>
      Set.Finite.countable (sets_finite s.sets_zero (n := i) (fun j _ => s.step j) i le_rfl)
  · exact Set.mem_iUnion.mpr ⟨0, by rw [s.sets_zero]; exact hseed0⟩
  · intro σ' hσ'
    refine holdsIn_of_forall_mem_newAtom fun ū hū => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hū
    obtain ⟨j, -, hj⟩ := s.fair i σ' hσ' ū hi
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  · intro T hT g hg
    obtain ⟨G, hG, -, hinf⟩ := exists_map_chase_result T hT g hg
    exact ⟨G, hG, hinf s⟩

end Cslib.Databases.INDChase
