/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencyImplication

/-!
# Implication of inclusion dependencies via compact witnesses

Collapse every fresh variable of the chase of `S_σ` to one placeholder `⋆`, keeping the variables
`x₁, …, x_ar(R)` of the seed. The collapse of `new(σ', ū)` is `new⋆(σ', ū')` for the collapse `ū'`
of `ū`, so the collapse of a chase atom is reached from the collapsed seed by `new⋆` steps, and a
sequence of `new⋆` steps from the collapsed seed lifts to chase atoms. A witness is such a
sequence that ends in an atom on the right-hand relation `P` of `σ` matching the seed; it exists
exactly when the seed atom has a match for `σ` in the chase result. Mapping the seed to any atom
`R(ū)` of the result and extending the map to the whole result (`exists_map_chase_result`) moves
that match to `R(ū)`, so the seed has a match exactly when the result satisfies `σ`.

Source: [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data* (preliminary version of 19 August 2022, definitions of
the placeholder atom and of witnesses, p. 83, and Lemma 11.13, p. 84)][arenas2022pdm], where the
placeholder atom is written $\mathrm{new}_\star$; the condition that consecutive atoms of a
witness differ is added here.
-/

@[expose] public section

namespace Cslib.Databases.INDChase

variable {S : RelationalSchema}

open Classical in
/-- **The atom $\mathrm{new}_\star(\sigma, \bar u)$.** Let
$\sigma = R[i_1, \dots, i_k] \subseteq P[j_1, \dots, j_k]$ be an inclusion dependency, let
$\bar u = (u_1, \dots, u_{\mathrm{ar}(R)})$ be a tuple of terms indexed by the positions of $R$,
and let $\star$ be a term used as a placeholder. Then
$\mathrm{new}_\star(\sigma, \bar u)$ is the atom $P(v_1, \dots, v_{\mathrm{ar}(P)})$ with
$v_{j_l} = u_{i_l}$ for $l = 1, \dots, k$ and $v_m = \star$ at every other position $m$ of $P$: the
atom $\mathrm{new}(\sigma, \bar u)$ of a chase step with every fresh variable introduced by that
step replaced by $\star$; copied terms are kept, even when they are themselves fresh terms.

Source: [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data* (preliminary version of 19 August 2022, definition of
the placeholder atom, p. 83)][arenas2022pdm], where it is written $\mathrm{new}_\star$. -/
noncomputable def newStar {T : Type*} (σ : IND S) (ū : S.Attr σ.source → T) (star : T) :
    Atom S T :=
  ⟨σ.target, fun ℓ => if h : ∃ k, σ.rhs k = ℓ then ū (σ.lhs h.choose) else star⟩

/-- **Collapse of chase terms.** Consider the terms of a chase whose input atoms have no constants
and whose input variables are the elements of a set $A$. The collapse sends each input variable
$a \in A$ to itself and every fresh variable introduced by a chase step to one placeholder
$\star \notin A$.

Source: derived here. -/
def collapse {A : Type*} : Term S Empty A → Option A
  | .input (.inl e) => e.elim
  | .input (.inr a) => some a
  | .fresh _ _ _ => none

private theorem collapse_eq_some {A : Type*} {t : Term S Empty A} {a : A} :
    collapse t = some a ↔ t = .input (.inr a) := by
  cases t with
  | input t =>
    cases t with
    | inl e => exact e.elim
    | inr b => simp [collapse]
  | fresh _ _ _ => simp [collapse]

private theorem collapse_newAtom {A : Type*} (σ : IND S) (ū : S.Attr σ.source → Term S Empty A) :
    (⟨(newAtom σ ū).1, collapse ∘ (newAtom σ ū).2⟩ : Atom S (Option A)) =
      newStar σ (collapse ∘ ū) none := by
  classical
  refine Sigma.ext rfl (heq_of_eq (funext fun ℓ => ?_))
  by_cases hℓ : ∃ k, σ.rhs k = ℓ
  · obtain ⟨k, rfl⟩ := hℓ
    change collapse ((newAtom σ ū).2 (σ.rhs k)) = _
    rw [newAtom_snd_rhs]
    simp only [newStar]
    have h : ∃ k', σ.rhs k' = σ.rhs k := ⟨k, rfl⟩
    simp only [h, ↓reduceDIte]
    rw [σ.rhs.injective h.choose_spec]
    rfl
  · push Not at hℓ
    change collapse ((newAtom σ ū).2 ℓ) = _
    rw [newAtom_snd_of_not_mem σ ū hℓ]
    simp only [newStar]
    have h : ¬ ∃ k, σ.rhs k = ℓ := fun ⟨k, hk⟩ => hℓ k hk
    simp only [h, ↓reduceDIte]
    rfl

/-- **Step of a witness.** Let $\Sigma$ be a set of inclusion dependencies and let $X$ and $Y$ be
atoms whose terms are variables or a placeholder $\star$. Then $Y$ is a step from $X$ if there
are an inclusion dependency $\sigma' \in \Sigma$, whose left-hand relation we call $R'$, and a
tuple $\bar u$ of terms with $X = R'(\bar u)$ and $Y = \mathrm{new}_\star(\sigma', \bar u)$, and
moreover $Y \ne X$.

Source: derived here, after the witnesses of [M. Arenas, P. Barceló, L. Libkin, W. Martens and
A. Pieris, *Database Theory: Querying Data* (preliminary version of 19 August 2022,
p. 83)][arenas2022pdm], whose steps need not change the atom. -/
def WitnessStep {A : Type*} (deps : Set (IND S)) (X Y : Atom S (Option A)) : Prop :=
  ∃ σ' ∈ deps, ∃ ū, X = ⟨σ'.source, ū⟩ ∧ Y = newStar σ' ū none ∧ Y ≠ X

/-- **Witness of an inclusion dependency.** Let $\Sigma$ be a set of inclusion dependencies and
$\sigma = R[i_1, \dots, i_k] \subseteq P[j_1, \dots, j_k]$ an inclusion dependency, let
$x_1, \dots, x_{\mathrm{ar}(R)}$ be distinct variables, one for each position of $R$, and let
$\star$ be a further placeholder. A witness of $\sigma$ relative to $\Sigma$ is a finite sequence
$A_1, \dots, A_n$ of atoms, $n \ge 1$, whose terms are among $x_1, \dots, x_{\mathrm{ar}(R)}$ and
$\star$, such that:
- $A_1 = R(x_1, \dots, x_{\mathrm{ar}(R)})$;
- for each $m = 2, \dots, n$ there are $\sigma' \in \Sigma$, whose left-hand relation we call
  $R'$, and a tuple $\bar u$ with $A_{m-1} = R'(\bar u)$,
  $A_m = \mathrm{new}_\star(\sigma', \bar u)$ and $A_m \ne A_{m-1}$;
- $A_n = P(v_1, \dots, v_{\mathrm{ar}(P)})$ with $v_{j_l} = x_{i_l}$ for $l = 1, \dots, k$.

Source: [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data* (preliminary version of 19 August 2022, definition of
witnesses, p. 83)][arenas2022pdm]; the condition $A_m \ne A_{m-1}$ is added here. -/
def IsWitness (deps : Set (IND S)) (σ : IND S) (l : List (Atom S (Option (S.Attr σ.source)))) :
    Prop :=
  l.head? = some ⟨σ.source, fun a => some a⟩ ∧ l.IsChain (WitnessStep deps) ∧
    ∃ v, l.getLast? = some ⟨σ.target, v⟩ ∧ ∀ k, v (σ.rhs k) = some (σ.lhs k)

/-- Every atom of a chase sequence of the seed has its collapse reached from the collapsed seed by
witness steps. -/
private theorem exists_path {deps : Set (IND S)} {σ : IND S}
    {sets : ℕ → Set (Atom S (Term S Empty (S.Attr σ.source)))} (h0 : sets 0 = atomsOf (seed σ))
    {n : ℕ} (hstep : ∀ i < n, Step deps (sets i) (sets (i + 1))) :
    ∀ i ≤ n, ∀ B ∈ sets i, ∃ l : List (Atom S (Option (S.Attr σ.source))),
      l.head? = some ⟨σ.source, fun a => some a⟩ ∧ l.IsChain (WitnessStep deps) ∧
        l.getLast? = some ⟨B.1, collapse ∘ B.2⟩ := by
  intro i
  induction i with
  | zero =>
    intro _ B hB
    rw [h0] at hB
    obtain ⟨t, ht, he⟩ := hB
    obtain ⟨hR, ht'⟩ := mem_seed_val ht
    obtain ⟨R, u⟩ := B
    simp only at hR he ht ht'
    subst hR
    subst ht'
    refine ⟨[⟨σ.source, fun a => some a⟩], rfl, List.isChain_singleton _, ?_⟩
    simp only [List.getLast?_singleton, Option.some.injEq]
    rw [he]
    rfl
  | succ i ih =>
    intro hi B hB
    obtain ⟨σ', hσ', ū, ⟨hmem, -⟩, he⟩ := hstep i hi
    rw [he] at hB
    rcases hB with rfl | hB
    · obtain ⟨l, hhead, hchain, hlast⟩ := ih (Nat.le_of_succ_le hi) _ hmem
      by_cases heq : newStar σ' (collapse ∘ ū) none = ⟨σ'.source, collapse ∘ ū⟩
      · refine ⟨l, hhead, hchain, ?_⟩
        rw [hlast, collapse_newAtom, heq]
      · refine ⟨l ++ [newStar σ' (collapse ∘ ū) none], ?_, ?_, ?_⟩
        · cases l with
          | nil => simp at hhead
          | cons x l => simpa using hhead
        · refine List.isChain_append.mpr ⟨hchain, List.isChain_singleton _, ?_⟩
          intro x hx y hy
          rw [hlast] at hx
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
          subst hx
          subst hy
          exact ⟨σ', hσ', _, rfl, rfl, heq⟩
        · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            collapse_newAtom]
    · exact ih (Nat.le_of_succ_le hi) B hB

/-- The core criterion for a set of atoms containing the seed atom, closed under the dependencies,
whose atoms are reached by witness paths and which maps into every image of itself. -/
private theorem holdsIn_iff_exists_witness_of {deps : Set (IND S)} {σ : IND S}
    {X : Set (Atom S (Term S Empty (S.Attr σ.source)))}
    (hseed : ⟨σ.source, Term.input ∘ fun a => Sum.inr a⟩ ∈ X)
    (hclosed : ∀ σ' ∈ deps, ∀ ū, ⟨σ'.source, ū⟩ ∈ X → newAtom σ' ū ∈ X)
    (hpath : ∀ B ∈ X, ∃ l : List (Atom S (Option (S.Attr σ.source))),
      l.head? = some ⟨σ.source, fun a => some a⟩ ∧ l.IsChain (WitnessStep deps) ∧
        l.getLast? = some ⟨B.1, collapse ∘ B.2⟩)
    (huniv : ∀ T : S.Instance (Option (Term S Empty (S.Attr σ.source))),
      (∀ σ' ∈ deps, σ'.HoldsIn T) →
      ∀ g : Empty ⊕ S.Attr σ.source → Option (Term S Empty (S.Attr σ.source)),
        (∀ R, ∀ t ∈ (seed σ).val R, g ∘ t ∈ T R) →
        ∃ G : Term S Empty (S.Attr σ.source) → Option (Term S Empty (S.Attr σ.source)),
          (∀ t, G (.input t) = g t) ∧ ∀ A ∈ X, G ∘ A.2 ∈ T A.1) :
    HoldsIn σ X ↔ ∃ l, IsWitness deps σ l := by
  -- The seed atom has a match exactly when every atom on `R` has one.
  have hseedMatch : (∃ r, ⟨σ.target, r⟩ ∈ X ∧ ∀ k, r (σ.rhs k) = .input (.inr (σ.lhs k))) →
      HoldsIn σ X := by
    rintro ⟨r, hr, hrk⟩
    refine (σ.holdsIn_iff_exists_row _).2 fun ū hū => ?_
    let T : S.Instance (Option (Term S Empty (S.Attr σ.source))) :=
      fun R => {u | ∃ t, ⟨R, t⟩ ∈ X ∧ u = some ∘ t}
    have hT : ∀ σ' ∈ deps, σ'.HoldsIn T := by
      intro σ' hσ'
      refine (σ'.holdsIn_iff_exists_row T).2 fun u ⟨t, ht, hu⟩ => ?_
      refine ⟨some ∘ (newAtom σ' t).2, ⟨_, hclosed σ' hσ' t ht, rfl⟩, fun i => ?_⟩
      rw [hu]
      change some (t (σ'.lhs i)) = some ((newAtom σ' t).2 (σ'.rhs i))
      rw [newAtom_snd_rhs]
    obtain ⟨G, hG, hGX⟩ := huniv T hT (Sum.elim Empty.elim (some ∘ ū)) (by
      intro R t ht
      obtain ⟨rfl, rfl⟩ := mem_seed_val ht
      exact ⟨ū, hū, rfl⟩)
    obtain ⟨r', hr', he⟩ := hGX _ hr
    refine ⟨r', hr', fun i => ?_⟩
    have h1 := congrFun he (σ.rhs i)
    simp only [Function.comp_apply, hrk, hG, Sum.elim_inr] at h1
    exact Option.some.inj h1
  constructor
  · intro hσX
    obtain ⟨r, hr, hrk⟩ := (σ.holdsIn_iff_exists_row _).1 hσX _ hseed
    obtain ⟨l, hhead, hchain, hlast⟩ := hpath _ hr
    refine ⟨l, hhead, hchain, collapse ∘ r, hlast, fun k => ?_⟩
    change collapse (r (σ.rhs k)) = _
    rw [← hrk k]
    rfl
  · rintro ⟨l, hhead, hchain, v, hlast, hv⟩
    apply hseedMatch
    -- Lift the witness to chase atoms, atom by atom.
    let P : Atom S (Option (S.Attr σ.source)) → Prop := fun Y =>
      ∃ ū', ⟨Y.1, ū'⟩ ∈ X ∧ collapse ∘ ū' = Y.2
    have hstep : ∀ Y Z, P Y → WitnessStep deps Y Z → P Z := by
      rintro Y Z ⟨ū', hY, hc⟩ ⟨σ', hσ', ū, rfl, rfl, -⟩
      refine ⟨(newAtom σ' ū').2, hclosed σ' hσ' ū' hY, ?_⟩
      have := collapse_newAtom σ' ū'
      simp only at hc
      rw [hc] at this
      exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
    have hall : ∀ (l : List (Atom S (Option (S.Attr σ.source)))) (Y : Atom S _), P Y →
        (Y :: l).IsChain (WitnessStep deps) → ∀ Z ∈ Y :: l, P Z := by
      intro l
      induction l with
      | nil => intro Y hY _ Z hZ; rw [List.mem_singleton.mp hZ]; exact hY
      | cons W l ih =>
        intro Y hY hch Z hZ
        obtain ⟨hYW, hch'⟩ := List.isChain_cons_cons.mp hch
        rcases List.mem_cons.mp hZ with rfl | hZ
        · exact hY
        · exact ih W (hstep Y W hY hYW) hch' Z hZ
    cases l with
    | nil => simp at hhead
    | cons Y l =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hP0 : P ⟨σ.source, fun a => some a⟩ := ⟨Term.input ∘ fun a => Sum.inr a, hseed, rfl⟩
      obtain ⟨r, hr, hcr⟩ := hall l _ hP0 hchain _ (List.mem_of_getLast? hlast)
      refine ⟨r, hr, fun k => collapse_eq_some.mp ?_⟩
      have := congrFun hcr (σ.rhs k)
      simp only [Function.comp_apply] at this
      rw [this, hv k]

/-- **Implication of inclusion dependencies via compact witnesses.** Let `deps` be a set of
inclusion dependencies, `σ = R[i₁, …, iₖ] ⊆ P[j₁, …, jₖ]` an inclusion dependency and `S_σ`
(`seed σ`) the atom set with the single atom `R(x₁, …, x_ar(R))` of distinct variables. For the
result of every finite and of every infinite chase sequence of `S_σ` under `deps`,
`Chase(S_σ, deps) ⊨ σ` if and only if there is a witness of `σ` relative to `deps`.

Source: [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data* (preliminary version of 19 August 2022, definitions of
the placeholder atom and of witnesses, p. 83, and Lemma 11.13, p. 84)][arenas2022pdm], whose
witnesses do not ask consecutive atoms to differ; the proof is derived here. -/
theorem holdsIn_iff_exists_witness (deps : Set (IND S)) (σ : IND S) :
    (∀ s : FiniteChaseSequence deps (seed σ),
      HoldsIn σ s.result ↔ ∃ l, IsWitness deps σ l) ∧
    ∀ s : InfiniteChaseSequence deps (seed σ),
      HoldsIn σ s.result ↔ ∃ l, IsWitness deps σ l := by
  have hseed0 : (⟨σ.source, Term.input ∘ fun a => Sum.inr a⟩ :
      Atom S (Term S Empty (S.Attr σ.source))) ∈ atomsOf (seed σ) :=
    ⟨fun a => Sum.inr a, by rw [seed_val_source]; rfl, rfl⟩
  refine ⟨fun s => holdsIn_iff_exists_witness_of ?_ ?_ ?_ ?_,
    fun s => holdsIn_iff_exists_witness_of ?_ ?_ ?_ ?_⟩
  · have : ∀ i ≤ s.length, s.sets 0 ⊆ s.sets i := by
      intro i
      induction i with
      | zero => intro _; exact le_rfl
      | succ i ih => intro hi; exact (ih (Nat.le_of_succ_le hi)).trans (s.step i hi).subset
    exact this s.length le_rfl (s.sets_zero ▸ hseed0)
  · exact fun σ' hσ' ū hū => s.terminal σ' hσ' ū hū
  · exact exists_path s.sets_zero s.step s.length le_rfl
  · intro T hT g hg
    obtain ⟨G, hG, hfin, -⟩ := exists_map_chase_result T hT g hg
    exact ⟨G, hG, hfin s⟩
  · exact Set.mem_iUnion.mpr ⟨0, s.sets_zero ▸ hseed0⟩
  · intro σ' hσ' ū hū
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hū
    obtain ⟨j, -, hj⟩ := s.fair i σ' hσ' ū hi
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  · intro B hB
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hB
    exact exists_path s.sets_zero (n := i) (fun j _ => s.step j) i le_rfl B hi
  · intro T hT g hg
    obtain ⟨G, hG, -, hinf⟩ := exists_map_chase_result T hT g hg
    exact ⟨G, hG, hinf s⟩

end Cslib.Databases.INDChase
