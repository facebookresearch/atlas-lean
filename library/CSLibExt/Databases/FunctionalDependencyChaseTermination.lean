/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencyChase
public import Mathlib.Data.Set.Card
import Mathlib.Order.OrderIsoNat

/-!
# The chase for functional dependencies terminates with a unique result

This file proves termination and uniqueness for the chase of `FunctionalDependencyChase`, on a
finite atom set over a relational schema with linearly ordered variables, and does not change its
definitions. The terms occurring in an atom set are its active domain,
`RelationalSchema.Instance.activeDomain`.

* `terminates_with_unique_result`: there is no infinite run, every partial run extends to a chase
  sequence, all chase sequences have the same outcome, the homomorphisms of successful ones have
  the same image, and every non-failing step decreases the number of distinct terms.
* `existsUnique_outcome`: the chase sequences have exactly one outcome, which is the hypothesis
  that `result` takes.

Termination counts terms: a non-failing step removes the replaced variable and brings in no new
term. For uniqueness, a term map whose image of the starting set satisfies the dependencies does
not change when a replacement of a run is applied first. So each of two successful sequences'
homomorphisms absorbs the other, and since the replacement of a step sends each term to itself or
to a smaller one, with constants before variables, the two are equal. The same absorption rules out
failure once some sequence succeeds.

## References

* [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*
  (Lemmas 10.6, 10.7 and 10.9, pp. 72–73)][arenas2022databasetheory] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Databases.FDChase

open RelationalSchema.Instance (activeDomain)

variable {S : RelationalSchema} {C V : Type*}

private theorem mapTerms_mapTerms (g h : C ⊕ V → C ⊕ V) (I : AtomSet S C V) :
    mapTerms g (mapTerms h I) = mapTerms (g ∘ h) I := by
  apply AtomSet.ext
  funext R
  exact Set.image_image (fun t : S.Attr R → C ⊕ V => g ∘ t) (fun t => h ∘ t) (I.val R)

private theorem mem_activeDomain {I : AtomSet S C V} {a : C ⊕ V} :
    a ∈ activeDomain I.val ↔ ∃ R, ∃ t ∈ I.val R, ∃ i, t i = a := by
  simp [activeDomain]

private theorem activeDomain_mapTerms (h : C ⊕ V → C ⊕ V) (I : AtomSet S C V) :
    activeDomain (mapTerms h I).val = h '' activeDomain I.val := by
  ext a
  simp only [Set.mem_image, mem_activeDomain, mapTerms_val]
  constructor
  · rintro ⟨R, _, ⟨t, ht, rfl⟩, i, rfl⟩
    exact ⟨t i, ⟨R, t, ht, i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨R, t, ht, i, rfl⟩, rfl⟩
    exact ⟨R, _, ⟨t, ht, rfl⟩, i, rfl⟩

variable [LinearOrder V] {deps : (R : S.Name) → Set (FD (S.Attr R))} {I : AtomSet S C V}

private theorem replace_self (p : V × (C ⊕ V)) : replace p (.inr p.1) = p.2 := by
  rw [replace_inr, ite_eq_left rfl]

private theorem replace_of_ne (p : V × (C ⊕ V)) {z : V} (h : z ≠ p.1) :
    replace p (.inr z) = .inr z := by
  rw [replace_inr, ite_eq_right h]

/-- For unequal terms `a` and `b` over linearly ordered variables, a non-failing action `(x, t)`
at `a, b` has `x` and `t` as its two entries, and `t` is a constant or a smaller variable. -/
private theorem replacementOf_eq_some {a b : C ⊕ V} (hab : a ≠ b) {p : V × (C ⊕ V)}
    (h : some p = replacementOf a b) :
    ((a = .inr p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = .inr p.1)) ∧ ∀ y, p.2 = .inr y → y < p.1 := by
  rcases a with c | x <;> rcases b with d | y
  · cases h
  · obtain rfl := Option.some.inj h
    exact ⟨.inr ⟨rfl, rfl⟩, by simp⟩
  · obtain rfl := Option.some.inj h
    exact ⟨.inl ⟨rfl, rfl⟩, by simp⟩
  · have hxy : x ≠ y := fun e => hab (congrArg Sum.inr e)
    obtain rfl := Option.some.inj h
    rcases hxy.lt_or_gt with hlt | hlt
    · simp [max_eq_right hlt.le, min_eq_left hlt.le, hlt]
    · simp [max_eq_left hlt.le, min_eq_right hlt.le, hlt]

/-- In a non-failing step `(x, t)` over linearly ordered variables, a variable `t` is smaller
than `x`. -/
private theorem Step.lt {p : V × (C ⊕ V)} (h : Step deps I (some p)) {y : V}
    (hy : p.2 = .inr y) : y < p.1 := by
  obtain ⟨R, f, -, i, -, u, hu, v, hv, -, hne, hp⟩ := h
  exact (replacementOf_eq_some hne hp).2 y hy

/-- A non-failing step from a finite atom set over linearly ordered variables decreases the
number of distinct terms that occur in it. -/
private theorem Step.ncard_activeDomain_lt {p : V × (C ⊕ V)} (h : Step deps I (some p)) :
    (activeDomain (mapTerms (replace p) I).val).ncard < (activeDomain I.val).ncard :=
  Set.ncard_lt_ncard h.activeDomain_ssubset
    ((RelationalSchema.Instance.isFinite_iff_finite_activeDomain I.val).1 I.property)

variable (deps) in
/-- Every finite atom set over linearly ordered variables has a chase sequence. -/
private theorem nonempty_sequence (I : AtomSet S C V) : Nonempty (Sequence deps I) := by
  induction hn : (activeDomain I.val).ncard using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    by_cases hI : ∃ p, Step deps I p
    · obtain ⟨_ | p, hp⟩ := hI
      · exact ⟨⟨[], none, .fail hp, by simp⟩⟩
      · obtain ⟨s⟩ := ih _ (hn ▸ hp.ncard_activeDomain_lt) _ rfl
        exact ⟨⟨p :: s.replacements, s.outcome, .next hp s.run, s.saturated⟩⟩
    · exact ⟨⟨[], some I, .nil I, by rintro _ ⟨⟩; exact hI⟩⟩

/-- Over linearly ordered variables, a finite run that stops at `J` followed by a finite run
from `J` is a finite run. -/
private theorem Run.append {ps qs : List (V × (C ⊕ V))} {J : AtomSet S C V}
    {outcome outcome' : Option (AtomSet S C V)} (h : Run deps I ps outcome)
    (hJ : outcome = some J) (h' : Run deps J qs outcome') : Run deps I (ps ++ qs) outcome' := by
  induction h with
  | nil I =>
    obtain rfl := Option.some.inj hJ
    exact h'
  | fail _ => cases hJ
  | next hp _ ih => exact .next hp (ih hJ)

/-- The composite of a list of replacements, first replacement applied first. -/
private abbrev comp (ps : List (V × (C ⊕ V))) : C ⊕ V → C ⊕ V :=
  ps.foldr (fun p h => h ∘ replace p) id

private theorem comp_inl (ps : List (V × (C ⊕ V))) (c : C) : comp ps (.inl c) = .inl c := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih

/-- Over linearly ordered variables, the composite of the replacements of a finite run sends each
variable to a constant or to a variable that is not larger. -/
private theorem Run.comp_inr {ps : List (V × (C ⊕ V))} {outcome : Option (AtomSet S C V)}
    (h : Run deps I ps outcome) (x : V) :
    (∃ c, comp ps (.inr x) = .inl c) ∨ ∃ y ≤ x, comp ps (.inr x) = .inr y := by
  induction h generalizing x with
  | nil I => exact .inr ⟨x, le_rfl, rfl⟩
  | fail _ => exact .inr ⟨x, le_rfl, rfl⟩
  | @next I p ps outcome hp _ ih =>
    change (∃ c, comp ps (replace p (.inr x)) = .inl c) ∨
      ∃ y ≤ x, comp ps (replace p (.inr x)) = .inr y
    by_cases hx : x = p.1
    · rw [hx, replace_self]
      rcases ht : p.2 with c | z
      · exact .inl ⟨c, comp_inl ps c⟩
      · exact (ih z).imp_right fun ⟨y, hy, h⟩ => ⟨y, hy.trans (hp.lt ht).le, h⟩
    · rw [replace_of_ne p hx]
      exact ih x

/-- Let `g` be a term map for which the image of a finite atom set `I`, over linearly ordered
variables, satisfies all dependencies. Then composing `g` with the replacements of a finite run
from `I` gives `g` again, and if the run fails then `g` identifies two distinct constants. -/
private theorem Run.absorb {ps : List (V × (C ⊕ V))} {outcome : Option (AtomSet S C V)}
    (h : Run deps I ps outcome) {g : C ⊕ V → C ⊕ V}
    (hg : ∀ R, ∀ f ∈ deps R, f.HoldsIn ((mapTerms g I).val R)) :
    g ∘ comp ps = g ∧ (outcome = none → ∃ c d, c ≠ d ∧ g (.inl c) = g (.inl d)) := by
  -- The two entries that a step compares have the same image under `g`.
  have key : ∀ {I : AtomSet S C V}, (∀ R, ∀ f ∈ deps R, f.HoldsIn ((mapTerms g I).val R)) →
      ∀ {p}, Step deps I p → ∃ a b, a ≠ b ∧ g a = g b ∧ p = replacementOf a b := by
    rintro I hg p ⟨R, f, hf, i, hi, u, hu, v, hv, huv, hne, hp⟩
    exact ⟨u i, v i, hne, hg R f hf _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      (fun j hj => congrArg g (huv j hj)) i hi, hp⟩
  induction h with
  | nil I => exact ⟨rfl, by simp⟩
  | @fail I hI =>
    refine ⟨rfl, fun _ => ?_⟩
    obtain ⟨a, b, hne, hab, hp⟩ := key hg hI
    rcases a with c | x <;> rcases b with d | y
    · exact ⟨c, d, fun e => hne (congrArg Sum.inl e), hab⟩
    all_goals cases hp
  | @next I p ps outcome hp _ ih =>
    have hgp : g ∘ replace p = g := by
      have hpg : g p.2 = g (.inr p.1) := by
        obtain ⟨a, b, hne, hab, hp⟩ := key hg hp
        rcases (replacementOf_eq_some hne hp).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab.symm
        · exact hab
      funext a
      rcases a with c | z
      · rfl
      · by_cases hz : z = p.1
        · rw [Function.comp_apply, hz, replace_self, hpg]
        · rw [Function.comp_apply, replace_of_ne p hz]
    obtain ⟨h₁, h₂⟩ := ih (by rwa [mapTerms_mapTerms, hgp])
    refine ⟨?_, h₂⟩
    change (g ∘ comp ps) ∘ replace p = g
    rw [h₁, hgp]

/-- For a successful chase sequence of a finite atom set over linearly ordered variables, the
image of the starting set under the chase homomorphism satisfies all dependencies. -/
private theorem Sequence.holdsIn_mapTerms_hom (s : Sequence deps I) {J : AtomSet S C V}
    (h : s.outcome = some J) :
    ∀ R, ∀ f ∈ deps R, f.HoldsIn ((mapTerms (s.hom h) I).val R) := by
  rw [s.map_hom h]
  exact (no_step_iff deps J).1 (s.saturated J h)

/-- The homomorphisms of two successful chase sequences of one finite atom set over linearly
ordered variables are equal, on all terms. -/
private theorem Sequence.hom_eq_hom (s s' : Sequence deps I) {J J' : AtomSet S C V}
    (h : s.outcome = some J) (h' : s'.outcome = some J') : s.hom h = s'.hom h' := by
  have h₁ : ∀ a, s.hom h (s'.hom h' a) = s.hom h a :=
    congrFun (s'.run.absorb (s.holdsIn_mapTerms_hom h)).1
  have h₂ : ∀ a, s'.hom h' (s.hom h a) = s'.hom h' a :=
    congrFun (s.run.absorb (s'.holdsIn_mapTerms_hom h')).1
  have hc : ∀ c, s.hom h (.inl c) = .inl c := comp_inl s.replacements
  have hc' : ∀ c, s'.hom h' (.inl c) = .inl c := comp_inl s'.replacements
  have hv : ∀ x, (∃ c, s.hom h (.inr x) = .inl c) ∨ ∃ y ≤ x, s.hom h (.inr x) = .inr y :=
    s.run.comp_inr
  have hv' : ∀ x, (∃ c, s'.hom h' (.inr x) = .inl c) ∨ ∃ y ≤ x, s'.hom h' (.inr x) = .inr y :=
    s'.run.comp_inr
  funext a
  rcases a with c | x
  · rw [hc, hc']
  · rcases hv x with ⟨c, hx⟩ | ⟨y, -, hx⟩
    · rw [hx, ← h₂, hx, hc']
    · rcases hv' x with ⟨c, hx'⟩ | ⟨y', -, hx'⟩
      · rw [hx', ← h₁, hx', hc]
      · -- Each representative is at most the other.
        have hy : s'.hom h' (.inr y) = .inr y' := by rw [← hx, h₂, hx']
        have hy' : s.hom h (.inr y') = .inr y := by rw [← hx', h₁, hx]
        have hle : y' ≤ y := by
          rcases hv' y with ⟨c, e⟩ | ⟨z, hz, e⟩
          · cases hy.symm.trans e
          · cases hy.symm.trans e
            exact hz
        have hle' : y ≤ y' := by
          rcases hv y' with ⟨c, e⟩ | ⟨z, hz, e⟩
          · cases hy'.symm.trans e
          · cases hy'.symm.trans e
            exact hz
        rw [hx, hx', le_antisymm hle' hle]

/-- If one chase sequence of a finite atom set over linearly ordered variables succeeds, then no
chase sequence of that atom set fails. -/
private theorem Sequence.outcome_ne_none (s s' : Sequence deps I) {J : AtomSet S C V}
    (h : s.outcome = some J) : s'.outcome ≠ none := fun h' => by
  obtain ⟨c, d, hne, hcd⟩ := (s'.run.absorb (s.holdsIn_mapTerms_hom h)).2 h'
  refine hne (Sum.inl_injective (β := V) ?_)
  calc (.inl c : C ⊕ V) = s.hom h (.inl c) := (comp_inl s.replacements c).symm
    _ = s.hom h (.inl d) := hcd
    _ = .inl d := comp_inl s.replacements d

/-- Any two chase sequences of one finite atom set over linearly ordered variables have the same
outcome. -/
private theorem Sequence.outcome_eq (s s' : Sequence deps I) : s.outcome = s'.outcome := by
  rcases h : s.outcome with _ | J <;> rcases h' : s'.outcome with _ | J'
  · rfl
  · exact (s'.outcome_ne_none s h' h).elim
  · exact (s.outcome_ne_none s' h h').elim
  · rw [← s.map_hom h, ← s'.map_hom h', s.hom_eq_hom s' h h']

/-- **The chase for functional dependencies terminates with a unique result.** Let `I` be a finite
atom set over a relational schema, with constants in a type `C` and variables in a linearly
ordered type `V`, and let `deps` assign to each relation a set of functional dependencies on its
attributes. (A schema has finitely many relations and attributes, so there are only finitely many
such dependencies, and `deps` needs no finiteness hypothesis.) Then:

1. there is no infinite run from `I` under `deps`;
2. every partial run extends to a chase sequence: a finite run from `I` that stops at an atom set
   `J` can be continued by some chase sequence `t` of `J`, and the two together form a chase
   sequence of `I` with the outcome of `t` (a run that ends in failure already is a chase
   sequence);
3. any two chase sequences of `I` have the same outcome, either failure (`none`) or the same atom
   set;
4. the chase homomorphisms of any two successful chase sequences of `I` map `I` to the same atom
   set;
5. after a non-failing step from any finite atom set `J`, the terms that occur form a proper
   subset of those that occur in `J`, so the number of distinct terms decreases.

All five clauses are derived here, for steps that treat one right-hand attribute at a time.

Source: [Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data*
(Lemmas 10.6, 10.7 and 10.9, pp. 72–73)][arenas2022databasetheory] (not read; unverified). -/
theorem terminates_with_unique_result (deps : (R : S.Name) → Set (FD (S.Attr R)))
    (I : AtomSet S C V) :
    (¬ ∃ states replacements, InfiniteRun deps I states replacements) ∧
    (∀ ps J, Run deps I ps (some J) → ∃ (s : Sequence deps I) (t : Sequence deps J),
      s.replacements = ps ++ t.replacements ∧ s.outcome = t.outcome) ∧
    (∀ s s' : Sequence deps I, s.outcome = s'.outcome) ∧
    (∀ (s s' : Sequence deps I) (J J' : AtomSet S C V) (h : s.outcome = some J)
      (h' : s'.outcome = some J'), mapTerms (s.hom h) I = mapTerms (s'.hom h') I) ∧
    (∀ (J : AtomSet S C V) (p : V × (C ⊕ V)), Step deps J (some p) →
      activeDomain (mapTerms (replace p) J).val ⊂ activeDomain J.val ∧
      (activeDomain (mapTerms (replace p) J).val).ncard < (activeDomain J.val).ncard) := by
  refine ⟨fun ⟨_, _, h⟩ => not_infiniteRun _ _ h, fun ps J h => ?_, Sequence.outcome_eq,
    fun s s' J J' h h' => by rw [s.hom_eq_hom s' h h'],
    fun J p h => ⟨h.activeDomain_ssubset, h.ncard_activeDomain_lt⟩⟩
  obtain ⟨t⟩ := nonempty_sequence deps J
  exact ⟨⟨ps ++ t.replacements, t.outcome, h.append rfl t.run, t.saturated⟩, t, rfl, rfl⟩

/-- **The functional-dependency chase has exactly one outcome.** For a finite atom set `I` over a
relational schema with linearly ordered variables, and a set of functional dependencies on each
relation, there is exactly one outcome (failure or an atom set) that some chase sequence of `I`
has. This is the hypothesis under which `result` is defined. -/
theorem existsUnique_outcome (deps : (R : S.Name) → Set (FD (S.Attr R))) (I : AtomSet S C V) :
    ∃! outcome, ∃ s : Sequence deps I, s.outcome = outcome := by
  obtain ⟨s⟩ := nonempty_sequence deps I
  refine ⟨s.outcome, ⟨s, rfl⟩, ?_⟩
  rintro _ ⟨s', rfl⟩
  exact s'.outcome_eq s

end Cslib.Databases.FDChase
