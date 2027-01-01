/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencies
public import Mathlib.Logic.Function.Basic

/-!
# The chase for functional dependencies on sets of atoms

An atom set is an instance with finite extents on a `RelationalSchema`, which requires finitely
many relation names (`RelationalSchema.finite_name`). The finite union of the name-tagged
extents is therefore a finite set of atoms. Terms tag constants `C` and variables `V` by `Sum`.
Constants precede variables, and variables are compared in a fixed linear order.
The order among constants does not matter: distinct constants conflict and equal entries are not
applicable. For the encoded case, take variables to be bit strings `List Bool` in lexicographic
order: comparison inspects at most the common prefix and the first difference or end of input.
The definitions abstract over the variable order and do not assert a time bound for an arbitrary
order or for the chase itself.

A step checks row agreement on the left side and disagreement at **one** right-side attribute.
This implements the singleton decomposition of arbitrary right sides, including the vacuous empty
right side. A replacement acts on every row of every relation; failure is not an empty instance.
Finite runs may stop early, while `Sequence` must end at failure or at a state with no applicable
step. `InfiniteRun` describes a candidate infinite run, and `not_infiniteRun` shows that none
exists: each non-failing step removes its replaced variable from the finite active domain and
adds no term (`Step.activeDomain_ssubset`). A successful sequence gives its own composition of
replacements. A canonical result requires existence and uniqueness of a completed outcome;
termination and uniqueness are not used to define the chase.

## References

* Marcelo Arenas, Pablo Barceló, Leonid Libkin, Wim Martens and Andreas Pieris,
  *Database Theory: Querying Data*, preliminary version of August 19, 2022,
  <https://github.com/pdm-book/community>, Definitions 10.2 and 10.3 (p. 70),
  Definition 10.5 and the definition of the chase homomorphism (pp. 71–73).
  We use the singleton-right-side form of their step.
* [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
  (Section 8.4, Lemma 8.4.4, p. 176)][abiteboul1995foundations], for comparison with
  `not_infiniteRun`.
-/

@[expose] public section

namespace Cslib.Databases.FDChase

/-- **Finite atom sets.** On a relational schema `S`, an atom set assigns a finite extent to
each relation name. The schema requires finitely many names, so the union of their name-tagged
extents is finite. Terms in `C ⊕ V` use the left tag for constants and the right tag for variables.
Empty extents are allowed. -/
@[ext]
structure AtomSet (S : RelationalSchema) (C V : Type*) where
  /-- The extent of each relation in the schema. -/
  val : (R : S.Name) → Set (S.Attr R → C ⊕ V)
  /-- The extents are finite. -/
  property : RelationalSchema.Instance.IsFinite (S := S) val

variable {S : RelationalSchema} {C V : Type*}

/-- **Image of an atom set under a term map.** Apply `h` to each entry of each row of each
relation of a finite instance `I`, keeping relation names and discarding duplicate rows. -/
def mapTerms (h : C ⊕ V → C ⊕ V) (I : AtomSet S C V) : AtomSet S C V :=
  ⟨fun R => (fun t => h ∘ t) '' I.val R, I.property.image (fun _ t => h ∘ t)⟩

/- The extent equation for `mapTerms`. -/
theorem mapTerms_val (h : C ⊕ V → C ⊕ V) (I : AtomSet S C V) (R : S.Name) :
    (mapTerms h I).val R = (fun t => h ∘ t) '' I.val R := rfl

variable [LinearOrder V]

/-- **One variable replacement.** For a variable `x` in a linearly ordered type `V`, the
replacement `(x, t)` sends `x` to the term `t`, fixing all other variables and all constants.
Only decidable equality on `V` is used. -/
def replace (p : V × (C ⊕ V)) : C ⊕ V → C ⊕ V :=
  Sum.elim Sum.inl (Function.update Sum.inr p.1 p.2)

/- The constant case of `replace`. -/
theorem replace_inl (p : V × (C ⊕ V)) (c : C) : replace p (.inl c) = .inl c := rfl

/-- **Evaluating a replacement on a variable.** In a linearly ordered variable type, replacing
`x` by `t` sends `z` to `t` if `z = x`, and otherwise leaves `z` unchanged. -/
theorem replace_inr (p : V × (C ⊕ V)) (z : V) :
    replace p (.inr z) = if z = p.1 then p.2 else .inr z := by
  change Function.update Sum.inr p.1 p.2 z = _
  by_cases h : z = p.1
  · subst z
    simp
  · simp [h]

/-- **Action at a disagreeing position.** For a linearly ordered variable type `V`, a pair of
entries triggers failure (`none`) if both are constants. A mixed pair sends the variable to
the constant, and a pair of variables sends the larger variable to the smaller one. This
computation is used only on unequal entries by `Step`. -/
def replacementOf (a b : C ⊕ V) : Option (V × (C ⊕ V)) :=
  match a, b with
  | .inl _, .inl _ => none
  | .inl c, .inr x | .inr x, .inl c => some (x, .inl c)
  | .inr x, .inr y => some (max x y, .inr (min x y))

/- The four tag cases for `replacementOf`. -/
theorem replacementOf_inl_inl (a b : C) :
    replacementOf (V := V) (.inl a) (.inl b) = none := rfl

theorem replacementOf_inl_inr (a : C) (x : V) :
    replacementOf (.inl a) (.inr x) = some (x, .inl a) := rfl

theorem replacementOf_inr_inl (x : V) (a : C) :
    replacementOf (.inr x) (.inl a) = some (x, .inl a) := rfl

theorem replacementOf_inr_inr (x y : V) :
    replacementOf (C := C) (.inr x) (.inr y) = some (max x y, .inr (min x y)) := rfl

/-- **One functional-dependency chase step.** On a finite atom set `I` with linearly ordered
variables, choose a relation `R`, a dependency `f ∈ deps R`, one column `i ∈ f.rhs`, and two
rows of `R` agreeing on `f.lhs` but differing at `i`. The two entries in the chosen column
determine the label: `none` for distinct constants, or `some (x, t)` for the larger term (a
variable `x`) and smaller term `t` in the constants-first order. A `some` label acts on the entire
instance by `mapTerms (replace (x, t))`; a `none` label has no instance as its result. -/
def Step (deps : (R : S.Name) → Set (FD (S.Attr R))) (I : AtomSet S C V)
    (p : Option (V × (C ⊕ V))) : Prop :=
  ∃ (R : S.Name) (f : FD (S.Attr R)), f ∈ deps R ∧
    ∃ i ∈ f.rhs, ∃ u ∈ I.val R, ∃ v ∈ I.val R,
      (∀ j ∈ f.lhs, u j = v j) ∧ u i ≠ v i ∧ p = replacementOf (u i) (v i)

/- The witness form of `Step`. -/
theorem step_iff {deps : (R : S.Name) → Set (FD (S.Attr R))} {I : AtomSet S C V}
    {p : Option (V × (C ⊕ V))} :
    Step deps I p ↔ ∃ (R : S.Name) (f : FD (S.Attr R)), f ∈ deps R ∧
      ∃ i ∈ f.rhs, ∃ u ∈ I.val R, ∃ v ∈ I.val R,
        (∀ j ∈ f.lhs, u j = v j) ∧ u i ≠ v i ∧ p = replacementOf (u i) (v i) := Iff.rfl

/-- **No applicable functional dependency.** A finite atom set with linearly ordered variables
admits no step (including failure) exactly when every dependency holds on the extent of its
relation, with variables read as ordinary values. -/
theorem no_step_iff (deps : (R : S.Name) → Set (FD (S.Attr R))) (I : AtomSet S C V) :
    (¬ ∃ p, Step deps I p) ↔ ∀ R, ∀ f ∈ deps R, f.HoldsIn (I.val R) := by
  constructor
  · intro h R f hf
    apply (f.holdsIn_iff_not_exists_violation (I.val R)).2
    rintro ⟨u, hu, v, hv, i, hi, huv, hne⟩
    exact h ⟨_, R, f, hf, i, hi, u, hu, v, hv, huv, hne, rfl⟩
  · rintro h ⟨_, R, f, hf, i, hi, u, hu, v, hv, huv, hne, _⟩
    exact (f.holdsIn_iff_not_exists_violation (I.val R)).1 (h R f hf)
      ⟨u, hu, v, hv, i, hi, huv, hne⟩

/-- **Finite run of the functional-dependency chase.** From a finite atom set, list the
non-failing replacements in execution order, applying each to the whole current atom set.
`some J` stops at `J` (whether saturated or not); `none` requires one final failing step,
not listed as a replacement. The empty list with outcome `some I` takes no steps from `I`.
Steps use the given linear order on variables with constants preceding them. -/
inductive Run (deps : (R : S.Name) → Set (FD (S.Attr R))) :
    AtomSet S C V → List (V × (C ⊕ V)) → Option (AtomSet S C V) → Prop
  | nil (I) : Run deps I [] (some I)
  | fail {I} : Step deps I none → Run deps I [] none
  | next {I p ps outcome} : Step deps I (some p) → Run deps (mapTerms (replace p) I) ps outcome →
      Run deps I (p :: ps) outcome

/-- **Infinite run of the functional-dependency chase.** A stream of finite atom sets starts
at `I`, and for every index the indicated replacement must be an applicable non-failing step
whose image is the next state. As for finite runs, variables are linearly ordered and constants
come first. Failure cannot occur in an infinite run. -/
def InfiniteRun (deps : (R : S.Name) → Set (FD (S.Attr R))) (I : AtomSet S C V)
    (states : ℕ → AtomSet S C V) (replacements : ℕ → V × (C ⊕ V)) : Prop :=
  states 0 = I ∧ ∀ n, Step deps (states n) (some (replacements n)) ∧
    states (n + 1) = mapTerms (replace (replacements n)) (states n)

/-- **The chosen replacement is applicable at each index of an infinite run.** In an infinite run
from a finite atom set, at any index `n` the indicated replacement is applicable at `states n`. -/
theorem InfiniteRun.step {deps : (R : S.Name) → Set (FD (S.Attr R))} {I : AtomSet S C V}
    {states : ℕ → AtomSet S C V} {replacements : ℕ → V × (C ⊕ V)}
    (h : InfiniteRun deps I states replacements) (n : ℕ) :
    Step deps (states n) (some (replacements n)) := (h.2 n).1

/-- **The chase for functional dependencies on sets of atoms.** Given a finite atom set `I`, a
set of dependencies `deps` on its schema and a linear order on variables, a chase sequence is a
finite run from `I` with its replacements in execution order. Each application uses a single
right-side column and replaces the larger term throughout the instance, with every constant
preceding every variable. The sequence is failing when it ends with an attempted
identification of distinct constants (`none`), or successful when it ends at an atom set with
no applicable dependency (`some J`). A zero-step run is a chase sequence exactly when its input
is already saturated. The order is abstract; lexicographic comparison of bit-string encodings
is the polynomial-time comparison convention in the encoded case.

See Marcelo Arenas, Pablo Barceló, Leonid Libkin, Wim Martens and Andreas Pieris,
*Database Theory: Querying Data*, preliminary version of August 19, 2022, Definition 10.5
and the preceding discussion (pp. 71–72), with right sides split into singletons. -/
structure Sequence (deps : (R : S.Name) → Set (FD (S.Attr R))) (I : AtomSet S C V) where
  /-- The replacements, in execution order, before any final failure. -/
  replacements : List (V × (C ⊕ V))
  /-- The final atom set, or `none` if the last step failed. -/
  outcome : Option (AtomSet S C V)
  /-- The replacements and outcome form a finite run from `I`. -/
  run : Run deps I replacements outcome
  /-- If the run did not fail, no step is applicable in the final atom set. -/
  saturated : ∀ J, outcome = some J → ¬ ∃ p, Step deps J p

variable {deps : (R : S.Name) → Set (FD (S.Attr R))} {I : AtomSet S C V}

/-- **Chase homomorphism of a successful sequence.** Compose the replacements of the indicated
successful sequence in execution order (first replacement applied first); take the identity
for an empty list. The map acts on all tagged terms, not just those occurring in `I`.
See *Database Theory: Querying Data*, preliminary version of August 19, 2022, p. 73. -/
def Sequence.hom (s : Sequence deps I) {J : AtomSet S C V}
    (_ : s.outcome = some J) : C ⊕ V → C ⊕ V :=
  s.replacements.foldr (fun p h => h ∘ replace p) id

/- The evaluation equation for the homomorphism of a successful sequence. -/
theorem Sequence.hom_apply (s : Sequence deps I) {J : AtomSet S C V}
    (h : s.outcome = some J) (t : C ⊕ V) :
    s.hom h t = s.replacements.foldr (fun p g => g ∘ replace p) id t := rfl

private theorem map_foldr_eq_of_run {ps : List (V × (C ⊕ V))} {outcome : Option (AtomSet S C V)}
    (h : Run deps I ps outcome) :
    ∀ J, outcome = some J → mapTerms (ps.foldr (fun p g => g ∘ replace p) id) I = J := by
  induction h with
  | nil I =>
    intro J h
    cases h
    apply AtomSet.ext
    funext R
    change (fun t => t) '' I.val R = I.val R
    exact Set.image_id _
  | fail _ => simp
  | @next I p ps outcome _ _ ih =>
    intro J h
    rw [← ih J h]
    apply AtomSet.ext
    funext R
    let g := ps.foldr (fun p g => g ∘ replace p) id
    exact (Set.image_image (fun t : S.Attr R → C ⊕ V => g ∘ t)
      (fun t => replace p ∘ t) (I.val R)).symm

/-- **Image of a successful chase homomorphism.** For any successful sequence of the
functional-dependency chase, mapping the finite input instance by that sequence's composed
replacements gives its final atom set. In particular, if two sequences have the same successful
outcome, their maps have the same image on the input, without asserting equality on terms. -/
theorem Sequence.map_hom (s : Sequence deps I) {J : AtomSet S C V} (h : s.outcome = some J) :
    mapTerms (s.hom h) I = J :=
  map_foldr_eq_of_run s.run J h

/-- **The unique outcome of the functional-dependency chase.** If there is a completed
sequence from the given finite atom set under `deps` and all completed sequences have the same
outcome, `result` selects that common outcome. It is `none` for failure or `some J` for a
saturated atom set `J`; a successful homomorphism still belongs to a particular sequence.
See *Database Theory: Querying Data*, preliminary version of August 19, 2022, p. 73,
the paragraph after Lemma 10.7. -/
noncomputable def result
    (h : ∃! outcome, ∃ s : Sequence deps I, s.outcome = outcome) : Option (AtomSet S C V) :=
  Classical.choose h

/-- **The unique chase result agrees with every completed sequence.** For a finite atom set
and a fixed linear order on variables, if the set of completed outcomes under `deps` is a
singleton, the outcome of any completed sequence equals `result`. -/
theorem result_eq_outcome
    (h : ∃! outcome, ∃ s : Sequence deps I, s.outcome = outcome) (s : Sequence deps I) :
    result h = s.outcome :=
  ((Classical.choose_spec h).2 _ ⟨s, rfl⟩).symm

/-! ### Termination -/

omit [LinearOrder V] in
private theorem mem_activeDomain {I : AtomSet S C V} {R : S.Name} {t : S.Attr R → C ⊕ V}
    (ht : t ∈ I.val R) (a : S.Attr R) :
    t a ∈ RelationalSchema.Instance.activeDomain (S := S) I.val :=
  Set.mem_iUnion.mpr ⟨R, Set.mem_iUnion₂.mpr ⟨t, ht, a, rfl⟩⟩

/- A non-failing label of two unequal entries replaces one of them by the other. -/
private theorem replacementOf_spec {a b : C ⊕ V} {p : V × (C ⊕ V)} (hne : a ≠ b)
    (hp : some p = replacementOf a b) :
    (Sum.inr p.1 = a ∨ Sum.inr p.1 = b) ∧ (p.2 = a ∨ p.2 = b) ∧ p.2 ≠ Sum.inr p.1 := by
  cases a with
  | inl c =>
    cases b with
    | inl d =>
      rw [replacementOf_inl_inl] at hp
      exact absurd hp (Option.some_ne_none p)
    | inr y =>
      rw [replacementOf_inl_inr] at hp
      cases hp
      exact ⟨Or.inr rfl, Or.inl rfl, Sum.inl_ne_inr⟩
  | inr x =>
    cases b with
    | inl d =>
      rw [replacementOf_inr_inl] at hp
      cases hp
      exact ⟨Or.inl rfl, Or.inr rfl, Sum.inl_ne_inr⟩
    | inr y =>
      rw [replacementOf_inr_inr] at hp
      cases hp
      have hxy : x ≠ y := fun h => hne (congrArg Sum.inr h)
      rcases le_total x y with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        exact ⟨Or.inr rfl, Or.inl rfl, fun h => hxy (Sum.inr_injective h)⟩
      · rw [max_eq_left hle, min_eq_right hle]
        exact ⟨Or.inl rfl, Or.inr rfl, fun h => hxy (Sum.inr_injective h).symm⟩

/-- **A non-failing step shrinks the active domain.** Let $I$ be a finite atom set on a relational
schema, whose entries are terms: constants, or variables from a linearly ordered set. Let $F$ give a
set of functional dependencies for each relation name. Suppose that a non-failing chase step by $F$
applies to $I$ and replaces the variable $x$ by the term $t$: two rows of one relation $R$ agree on
the left side of a dependency of $F$ for $R$ and differ at an attribute of its right side, where one
entry is $x$ and the other is $t$, a constant or a variable smaller than $x$. Let $I'$ be obtained
from $I$ by replacing $x$ by $t$ in every entry of every row. Then the active domain of $I'$, the
set of the terms that occur in its rows, is a proper subset of the active domain of $I$.

Source: derived here. -/
theorem Step.activeDomain_ssubset {I : AtomSet S C V} {p : V × (C ⊕ V)}
    (h : Step deps I (some p)) :
    RelationalSchema.Instance.activeDomain (S := S) (mapTerms (replace p) I).val ⊂
      RelationalSchema.Instance.activeDomain (S := S) I.val := by
  obtain ⟨R, f, -, i, -, u, hu, v, hv, -, hne, hp⟩ := h
  obtain ⟨hx, ht, hxt⟩ := replacementOf_spec hne hp
  have hxmem : (Sum.inr p.1 : C ⊕ V) ∈
      RelationalSchema.Instance.activeDomain (S := S) I.val := by
    rcases hx with hx | hx
    · rw [hx]
      exact mem_activeDomain hu i
    · rw [hx]
      exact mem_activeDomain hv i
  have htmem : p.2 ∈ RelationalSchema.Instance.activeDomain (S := S) I.val := by
    rcases ht with ht | ht
    · rw [ht]
      exact mem_activeDomain hu i
    · rw [ht]
      exact mem_activeDomain hv i
  have hsub : RelationalSchema.Instance.activeDomain (S := S) (mapTerms (replace p) I).val ⊆
      RelationalSchema.Instance.activeDomain (S := S) I.val \ {Sum.inr p.1} := by
    intro w hw
    obtain ⟨R', hw⟩ := Set.mem_iUnion.mp hw
    obtain ⟨t, ht', a, rfl⟩ := Set.mem_iUnion₂.mp hw
    rw [mapTerms_val] at ht'
    obtain ⟨t₀, ht₀, rfl⟩ := ht'
    change replace p (t₀ a) ∈ _
    have h₀ := mem_activeDomain ht₀ a
    cases hta : t₀ a with
    | inl c =>
      rw [hta] at h₀
      rw [replace_inl]
      exact ⟨h₀, fun hc => Sum.inl_ne_inr (Set.mem_singleton_iff.mp hc)⟩
    | inr z =>
      rw [hta] at h₀
      rw [replace_inr]
      split_ifs with hz
      · exact ⟨htmem, fun hc => hxt (Set.mem_singleton_iff.mp hc)⟩
      · exact ⟨h₀, fun hc => hz (Sum.inr_injective (Set.mem_singleton_iff.mp hc))⟩
  refine (Set.ssubset_iff_of_subset fun w hw => (hsub hw).1).2 ⟨Sum.inr p.1, hxmem, ?_⟩
  exact fun hmem => (hsub hmem).2 (Set.mem_singleton _)

/-- **The functional-dependency chase terminates.** From a finite atom set, with linearly ordered
variables and any dependencies, there is no infinite run of non-failing chase steps. A failing step
(two distinct constants) ends a finite run, so it never occurs in an infinite one.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Section 8.4, Lemma 8.4.4, p. 176)][abiteboul1995foundations], first clause, stated there for the
tableau chase; the extension to this chase on atom sets with functional dependencies only, which
allows constants and several relations, is derived here. -/
theorem not_infiniteRun (states : ℕ → AtomSet S C V) (replacements : ℕ → V × (C ⊕ V)) :
    ¬ InfiniteRun deps I states replacements := by
  intro h
  have hfin : ∀ n, (RelationalSchema.Instance.activeDomain (S := S) (states n).val).Finite :=
    fun n => (RelationalSchema.Instance.isFinite_iff_finite_activeDomain _).1
      (states n).property
  have hlt : ∀ n, (hfin (n + 1)).toFinset.card < (hfin n).toFinset.card := by
    intro n
    have hs := (h.step n).activeDomain_ssubset
    rw [← (h.2 n).2] at hs
    exact Finset.card_lt_card (Set.Finite.toFinset_ssubset_toFinset.mpr hs)
  have hle : ∀ n, (hfin n).toFinset.card + n ≤ (hfin 0).toFinset.card := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := hlt n
      omega
  have := hle ((hfin 0).toFinset.card + 1)
  omega

end Cslib.Databases.FDChase
