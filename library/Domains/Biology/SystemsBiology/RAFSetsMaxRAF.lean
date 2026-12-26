/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Minimal
public import MathlibExt.Order.FixedPoints.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Iterate

/-!
# RAF sets and the maxRAF algorithm

Food closure ignores catalysis: a product can therefore catalyse the very reaction that makes it.
The inner iteration grows a set of molecules; the outer iteration prunes a set of reactions.
`CatalyticReactionSystem.mem_maxRAF_iff` identifies the result with the union of all RAFs, including
when that family is empty. The bound on pruning rounds is not a bound on elementary operations.
-/

@[expose] public section

/-- A catalytic reaction system on molecule types `M` and reaction labels `R` specifies a finite
food set and, for each reaction, finite sets of reactants, products and catalysts. Membership of
`x` in the catalysts of `r` represents the pair `(x, r)` in the catalysis relation. The
finite-system algorithm takes `M` and `R` to be finite types.

Sources: Sousa, Hordijk, Steel & Martin, *Autocatalytic sets in E. coli metabolism*,
“Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7. -/
structure CatalyticReactionSystem (M R : Type*) where
  /-- The finite set of molecule types freely available as food.

Sources: Sousa et al., “Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7. -/
  food : Finset M
  /-- For each reaction `r`, the set of molecule types required as reactants.

Sources: Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2. -/
  reactants : R → Finset M
  /-- For each reaction `r`, the set of molecule types produced by `r`.

Sources: Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2. -/
  products : R → Finset M
  /-- For each reaction `r`, the set of molecule types `x` for which `(x, r)` is in the catalysis
relation. One such molecule suffices to catalyse `r`.

Sources: Sousa et al., “Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7. -/
  catalysts : R → Finset M

namespace CatalyticReactionSystem

variable {M R : Type*} [DecidableEq M] (Q : CatalyticReactionSystem M R)

/-- Given finite reaction and molecule sets `S` and `W`, with decidable equality of molecules, a
food-closure round takes the food and all products of reactions in `S` whose reactants are
contained in `W`, ignoring catalysts.

Sources: derived from Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2. -/
def foodStep (S : Finset R) (W : Finset M) : Finset M :=
  Q.food ∪ (S.filter fun r => Q.reactants r ⊆ W).biUnion Q.products

private theorem mem_foodStep {S : Finset R} {W : Finset M} {x : M} :
    x ∈ Q.foodStep S W ↔ x ∈ Q.food ∨ ∃ r ∈ S, Q.reactants r ⊆ W ∧ x ∈ Q.products r := by
  simp [foodStep, and_assoc]

private theorem foodStep_mono (S : Finset R) : Monotone (Q.foodStep S) := by
  intro U V hUV x hx
  apply Q.mem_foodStep.mpr
  rcases Q.mem_foodStep.mp hx with hx | ⟨r, hr, hU, hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨r, hr, hU.trans hUV, hx⟩

variable [Fintype M]

/-- For a finite molecule type `M` with decidable equality and a finite reaction set `S`, the food
closure is obtained by starting with no molecules and repeatedly taking food together with the
products of reactions in `S` whose reactants are present. The iteration uses `|M|` steps and
ignores catalysis.

Sources: Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2;
the bounded iteration is derived here. -/
def foodClosure (S : Finset R) : Finset M := Finset.lfpFin (Q.foodStep S)

/-- For a finite molecule type with decidable equality and a finite reaction set `S`, its food
closure is the least molecule set `W` containing the food such that, for each `r ∈ S`, containment
of all its reactants in `W` implies containment of all its products in `W`.

Sources: Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2. -/
theorem isLeast_foodClosure (S : Finset R) :
    IsLeast {W : Finset M | Q.food ⊆ W ∧ ∀ r ∈ S, Q.reactants r ⊆ W → Q.products r ⊆ W}
      (Q.foodClosure S) := by
  have hfix : Q.foodStep S (Q.foodClosure S) = Q.foodClosure S :=
    Finset.lfpFin_fixed (Q.foodStep_mono S)
  refine ⟨⟨fun x hx => hfix.le (Q.mem_foodStep.mpr (Or.inl hx)), ?_⟩, ?_⟩
  · intro r hr hρ x hx
    exact hfix.le (Q.mem_foodStep.mpr (Or.inr ⟨r, hr, hρ, hx⟩))
  · intro W hW
    apply Finset.lfpFin_le (Q.foodStep_mono S)
    intro x hx
    rcases Q.mem_foodStep.mp hx with hx | ⟨r, hr, hρ, hx⟩
    · exact hW.1 hx
    · exact hW.2 r hr hρ hx

/-- With finitely many molecule types and decidable molecule equality, enlarging the finite
reaction set can only enlarge its food closure, with the same food, reactants and products.

Sources: derived from Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2. -/
theorem foodClosure_mono : Monotone Q.foodClosure := by
  intro S T hST
  obtain ⟨hF, hT⟩ := (Q.isLeast_foodClosure T).1
  exact (Q.isLeast_foodClosure S).2 ⟨hF, fun r hr => hT r (hST hr)⟩

/-- With finitely many molecule types and decidable molecule equality, a finite reaction set `S`
is food-generated when each reactant of every reaction of `S` belongs to the food closure under
`S` itself.

Sources: Sousa et al., “Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7. -/
def IsFoodGenerated (S : Finset R) : Prop :=
  ∀ r ∈ S, Q.reactants r ⊆ Q.foodClosure S

/-- With finitely many molecule types and decidable molecule equality, a finite reaction set `S`
is reflexively autocatalytic when each of its reactions has at least one catalyst in the food
closure under `S` itself.

Sources: Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2. -/
def IsReflexivelyAutocatalytic (S : Finset R) : Prop :=
  ∀ r ∈ S, ∃ x ∈ Q.catalysts r, x ∈ Q.foodClosure S

/-- For a finite molecule type with decidable equality, a finite reaction set `S` is a RAF
precisely when it is nonempty, food-generated, and reflexively autocatalytic. Both conditions
refer to the closure under `S`.

Sources: Sousa et al., “Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7;
Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2. -/
def IsRAF (S : Finset R) : Prop := S.Nonempty ∧ Q.IsFoodGenerated S ∧ Q.IsReflexivelyAutocatalytic S

/-- With finitely many molecule types and decidable molecule equality, a finite reaction set `S`
is an irreducible RAF when it is a RAF and no proper subset of `S` is a RAF. This is
inclusion-minimality, not minimum size.

Sources: Sousa et al., “Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7. -/
def IsIrreducibleRAF (S : Finset R) : Prop := Minimal Q.IsRAF S

/-- With finitely many molecule types and decidable molecule equality, one pruning round on a
finite reaction set `S` retains exactly the reactions in `S` whose reactants and at least one
catalyst lie in its food closure. The closure is recomputed for `S` at each round.

Sources: Hordijk, Smith & Steel, “Pseudo-RAFs and their use in a modified RAF algorithm” (2015),
doi:10.1186/s13015-015-0042-8. -/
def prune (S : Finset R) : Finset R :=
  let W := Q.foodClosure S
  S.filter fun r => Q.reactants r ⊆ W ∧ (Q.catalysts r ∩ W).Nonempty

private theorem mem_prune {S : Finset R} {r : R} : r ∈ Q.prune S ↔
    r ∈ S ∧ Q.reactants r ⊆ Q.foodClosure S ∧ ∃ x ∈ Q.catalysts r, x ∈ Q.foodClosure S := by
  simp [prune, Finset.Nonempty]

private theorem prune_mono : Monotone Q.prune := by
  intro S T hST r hr
  obtain ⟨hr, hρ, x, hx, hF⟩ := Q.mem_prune.mp hr
  have hclosure := Q.foodClosure_mono hST
  exact Q.mem_prune.mpr ⟨hST hr, hρ.trans hclosure, x, hx, hclosure hF⟩

/-- With finitely many molecule types and decidable molecule equality, a finite reaction set `S`
is a RAF if and only if it is nonempty and one pruning round leaves it unchanged. The empty fixed
point is not a RAF.

Sources: Hordijk, Smith & Steel, “Pseudo-RAFs and their use in a modified RAF algorithm” (2015),
doi:10.1186/s13015-015-0042-8. -/
theorem isRAF_iff_prune_eq (S : Finset R) : Q.IsRAF S ↔ S.Nonempty ∧ Q.prune S = S := by
  constructor
  · rintro ⟨hS, hF, hC⟩
    exact ⟨hS, le_antisymm (Finset.filter_subset _ _) fun r hr =>
      Q.mem_prune.mpr ⟨hr, hF r hr, hC r hr⟩⟩
  · rintro ⟨hS, hfix⟩
    have hmem (r : R) (hr : r ∈ S) := Q.mem_prune.mp (hfix.ge hr)
    exact ⟨hS, fun r hr => (hmem r hr).2.1, fun r hr => (hmem r hr).2.2⟩

/-- Assume finitely many molecule types and decidable equality on molecules and reactions. If
finite reaction sets `S` and `T` are both RAFs in the same system, their union is a RAF.

Sources: Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2;
the union property is derived here from monotonicity. -/
theorem isRAF_union [DecidableEq R] {S T : Finset R} (hS : Q.IsRAF S) (hT : Q.IsRAF T) :
    Q.IsRAF (S ∪ T) := by
  obtain ⟨hne, hs⟩ := (Q.isRAF_iff_prune_eq S).mp hS
  have ht := ((Q.isRAF_iff_prune_eq T).mp hT).2
  apply (Q.isRAF_iff_prune_eq _).mpr
  refine ⟨hne.mono Finset.subset_union_left, le_antisymm (Finset.filter_subset _ _) ?_⟩
  apply Finset.union_subset
  · exact hs.ge.trans (Q.prune_mono Finset.subset_union_left)
  · exact ht.ge.trans (Q.prune_mono Finset.subset_union_right)

section
variable [Fintype R]

/-- For finite molecule and reaction types with decidable molecule equality, `maxRAF` is the
result of `|R|` successive pruning rounds starting from all reactions. The empty result represents
absence of a RAF.

Sources: Sousa et al., “Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7;
Hordijk, Smith & Steel (2015), doi:10.1186/s13015-015-0042-8. -/
def maxRAF : Finset R := Finset.gfpFin Q.prune

/-- For finite molecule and reaction types with decidable molecule equality, the reaction sets
obtained by successive pruning from the full set are decreasing: a later round is a subset of
every earlier round.

Sources: Hordijk, Smith & Steel (2015), doi:10.1186/s13015-015-0042-8. -/
theorem antitone_prune_iterate : Antitone (fun n : ℕ => Q.prune^[n] Finset.univ) :=
  Monotone.antitone_iterate_of_map_le (f := Q.prune) Q.prune_mono (Finset.subset_univ _)

/-- For finite molecule and reaction types with decidable molecule equality and `n ≥ |R|`, the
`n`-th pruning iterate from all reactions equals `maxRAF`. Thus even when there is no RAF at most
`|R|` rounds are needed.

Sources: bound derived here from the reduction in Hordijk, Smith & Steel (2015),
doi:10.1186/s13015-015-0042-8. -/
theorem prune_iterate_eq_maxRAF {n : ℕ} (hn : Fintype.card R ≤ n) :
    Q.prune^[n] Finset.univ = Q.maxRAF := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Finset.gfpFin_fixed Q.prune_mono

/-- For finite molecule and reaction types with decidable molecule equality, if pruning does not
change the `n`-th iterate from all reactions, that iterate already equals the algorithm's output,
even when `n < |R|`.

Sources: Hordijk, Smith & Steel, “The basic RAF algorithm” (2015), doi:10.1186/s13015-015-0042-8. -/
theorem prune_iterate_eq_maxRAF_of_fixed {n : ℕ}
    (h : Q.prune (Q.prune^[n] Finset.univ) = Q.prune^[n] Finset.univ) :
    Q.prune^[n] Finset.univ = Q.maxRAF := by
  have hbound := Q.prune_iterate_eq_maxRAF (Nat.le_add_right (Fintype.card R) n)
  rwa [Function.iterate_add_apply, Function.iterate_fixed h] at hbound

private theorem subset_maxRAF {S : Finset R} (h : Q.IsRAF S) : S ⊆ Q.maxRAF :=
  Finset.le_gfpFin Q.prune_mono ((Q.isRAF_iff_prune_eq S).mp h).2.ge

private theorem isRAF_maxRAF_of_nonempty (h : Q.maxRAF.Nonempty) : Q.IsRAF Q.maxRAF :=
  (Q.isRAF_iff_prune_eq _).mpr ⟨h, Finset.gfpFin_fixed Q.prune_mono⟩

/-- For finite molecule and reaction types with decidable molecule equality and any reaction `r`,
the maxRAF algorithm retains `r` exactly when some RAF contains `r`. Its output is thus the union
of all RAFs, with the union of an empty family interpreted as the empty set.

Sources: Sousa et al., “Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7;
Smith, Steel & Hordijk, “Definitions” (2014), doi:10.1186/1759-2208-5-2. -/
theorem mem_maxRAF_iff {r : R} : r ∈ Q.maxRAF ↔ ∃ S, Q.IsRAF S ∧ r ∈ S :=
  ⟨fun hr => ⟨Q.maxRAF, Q.isRAF_maxRAF_of_nonempty ⟨r, hr⟩, hr⟩,
    fun ⟨_, hS, hr⟩ => Q.subset_maxRAF hS hr⟩

/-- For finite molecule and reaction types with decidable molecule equality, starting from all
reactions and pruning to a fixed point returns the empty set if and only if no RAF exists.

Sources: Hordijk, Smith & Steel (2015), doi:10.1186/s13015-015-0042-8. -/
theorem maxRAF_eq_empty_iff : Q.maxRAF = ∅ ↔ ¬ ∃ S, Q.IsRAF S := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  apply not_congr
  exact ⟨fun h => ⟨_, Q.isRAF_maxRAF_of_nonempty h⟩,
    fun ⟨_, h⟩ => h.1.mono (Q.subset_maxRAF h)⟩

/-- For finite molecule and reaction types with decidable molecule equality, if there is at least
one RAF, the algorithm returns a RAF containing every RAF in the system.

Sources: Sousa et al., “Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7. -/
theorem isGreatest_maxRAF (h : ∃ S, Q.IsRAF S) : IsGreatest {S | Q.IsRAF S} Q.maxRAF := by
  obtain ⟨S, hS⟩ := h
  exact ⟨Q.isRAF_maxRAF_of_nonempty (hS.1.mono (Q.subset_maxRAF hS)), fun _ => Q.subset_maxRAF⟩

end

/-- For finite molecule and reaction types with decidable molecule equality, if the system
contains a RAF, it has exactly one inclusion-maximal RAF.

Sources: Sousa et al., “Autocatalytic sets” (2015), doi:10.1186/s13322-015-0009-7. -/
theorem existsUnique_maximal_isRAF [Finite R] (h : ∃ S, Q.IsRAF S) : ∃! S, Maximal Q.IsRAF S := by
  let _ := Fintype.ofFinite R
  obtain ⟨hm, hgreat⟩ := Q.isGreatest_maxRAF h
  refine ⟨Q.maxRAF, ⟨hm, fun _ hS _ => hgreat hS⟩, ?_⟩
  intro S hS
  exact le_antisymm (hgreat hS.1) (hS.2 hm (hgreat hS.1))

end CatalyticReactionSystem
