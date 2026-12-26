/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.KRelation
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring

/-!
# Z-relations and delta rules for incremental maintenance

A `ℤ`-relation is a `K`-relation with integer coefficients: a finitely supported function from
tuples to `ℤ`, an abelian group under pointwise addition. Bags (`ℕ`-relations) embed by casting the
multiplicities and sets by their indicator functions. Selection and projection of the positive
algebra are additive, so the change of their output is their value on the change of their input.
Union is pointwise addition of multiplicities (additive union), so for inputs `R` and `R'` its
change is `ΔR + ΔR'`; the SQL set union of the source's Table 1 applies duplicate elimination to
this sum and is not linear. Join multiplies coefficients, so it is additive in each argument and
its change has three terms. Duplicate elimination, which keeps multiplicity `1` for positive
multiplicities and `0` otherwise, is not additive.

Source: [M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental view
maintenance for rich query languages* (arXiv:2203.16684v1, §3, Theorems 3.3 and 3.4, p. 4; §4.1,
Definitions 4.1 to 4.3, p. 5; §4.2, Table 1, p. 6)][budiu2022dbsp].
-/

@[expose] public section

namespace Cslib.Databases

open KRelation

variable {A : Type*}

local notation "Rows(" D ", " S ")" => Subtype (Tuple.IsOver (D := D) S)

/-- **Duplicate elimination on $\mathbb Z$-relations.** For a $\mathbb Z$-relation $r$ on a heading
$S$, that is, a $K$-relation with integer coefficients, $\operatorname{distinct}(r)$ is the
$\mathbb Z$-relation on $S$ with $\operatorname{distinct}(r)(t) = 1$ when $r(t) > 0$ and
$\operatorname{distinct}(r)(t) = 0$ otherwise.

Source: [M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental
view maintenance for rich query languages* (arXiv:2203.16684v1, §4.1, Definition 4.3,
p. 5)][budiu2022dbsp]. -/
noncomputable def ZRelation.distinct {D : Type*} {S : Finset A} (r : KRelation D ℤ S) :
    KRelation D ℤ S :=
  Finsupp.mapRange (fun n : ℤ => if 0 < n then 1 else 0) (by simp) r

/-- **Z-relations and delta rules for incremental maintenance.** Let $S$ and $T$ be finite
headings, call a $K$-relation with integer coefficients a $\mathbb Z$-relation, with addition and
subtraction of coefficients, and use the operations of the positive relational algebra. Then:

1. bags embed: sending an $\mathbb N$-relation on $S$ to the $\mathbb Z$-relation with the same
   coefficients is injective, with image the $\mathbb Z$-relations with nonnegative coefficients;
2. sets embed: sending a finite set of tuples over $S$ to its indicator is injective, with image
   the $\mathbb Z$-relations whose coefficients are $0$ or $1$;
3. for $\mathbb Z$-relations $R$ and $\Delta R$ on $S$, selection by a predicate and projection
   onto a subheading $T \subseteq S$ satisfy $Q(R + \Delta R) - Q(R) = Q(\Delta R)$, and union,
   which adds multiplicities, satisfies
   $(R + \Delta R) \cup (R' + \Delta R') - R \cup R' = \Delta R \cup \Delta R'$ for
   $\mathbb Z$-relations $R$, $\Delta R$, $R'$ and $\Delta R'$ on $S$;
4. for $R$ and $\Delta R$ on $S$ and $R'$ and $\Delta R'$ on $T$, join satisfies
   $(R + \Delta R) \bowtie (R' + \Delta R') - R \bowtie R'
   = \Delta R \bowtie R' + R \bowtie \Delta R' + \Delta R \bowtie \Delta R'$; and
5. if there is a tuple over $S$, then some $\mathbb Z$-relations $R$ and $\Delta R$ on $S$ have
   $\operatorname{distinct}(R + \Delta R) - \operatorname{distinct}(R)
   \ne \operatorname{distinct}(\Delta R)$: duplicate elimination is not additive.

Source: [M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental view
maintenance for rich query languages* (arXiv:2203.16684v1: §4.1, Definitions 4.1 to 4.3, p. 5, for
Z-relations, sets, bags and duplicate elimination; §3, Theorems 3.3 and 3.4, p. 4, for the
incremental forms of linear and bilinear operators; §4.2, Table 1 and the text after it, p. 6, and
§4.5, p. 8, for the linearity of selection, projection and additive union, the bilinearity of join
and the failure of linearity of duplicate elimination)][budiu2022dbsp]. The exact images of the two
embeddings, and the failure of additivity of duplicate elimination on every heading with a tuple,
are derived here. -/
theorem ZRelation.deltaRules [DecidableEq A] {D : Type*} {S T : Finset A} :
    (Function.Injective (Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero :
        KRelation D ℕ S → KRelation D ℤ S) ∧
      Set.range (Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero :
        KRelation D ℕ S → KRelation D ℤ S) = {r | ∀ t, 0 ≤ r t}) ∧
    (Function.Injective (fun X : Finset (Rows(D, S)) => ∑ t ∈ X, Finsupp.single t (1 : ℤ)) ∧
      Set.range (fun X : Finset (Rows(D, S)) => ∑ t ∈ X, Finsupp.single t (1 : ℤ)) =
        {r | ∀ t, r t = 0 ∨ r t = 1}) ∧
    (∀ (p : Rows(D, S) → Prop) (R ΔR : KRelation D ℤ S),
      (positiveAlgebra A D ℤ).select p (R + ΔR) - (positiveAlgebra A D ℤ).select p R =
        (positiveAlgebra A D ℤ).select p ΔR) ∧
    (∀ (h : T ⊆ S) (R ΔR : KRelation D ℤ S),
      (positiveAlgebra A D ℤ).project h (R + ΔR) - (positiveAlgebra A D ℤ).project h R =
        (positiveAlgebra A D ℤ).project h ΔR) ∧
    (∀ R ΔR R' ΔR' : KRelation D ℤ S,
      (positiveAlgebra A D ℤ).union (R + ΔR) (R' + ΔR') - (positiveAlgebra A D ℤ).union R R' =
        (positiveAlgebra A D ℤ).union ΔR ΔR') ∧
    (∀ (R ΔR : KRelation D ℤ S) (R' ΔR' : KRelation D ℤ T),
      (positiveAlgebra A D ℤ).join (R + ΔR) (R' + ΔR') - (positiveAlgebra A D ℤ).join R R' =
        (positiveAlgebra A D ℤ).join ΔR R' + (positiveAlgebra A D ℤ).join R ΔR' +
          (positiveAlgebra A D ℤ).join ΔR ΔR') ∧
    ∀ _t : Rows(D, S), ¬ ∀ R ΔR : KRelation D ℤ S,
      ZRelation.distinct (R + ΔR) - ZRelation.distinct R = ZRelation.distinct ΔR := by
  classical
  have hind : ∀ (X : Finset (Rows(D, S))) (t : Rows(D, S)),
      (∑ u ∈ X, Finsupp.single u (1 : ℤ)) t = if t ∈ X then 1 else 0 := by
    intro X t
    induction X using Finset.induction_on with
    | empty => simp
    | insert a X ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      by_cases h1 : a = t
      · subst h1
        simp [ha]
      · by_cases h2 : t ∈ X
        · simp [h1, h2, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1]
  refine ⟨⟨fun r s h => ?_, ?_⟩, ⟨fun X Y h => ?_, ?_⟩, fun p R ΔR => ?_, fun h R ΔR => ?_,
    fun R ΔR R' ΔR' => ?_, fun R ΔR R' ΔR' => ?_, fun t hlin => ?_⟩
  · ext t
    have := congrArg (fun f => f t) h
    simpa using this
  · ext r
    constructor
    · rintro ⟨s, rfl⟩ t
      simp
    · intro hr
      refine ⟨Finsupp.mapRange Int.toNat (by simp) r, ?_⟩
      ext t
      simp [Int.toNat_of_nonneg (hr t)]
  · ext t
    have := congrArg (fun f => f t) h
    simp only [hind] at this
    by_cases hX : t ∈ X <;> by_cases hY : t ∈ Y <;> simp_all
  · ext r
    constructor
    · rintro ⟨X, rfl⟩ t
      rw [hind]
      split_ifs <;> simp
    · intro hr
      refine ⟨r.support, ?_⟩
      ext t
      rw [hind]
      by_cases ht : t ∈ r.support
      · simp only [ht, ↓reduceIte]
        rcases hr t with h0 | h1
        · exact absurd h0 (Finsupp.mem_support_iff.mp ht)
        · exact h1.symm
      · simp only [ht, ↓reduceIte]
        exact (Finsupp.notMem_support_iff.mp ht).symm
  · ext t
    simp only [Finsupp.coe_sub, Pi.sub_apply, select_apply, Finsupp.coe_add, Pi.add_apply]
    split_ifs <;> ring
  · change Finsupp.mapDomain (onSubheading h) (R + ΔR) - Finsupp.mapDomain (onSubheading h) R =
      Finsupp.mapDomain (onSubheading h) ΔR
    rw [Finsupp.mapDomain_add, add_sub_cancel_left]
  · ext t
    simp only [Finsupp.coe_sub, Pi.sub_apply, union_apply, Finsupp.coe_add, Pi.add_apply]
    ring
  · ext t
    simp only [Finsupp.coe_sub, Pi.sub_apply, join_apply, Finsupp.coe_add, Pi.add_apply]
    ring
  · have := congrArg (fun f => f t) (hlin (Finsupp.single t 1) (Finsupp.single t 1))
    simp [ZRelation.distinct] at this

end Cslib.Databases
