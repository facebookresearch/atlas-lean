/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Sections of least cost

Let a group `G` act on a set `V` and let `x₀ : V` have stabiliser `H`. A section (`IsSection`) is a
map `τ` from `V` to `G` which away from `x₀` takes values in `H` and is `H`-equivariant. For
`u v : V` the set `separators x₀ τ u v` consists of the elements `a` with `τ (a • u) = 1` and
`τ (a • v) ≠ 1`, where `a • u` and `a • v` are different from `x₀`; the cost of `τ` for a finite set
of pairs with weights (`sectionCost`) is the weighted sum of the numbers of these elements.

Suppose that `H` is torsion-free, that the weights are positive, and that a section has finitely
many separating elements for each of the given pairs and least cost among the sections with this
property. Then it is nested (`NestedAt`) at the translates of `x₀` and the points which are joined
by these pairs: `nestedAt_of_isLeast`.
-/

open MulAction Pointwise

namespace AlmostInvariant

variable {G : Type*} [Group G] {V : Type*} [MulAction G V]

/-- **Sections.** Let a group $G$ act on a set $V$, let $x_0 \in V$ and let $H$ be the stabiliser
of $x_0$. A section is a map $\tau : V \to G$ which on $V \setminus \{x_0\}$ takes values in $H$
and satisfies $\tau(h v) = h\,\tau(v)$ for $h \in H$. The value at $x_0$ is arbitrary. -/
public structure IsSection (x₀ : V) (τ : V → G) : Prop where
  mem : ∀ v, v ≠ x₀ → τ v ∈ stabilizer G x₀
  smul : ∀ h ∈ stabilizer G x₀, ∀ v, v ≠ x₀ → τ (h • v) = h * τ v

/-- **Separating elements.** For a map $\tau : V \to G$ and $u, v \in V$, this is the set of all
$a \in G$ such that $a u$ and $a v$ are different from $x_0$, $\tau(a u) = 1$ and
$\tau(a v) \ne 1$. -/
@[expose] public def separators (x₀ : V) (τ : V → G) (u v : V) : Set G :=
  {a | a • u ≠ x₀ ∧ a • v ≠ x₀ ∧ τ (a • u) = 1 ∧ τ (a • v) ≠ 1}

/-- The elements of the group which move exactly one of `u` and `v` into `B`. -/
private def boundary (B : Set V) (u v : V) : Set G := {a | ¬ (a • u ∈ B ↔ a • v ∈ B)}

private lemma ncard_eq_zero_of_forall {α : Type*} {S : Set α} (h : ∀ a, a ∉ S) : S.ncard = 0 := by
  rw [Set.eq_empty_of_forall_notMem h, Set.ncard_empty]

/-! ### Counting along the cosets of a subgroup -/

/-- A finite set of group elements is counted along the right cosets of a subgroup. -/
private lemma ncard_eq_sum (H : Subgroup G) {S : Set G} (hS : S.Finite)
    (F : Finset (Quotient (QuotientGroup.rightRel H)))
    (hF : ∀ a ∈ S, (Quotient.mk _ a : Quotient (QuotientGroup.rightRel H)) ∈ F) :
    S.ncard = ∑ q ∈ F, {h : H | (h : G) * q.out ∈ S}.ncard := by
  classical
  obtain ⟨S, rfl⟩ := hS.exists_finset_coe
  rw [Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise (f := fun a =>
    (Quotient.mk _ a : Quotient (QuotientGroup.rightRel H))) (t := F) (fun a ha => hF a ha)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  refine (Set.ncard_congr (fun (h : H) _ => (h : G) * q.out) (fun h hh => ?_)
    (fun h h' _ _ hhh => Subtype.ext (mul_right_cancel hhh)) ?_).symm
  · refine ⟨hh, ?_⟩
    conv_rhs => rw [← Quotient.out_eq q]
    refine Quotient.sound ?_
    change QuotientGroup.rightRel H _ _
    simp [QuotientGroup.rightRel_apply]
  · rintro b ⟨hb, hq⟩
    have := Quotient.exact ((Quotient.out_eq q).trans hq.symm)
    rw [← Quotient.eq_iff_equiv, Quotient.eq, QuotientGroup.rightRel_apply] at this
    exact ⟨⟨_, this⟩, by simpa using hb, by simp⟩

/-- The number of elements of a set in a right coset does not depend on the representative. -/
private lemma ncard_coset_eq (H : Subgroup G) (S : Set G) {g o : G} (hr : g * o⁻¹ ∈ H) :
    {h : H | (h : G) * o ∈ S}.ncard = {h : H | (h : G) * g ∈ S}.ncard :=
  Set.ncard_congr (fun h _ => h * ⟨g * o⁻¹, hr⟩⁻¹) (fun h hh => by simpa [mul_assoc] using hh)
    (fun _ _ _ _ h => mul_right_cancel h) fun b hb =>
      ⟨b * ⟨g * o⁻¹, hr⟩, by simpa [mul_assoc] using hb, by simp⟩

/-- Let `S₁` and `S₂` be sets with finite intersections with the right cosets of a subgroup, and
`S₃` and `S₄` finite sets. If `S₁` and `S₂` together have at most as many elements as `S₃` and `S₄`
in each right coset, then `S₁` and `S₂` are finite and the same inequality holds for the whole sets.
It is strict if it is strict for one coset. -/
private lemma ncard_add_le_of_coset (H : Subgroup G) {S₁ S₂ S₃ S₄ : Set G}
    (h₁ : ∀ g : G, {h : H | (h : G) * g ∈ S₁}.Finite)
    (h₂ : ∀ g : G, {h : H | (h : G) * g ∈ S₂}.Finite) (h₃ : S₃.Finite) (h₄ : S₄.Finite)
    (h : ∀ g : G, {h : H | (h : G) * g ∈ S₁}.ncard + {h : H | (h : G) * g ∈ S₂}.ncard ≤
      {h : H | (h : G) * g ∈ S₃}.ncard + {h : H | (h : G) * g ∈ S₄}.ncard) :
    S₁.Finite ∧ S₂.Finite ∧ S₁.ncard + S₂.ncard ≤ S₃.ncard + S₄.ncard ∧
    ((∃ g : G, {h : H | (h : G) * g ∈ S₁}.ncard + {h : H | (h : G) * g ∈ S₂}.ncard <
      {h : H | (h : G) * g ∈ S₃}.ncard + {h : H | (h : G) * g ∈ S₄}.ncard) →
      S₁.ncard + S₂.ncard < S₃.ncard + S₄.ncard) := by
  classical
  -- a coset with a positive number on the right meets `S₃` or `S₄`
  have hpos : ∀ g : G, 0 < {h : H | (h : G) * g ∈ S₃}.ncard + {h : H | (h : G) * g ∈ S₄}.ncard →
      ∃ h : H, (h : G) * g ∈ S₃ ∪ S₄ := by
    intro g hg
    by_contra! hcon
    have h0 : ∀ S : Set G, S ⊆ S₃ ∪ S₄ → {h : H | (h : G) * g ∈ S}.ncard = 0 := fun S hS =>
      ncard_eq_zero_of_forall fun k hk => hcon k (hS hk)
    rw [h0 _ Set.subset_union_left, h0 _ Set.subset_union_right] at hg
    exact lt_irrefl _ hg
  have hfin : ∀ S : Set G, (∀ g : G, {h : H | (h : G) * g ∈ S}.Finite) →
      (∀ g : G, {h : H | (h : G) * g ∈ S}.ncard ≤
        {h : H | (h : G) * g ∈ S₃}.ncard + {h : H | (h : G) * g ∈ S₄}.ncard) → S.Finite := by
    intro S hS hle
    refine ((h₃.union h₄).biUnion fun b _ =>
      (hS b).image fun h : H => (h : G) * b).subset fun a ha => ?_
    obtain ⟨k, hk⟩ := hpos a (((Set.ncard_pos (hS a)).2 ⟨1, by simpa using ha⟩).trans_le (hle a))
    exact Set.mem_iUnion₂.2 ⟨_, hk, k⁻¹, by simpa using ha, by simp⟩
  have hf₁ := hfin S₁ h₁ fun g => (Nat.le_add_right _ _).trans (h g)
  have hf₂ := hfin S₂ h₂ fun g => (Nat.le_add_left _ _).trans (h g)
  let F : Finset (Quotient (QuotientGroup.rightRel H)) :=
    (hf₁.toFinset ∪ hf₂.toFinset ∪ h₃.toFinset ∪ h₄.toFinset).image (fun a => Quotient.mk _ a)
  have hF : ∀ S : Set G, (S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) → ∀ a ∈ S,
      (Quotient.mk _ a : Quotient (QuotientGroup.rightRel H)) ∈ F := by
    intro S hS a ha
    apply Finset.mem_image_of_mem
    rcases hS with rfl | rfl | rfl | rfl <;> simp [ha]
  rw [ncard_eq_sum H hf₁ F (hF _ (by simp)), ncard_eq_sum H hf₂ F (hF _ (by simp)),
    ncard_eq_sum H h₃ F (hF _ (by simp)), ncard_eq_sum H h₄ F (hF _ (by simp)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine ⟨hf₁, hf₂, Finset.sum_le_sum fun q _ => h _, ?_⟩
  rintro ⟨g, hg⟩
  have hr : ∀ g' : G, (Quotient.mk (QuotientGroup.rightRel H) g').out ∈
      {o | g' * o⁻¹ ∈ H} := fun g' => by
    have : QuotientGroup.rightRel H (Quotient.mk (QuotientGroup.rightRel H) g').out g' :=
      Quotient.exact (Quotient.out_eq _)
    rwa [QuotientGroup.rightRel_apply] at this
  refine Finset.sum_lt_sum (fun q _ => h _) ⟨Quotient.mk _ g, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hpos g ((Nat.zero_le _).trans_lt hg)
    have h1 : (Quotient.mk _ ((k : G) * g) : Quotient (QuotientGroup.rightRel H)) ∈ F :=
      hk.elim (hF S₃ (by simp) _) (hF S₄ (by simp) _)
    convert h1 using 1
    refine Quotient.sound ?_
    change QuotientGroup.rightRel H _ _
    simp [QuotientGroup.rightRel_apply]
  · rwa [ncard_coset_eq H _ (hr g), ncard_coset_eq H _ (hr g), ncard_coset_eq H _ (hr g),
      ncard_coset_eq H _ (hr g)]

/-! ### Modifying a section on a set -/

private lemma smul_ne_iff {x₀ : V} {h : G} (hh : h ∈ stabilizer G x₀) (v : V) :
    h • v ≠ x₀ ↔ v ≠ x₀ := by
  refine not_congr ⟨fun hv => ?_, fun hv => hv ▸ hh⟩
  rw [← inv_smul_smul h v, hv]
  exact inv_mem hh

/-- If the translates of `B` under the stabiliser of `x₀` are disjoint, at most one element of the
stabiliser moves a given point into `B`. -/
private lemma smul_mem_iff_eq {x₀ : V} {B : Set V}
    (hB : ∀ h ∈ stabilizer G x₀, h ≠ 1 → ∀ v ∈ B, h • v ∉ B) (p : V) :
    (∀ h : stabilizer G x₀, (h : G) • p ∉ B) ∨
      ∃ k : stabilizer G x₀, ∀ h : stabilizer G x₀, (h : G) • p ∈ B ↔ h = k := by
  by_cases hp : ∃ k : stabilizer G x₀, (k : G) • p ∈ B
  · obtain ⟨k, hk⟩ := hp
    refine Or.inr ⟨k, fun h => ⟨fun hh => ?_, fun hh => hh ▸ hk⟩⟩
    by_contra hne
    refine hB (h * k⁻¹) (mul_mem h.2 (inv_mem k.2)) (fun h1 => hne (Subtype.ext ?_)) _ hk ?_
    · exact mul_inv_eq_one.1 h1
    · rw [← mul_smul]
      simpa using hh
  · exact Or.inl (not_exists.1 hp)

open Classical in
/-- For a set `B` with disjoint translates under the stabiliser of `x₀`, the map obtained from `τ`
by giving it the value `1` on `B` and extending equivariantly to these translates. -/
private noncomputable def modify (x₀ : V) (τ : V → G) (B : Set V) (v : V) : G :=
  if h : ∃ k : stabilizer G x₀, (k : G) • v ∈ B then ((h.choose : G))⁻¹ else τ v

private lemma modify_of_iff {x₀ : V} {B : Set V} (τ : V → G) {v : V} {k : stabilizer G x₀}
    (hk : ∀ h : stabilizer G x₀, (h : G) • v ∈ B ↔ h = k) : modify x₀ τ B v = (k : G)⁻¹ := by
  have h : ∃ k : stabilizer G x₀, (k : G) • v ∈ B := ⟨k, (hk k).2 rfl⟩
  rw [modify, dite_eq_left h, (hk _).1 h.choose_spec]

private lemma modify_of_notMem {x₀ : V} {B : Set V} (τ : V → G) {v : V}
    (hv : ∀ k : stabilizer G x₀, (k : G) • v ∉ B) : modify x₀ τ B v = τ v := by
  rw [modify, dite_eq_right (not_exists.2 hv)]

private lemma IsSection.modify {x₀ : V} {τ : V → G} (hτ : IsSection x₀ τ) {B : Set V}
    (hB : ∀ h ∈ stabilizer G x₀, h ≠ 1 → ∀ v ∈ B, h • v ∉ B) :
    IsSection x₀ (modify x₀ τ B) := by
  refine ⟨fun v hv => ?_, fun h hh v hv => ?_⟩
  · rcases smul_mem_iff_eq hB v with h | ⟨k, hk⟩
    · rw [modify_of_notMem τ h]
      exact hτ.mem v hv
    · rw [modify_of_iff τ hk]
      exact inv_mem k.2
  · rcases smul_mem_iff_eq hB v with h' | ⟨k, hk⟩
    · rw [modify_of_notMem τ h', modify_of_notMem τ, hτ.smul h hh v hv]
      intro k
      rw [← mul_smul]
      exact h' (k * ⟨h, hh⟩)
    · rw [modify_of_iff τ hk, modify_of_iff τ (k := k * ⟨h, hh⟩⁻¹) fun l => ?_]
      · simp
      · rw [← mul_smul, eq_mul_inv_iff_mul_eq]
        exact hk (l * ⟨h, hh⟩)

/-- For a section, the elements `h` of the stabiliser of `x₀` such that `h • p` and `h • q` are
different from `x₀`, `h • p` has the value `1` and `h • q` has another value: only the inverse of
the value of `p` if `p` and `q` are different from `x₀` and have different values, and none
otherwise. -/
private lemma separators_coset {x₀ : V} {τ : V → G} (hτ : IsSection x₀ τ) (p q : V) :
    {h : stabilizer G x₀ | (h : G) • p ≠ x₀ ∧ (h : G) • q ≠ x₀ ∧ τ ((h : G) • p) = 1 ∧
      τ ((h : G) • q) ≠ 1} =
    {h : stabilizer G x₀ | p ≠ x₀ ∧ q ≠ x₀ ∧ τ p ≠ τ q ∧ (h : G) = (τ p)⁻¹} := by
  ext k
  simp only [Set.mem_ofPred_eq, smul_ne_iff k.2]
  refine and_congr_right fun hp => and_congr_right fun hq => ?_
  rw [hτ.smul _ k.2 _ hp, hτ.smul _ k.2 _ hq, mul_eq_one_iff_eq_inv, and_comm]
  refine and_congr_left fun hk => ?_
  rw [hk, ne_eq, inv_mul_eq_one]

private lemma finite_separators_coset {x₀ : V} (τ : V → G) (p q : V) :
    {h : stabilizer G x₀ | p ≠ x₀ ∧ q ≠ x₀ ∧ τ p ≠ τ q ∧ (h : G) = (τ p)⁻¹}.Finite :=
  Set.Subsingleton.finite fun _ h _ h' => Subtype.ext (h.2.2.2.trans h'.2.2.2.symm)

open Classical in
private lemma ncard_separators_coset {x₀ : V} {τ : V → G} (hτ : IsSection x₀ τ) (p q : V) :
    {h : stabilizer G x₀ | p ≠ x₀ ∧ q ≠ x₀ ∧ τ p ≠ τ q ∧ (h : G) = (τ p)⁻¹}.ncard =
      if p ≠ x₀ ∧ q ≠ x₀ ∧ τ p ≠ τ q then 1 else 0 := by
  split_ifs with h
  · refine Set.ncard_eq_one.2 ⟨⟨(τ p)⁻¹, inv_mem (hτ.mem p h.1)⟩, Set.ext fun k => ?_⟩
    simp [h.1, h.2.1, h.2.2, Subtype.ext_iff]
  · exact ncard_eq_zero_of_forall fun k hk => h ⟨hk.1, hk.2.1, hk.2.2.1⟩

private lemma ncard_not_iff_none {α : Type*} {P Q : α → Prop} (hP : ∀ a, ¬ P a) (hQ : ∀ a, ¬ Q a) :
    {a | ¬ (P a ↔ Q a)}.ncard = 0 :=
  ncard_eq_zero_of_forall fun a ha => ha (iff_of_false (hP a) (hQ a))

private lemma ncard_not_iff_left {α : Type*} {P Q : α → Prop} {k : α} (hP : ∀ a, P a ↔ a = k)
    (hQ : ∀ a, ¬ Q a) : {a | ¬ (P a ↔ Q a)}.ncard = 1 :=
  Set.ncard_eq_one.2 ⟨k, by ext a; simp [hP, hQ]⟩

private lemma ncard_not_iff_both {α : Type*} {P Q : α → Prop} {k k' : α} (hP : ∀ a, P a ↔ a = k)
    (hQ : ∀ a, Q a ↔ a = k') (hk : k ≠ k') : {a | ¬ (P a ↔ Q a)}.ncard = 2 := by
  refine Set.ncard_eq_two.2 ⟨k, k', hk, Set.ext fun a => ?_⟩
  simp only [Set.mem_ofPred_eq, hP, hQ, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h => by tauto, ?_⟩
  rintro (rfl | rfl)
  · simpa using hk
  · simpa using hk.symm

private lemma ncard_not_iff_comm {α : Type*} (P Q : α → Prop) :
    {a | ¬ (P a ↔ Q a)}.ncard = {a | ¬ (Q a ↔ P a)}.ncard := by
  simp only [iff_comm]

/-- Let `τ` be a section and `B` a set which does not contain `x₀`, and let `k` be the only element
of the stabiliser of `x₀` which moves `p` into `B`. An element of the stabiliser moves `p` to a
point of `B` with value `1` if and only if it is `k` and the value of `p` is `k⁻¹`. -/
private lemma smul_mem_sep_iff {x₀ : V} {τ : V → G} (hτ : IsSection x₀ τ) {B : Set V}
    (hx : x₀ ∉ B) {p : V} {k : stabilizer G x₀}
    (hk : ∀ h : stabilizer G x₀, (h : G) • p ∈ B ↔ h = k) (h : stabilizer G x₀) :
    (h : G) • p ∈ {v ∈ B | τ v = 1} ↔ h = k ∧ τ p = (k : G)⁻¹ := by
  have hp : p ≠ x₀ := (smul_ne_iff k.2 p).1 fun h1 => hx (h1 ▸ (hk k).2 rfl)
  simp only [Set.mem_ofPred_eq, hk]
  refine and_congr_right ?_
  rintro rfl
  rw [hτ.smul _ h.2 _ hp, mul_eq_one_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]

open Classical in
/-- The inequality of `pair_exchange` for the elements of one right coset of the stabiliser of `x₀`:
the first number on each side is the number of separating elements, the second one the size of a
boundary. -/
private lemma coset_exchange {x₀ : V} {τ : V → G} (hτ : IsSection x₀ τ) {B : Set V}
    (hB : ∀ h ∈ stabilizer G x₀, h ≠ 1 → ∀ v ∈ B, h • v ∉ B) (hx : x₀ ∉ B) (p q : V) :
    (if p ≠ x₀ ∧ q ≠ x₀ ∧ modify x₀ τ B p ≠ modify x₀ τ B q then 1 else 0) +
      {h : stabilizer G x₀ | ¬ ((h : G) • p ∈ {v ∈ B | τ v = 1} ↔
        (h : G) • q ∈ {v ∈ B | τ v = 1})}.ncard ≤
    (if p ≠ x₀ ∧ q ≠ x₀ ∧ τ p ≠ τ q then 1 else 0) +
      {h : stabilizer G x₀ | ¬ ((h : G) • p ∈ B ↔ (h : G) • q ∈ B)}.ncard := by
  have hP0 : ∀ {v : V}, (∀ h : stabilizer G x₀, (h : G) • v ∉ B) →
      ∀ h : stabilizer G x₀, (h : G) • v ∉ {v ∈ B | τ v = 1} := fun hv h hh => hv h hh.1
  -- a point in no translate of `B` against a point in a translate of `B`
  have key : ∀ {p q : V} {k : stabilizer G x₀},
      (∀ h : stabilizer G x₀, (h : G) • p ∈ B ↔ h = k) → (∀ h : stabilizer G x₀, (h : G) • q ∉ B) →
      (if p ≠ x₀ ∧ q ≠ x₀ ∧ (k : G)⁻¹ ≠ τ q then 1 else 0) +
        {h : stabilizer G x₀ | ¬ ((h : G) • p ∈ {v ∈ B | τ v = 1} ↔
          (h : G) • q ∈ {v ∈ B | τ v = 1})}.ncard ≤
      (if p ≠ x₀ ∧ q ≠ x₀ ∧ τ p ≠ τ q then 1 else 0) + 1 := by
    intro p q k hk hq
    by_cases h1 : τ p = (k : G)⁻¹
    · rw [ncard_not_iff_left (k := k) (fun h => by simp [smul_mem_sep_iff hτ hx hk, h1]) (hP0 hq),
        h1]
    · rw [ncard_not_iff_none (fun h => by simp [smul_mem_sep_iff hτ hx hk, h1]) (hP0 hq)]
      split_ifs <;> omega
  rcases smul_mem_iff_eq hB p with hp | ⟨k, hk⟩ <;> rcases smul_mem_iff_eq hB q with hq | ⟨l, hl⟩
  · rw [ncard_not_iff_none (hP0 hp) (hP0 hq), ncard_not_iff_none hp hq, modify_of_notMem τ hp,
      modify_of_notMem τ hq]
  · rw [ncard_not_iff_comm, ncard_not_iff_comm (fun h : stabilizer G x₀ => (h : G) • p ∈ B),
      ncard_not_iff_left hl hp, modify_of_notMem τ hp, modify_of_iff τ hl]
    simpa only [and_left_comm, ne_comm] using key hl hp
  · rw [ncard_not_iff_left hk hq, modify_of_iff τ hk, modify_of_notMem τ hq]
    exact key hk hq
  · have hpx : p ≠ x₀ := (smul_ne_iff k.2 p).1 fun h1 => hx (h1 ▸ (hk k).2 rfl)
    have hqx : q ≠ x₀ := (smul_ne_iff l.2 q).1 fun h1 => hx (h1 ▸ (hl l).2 rfl)
    simp only [modify_of_iff τ hk, modify_of_iff τ hl, hpx, hqx, smul_mem_sep_iff hτ hx hk,
      smul_mem_sep_iff hτ hx hl, ne_eq, not_false_eq_true, true_and, inv_inj, Subtype.coe_inj]
    have h1 : ∀ m : stabilizer G x₀, {h | h = m}.ncard = 1 := Set.ncard_singleton
    by_cases hkl : k = l
    · subst hkl
      by_cases hp : τ p = (k : G)⁻¹ <;> by_cases hq : τ q = (k : G)⁻¹ <;>
        simp [hp, hq, eq_comm (a := (k : G)⁻¹)]
    · rw [ncard_not_iff_both hk hl hkl]
      by_cases hp : τ p = (k : G)⁻¹ <;> by_cases hq : τ q = (l : G)⁻¹
      · simp [hp, hq, hkl, ncard_not_iff_both (fun _ => Iff.rfl) (fun _ => Iff.rfl) hkl]
      all_goals
        simp only [hp, hq, hkl, and_true, and_false, iff_false, false_iff, not_not,
          not_false_eq_true, ite_true, h1]
        split_ifs <;> simp

/-- Let `B` be a set which does not contain `x₀`, has disjoint translates under the stabiliser of
`x₀`, and has finite boundary for `u` and `v`, and let `τ` be a section with finitely many
separating elements of `u` and `v`. If `τ` is modified on `B`, the number of these elements stays
finite and grows by at most the size of the boundary of `B` minus the size of the boundary of the
part of `B` where `τ` is `1`, and by less if a translate of the pair joins `x₀` to a point of `B`
where `τ` is not `1`. -/
private lemma pair_exchange {x₀ : V} {τ : V → G} (hτ : IsSection x₀ τ) {B : Set V}
    (hB : ∀ h ∈ stabilizer G x₀, h ≠ 1 → ∀ v ∈ B, h • v ∉ B) (hx : x₀ ∉ B) (u v : V)
    (hs : (separators x₀ τ u v).Finite) (hb : (boundary (G := G) B u v).Finite) :
    (separators x₀ (modify x₀ τ B) u v).Finite ∧
    (boundary (G := G) {w ∈ B | τ w = 1} u v).Finite ∧
    (separators x₀ (modify x₀ τ B) u v).ncard + (boundary (G := G) {w ∈ B | τ w = 1} u v).ncard ≤
      (separators x₀ τ u v).ncard + (boundary (G := G) B u v).ncard ∧
    ((∃ g : G, (g • u = x₀ ∧ g • v ∈ B ∧ τ (g • v) ≠ 1) ∨
        (g • v = x₀ ∧ g • u ∈ B ∧ τ (g • u) ≠ 1)) →
      (separators x₀ (modify x₀ τ B) u v).ncard + (boundary (G := G) {w ∈ B | τ w = 1} u v).ncard <
      (separators x₀ τ u v).ncard + (boundary (G := G) B u v).ncard) := by
  classical
  have hτ' := hτ.modify hB
  have hfinB : ∀ p : V, {h : stabilizer G x₀ | (h : G) • p ∈ B}.Finite := by
    intro p
    rcases smul_mem_iff_eq hB p with hp | ⟨k, hk⟩
    · simp [hp]
    · simp [hk]
  -- the four sets on the coset of `g`
  have e1 : ∀ {σ : V → G}, IsSection x₀ σ → ∀ g : G,
      {h : stabilizer G x₀ | (h : G) * g ∈ separators x₀ σ u v} = {h : stabilizer G x₀ |
        g • u ≠ x₀ ∧ g • v ≠ x₀ ∧ σ (g • u) ≠ σ (g • v) ∧ (h : G) = (σ (g • u))⁻¹} := by
    intro σ hσ g
    rw [← separators_coset hσ]
    simp only [separators, Set.mem_ofPred_eq, mul_smul]
  have e2 : ∀ (S : Set V) (g : G), {h : stabilizer G x₀ | (h : G) * g ∈ boundary S u v} =
      {h : stabilizer G x₀ | ¬ ((h : G) • g • u ∈ S ↔ (h : G) • g • v ∈ S)} := by
    intro S g
    simp only [boundary, Set.mem_ofPred_eq, mul_smul]
  obtain ⟨h1, h2, h3, h4⟩ := ncard_add_le_of_coset (stabilizer G x₀)
    (S₁ := separators x₀ (modify x₀ τ B) u v) (S₂ := boundary {w ∈ B | τ w = 1} u v)
    (fun g => by rw [e1 hτ']; exact finite_separators_coset _ _ _)
    (fun g => by
      rw [e2]
      refine ((hfinB (g • u)).union (hfinB (g • v))).subset fun h hh => ?_
      by_contra hcon
      exact hh (iff_of_false (fun h' => hcon (Or.inl h'.1)) fun h' => hcon (Or.inr h'.1)))
    hs hb (fun g => by
      rw [e1 hτ', e1 hτ, e2, e2, ncard_separators_coset hτ', ncard_separators_coset hτ]
      exact coset_exchange hτ hB hx _ _)
  refine ⟨h1, h2, h3, fun ⟨g, hg⟩ => h4 ⟨g, ?_⟩⟩
  rw [e1 hτ', e1 hτ, e2, e2, ncard_separators_coset hτ', ncard_separators_coset hτ]
  -- the pair is moved to `x₀` and a point of `B` where the value is not `1`
  have key : ∀ {q : V}, q ∈ B → τ q ≠ 1 →
      {h : stabilizer G x₀ | ¬ ((h : G) • x₀ ∈ {w ∈ B | τ w = 1} ↔
        (h : G) • q ∈ {w ∈ B | τ w = 1})}.ncard <
      {h : stabilizer G x₀ | ¬ ((h : G) • x₀ ∈ B ↔ (h : G) • q ∈ B)}.ncard := by
    intro q hq hq1
    have hx' : ∀ h : stabilizer G x₀, (h : G) • x₀ ∉ B := fun h h' => hx (h.2 ▸ h')
    rcases smul_mem_iff_eq hB q with hq' | ⟨k, hk⟩
    · exact absurd (by simpa using hq) (hq' 1)
    · obtain rfl : 1 = k := (hk 1).1 (by simpa using hq)
      rw [ncard_not_iff_none (fun h h' => hx' h h'.1) fun h => by
          simp [smul_mem_sep_iff hτ hx hk, hq1], ncard_not_iff_comm, ncard_not_iff_left hk hx']
      exact one_pos
  rcases hg with ⟨hu, hv, hv1⟩ | ⟨hv, hu, hu1⟩
  · rw [hu]
    simpa using key hv hv1
  · rw [hv, ncard_not_iff_comm, ncard_not_iff_comm fun h : stabilizer G x₀ => (h : G) • g • u ∈ B]
    simpa using key hu hu1

/-! ### Boundaries -/

private lemma boundary_compl (B : Set V) (u v : V) : boundary (G := G) Bᶜ u v = boundary B u v := by
  ext a
  simp only [boundary, Set.mem_ofPred_eq, Set.mem_compl_iff]
  tauto

private lemma boundary_smul (g : G) (B : Set V) (u v : V) :
    boundary (G := G) (g • B) u v = (fun a => g * a) '' boundary B u v := by
  ext a
  simp only [boundary, Set.mem_ofPred_eq, Set.mem_image, Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro h
    exact ⟨g⁻¹ * a, by simpa [mul_smul] using h, by simp⟩
  · rintro ⟨b, hb, rfl⟩
    simpa [mul_smul] using hb

private lemma ncard_boundary_smul (g : G) (B : Set V) (u v : V) :
    (boundary (G := G) (g • B) u v).ncard = (boundary (G := G) B u v).ncard := by
  rw [boundary_smul]
  exact Set.ncard_image_of_injective _ (mul_right_injective g)

private lemma finite_boundary_smul (g : G) {B : Set V} {u v : V}
    (h : (boundary (G := G) B u v).Finite) :
    (boundary (G := G) (g • B) u v).Finite := by
  rw [boundary_smul]
  exact h.image _

private lemma ncard_add_le_of_pointwise {α : Type*} {S₁ S₂ S₃ S₄ : Set α} (h₃ : S₃.Finite)
    (h₄ : S₄.Finite) (h12 : S₁ ∩ S₂ ⊆ S₃ ∩ S₄) (hu : S₁ ∪ S₂ ⊆ S₃ ∪ S₄) :
    S₁.Finite ∧ S₂.Finite ∧ S₁.ncard + S₂.ncard ≤ S₃.ncard + S₄.ncard ∧
      ((∃ a, a ∈ S₃ ∧ a ∈ S₄ ∧ a ∉ S₁ ∧ a ∉ S₂) →
        S₁.ncard + S₂.ncard < S₃.ncard + S₄.ncard) := by
  have hf := h₃.union h₄
  have h₁ : S₁.Finite := hf.subset fun a ha => hu (Or.inl ha)
  have h₂ : S₂.Finite := hf.subset fun a ha => hu (Or.inr ha)
  have e1 := Set.ncard_union_add_ncard_inter S₁ S₂ h₁ h₂
  have e2 := Set.ncard_union_add_ncard_inter S₃ S₄ h₃ h₄
  have l1 := Set.ncard_le_ncard hu hf
  have l2 := Set.ncard_le_ncard h12 (h₃.inter_of_left _)
  refine ⟨h₁, h₂, by omega, ?_⟩
  rintro ⟨a, ha3, ha4, ha1, ha2⟩
  have l3 : (S₁ ∪ S₂).ncard < (S₃ ∪ S₄).ncard :=
    Set.ncard_lt_ncard ⟨hu, fun h => by rcases h (Or.inl ha3) with h | h <;> contradiction⟩ hf
  omega

private lemma boundary_inter_union {A B : Set V} {u v : V} (hA : (boundary (G := G) A u v).Finite)
    (hB : (boundary (G := G) B u v).Finite) :
    (boundary (G := G) (A ∩ B) u v).Finite ∧ (boundary (G := G) (A ∪ B) u v).Finite ∧
      (boundary (G := G) (A ∩ B) u v).ncard + (boundary (G := G) (A ∪ B) u v).ncard ≤
        (boundary (G := G) A u v).ncard + (boundary (G := G) B u v).ncard := by
  obtain ⟨h1, h2, h3, -⟩ := ncard_add_le_of_pointwise (S₁ := boundary (G := G) (A ∩ B) u v)
    (S₂ := boundary (G := G) (A ∪ B) u v) hA hB
    (by intro a; simp only [boundary, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]; tauto)
    (by intro a; simp only [boundary, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]; tauto)
  exact ⟨h1, h2, h3⟩

private lemma boundary_diff_diff {A B : Set V} {u v : V} (hA : (boundary (G := G) A u v).Finite)
    (hB : (boundary (G := G) B u v).Finite) :
    (boundary (G := G) (A \ B) u v).Finite ∧ (boundary (G := G) (B \ A) u v).Finite ∧
      (boundary (G := G) (A \ B) u v).ncard + (boundary (G := G) (B \ A) u v).ncard ≤
        (boundary (G := G) A u v).ncard + (boundary (G := G) B u v).ncard ∧
      ((∃ g : G, (g • u ∈ A ∩ B ∧ g • v ∉ A ∪ B) ∨ (g • v ∈ A ∩ B ∧ g • u ∉ A ∪ B)) →
        (boundary (G := G) (A \ B) u v).ncard + (boundary (G := G) (B \ A) u v).ncard <
        (boundary (G := G) A u v).ncard + (boundary (G := G) B u v).ncard) := by
  obtain ⟨h1, h2, h3, h4⟩ := ncard_add_le_of_pointwise (S₁ := boundary (G := G) (A \ B) u v)
    (S₂ := boundary (G := G) (B \ A) u v) hA hB
    (by intro a; simp only [boundary, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto)
    (by intro a; simp only [boundary, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto)
  refine ⟨h1, h2, h3, fun ⟨g, hg⟩ => h4 ⟨g, ?_⟩⟩
  simp only [boundary, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq] at hg ⊢
  tauto

/-! ### Minimal cuts -/

/-- The weighted size of the boundary of `B`. -/
private noncomputable def cutCost (G : Type*) [Group G] {V : Type*} [MulAction G V]
    (T : Finset (V × V)) (m : V × V → ℕ) (B : Set V) : ℕ :=
  ∑ t ∈ T, m t * (boundary (G := G) B t.1 t.2).ncard

/-- **Cost of a section.** For a finite set $T$ of pairs of elements of $V$ with weights $m$, the
cost of a map $\tau : V \to G$ is the sum over the pairs $(u, v)$ in $T$ of $m(u, v)$ times the
number of separating elements of $u$ and $v$ (which counts as $0$ if there are infinitely many). -/
@[expose] public noncomputable def sectionCost (T : Finset (V × V)) (m : V × V → ℕ) (x₀ : V)
    (τ : V → G) : ℕ :=
  ∑ t ∈ T, m t * (separators x₀ τ t.1 t.2).ncard

/-- `B` contains `F`, does not contain `x`, and has finite boundary for the pairs in `T`. -/
private structure IsCut (G : Type*) [Group G] {V : Type*} [MulAction G V]
    (T : Finset (V × V)) (x : V) (F : Set V) (B : Set V) : Prop where
  notMem : x ∉ B
  sub : F ⊆ B
  fin : ∀ t ∈ T, (boundary (G := G) B t.1 t.2).Finite

/-- `u` and `v` are, in one of the two orders, a translate of a pair in `T`. -/
private def Link (G : Type*) [Group G] {V : Type*} [MulAction G V] (T : Finset (V × V))
    (u v : V) : Prop :=
  ∃ t ∈ T, ∃ g : G, (g • t.1 = u ∧ g • t.2 = v) ∨ (g • t.2 = u ∧ g • t.1 = v)

private lemma Link.smul {T : Finset (V × V)} {u v : V} (h : Link G T u v) (g : G) :
    Link G T (g • u) (g • v) := by
  obtain ⟨t, ht, k, hk⟩ := h
  refine ⟨t, ht, g * k, ?_⟩
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨mul_smul _ _ _, mul_smul _ _ _⟩
  · exact Or.inr ⟨mul_smul _ _ _, mul_smul _ _ _⟩

private lemma Link.symm {T : Finset (V × V)} {u v : V} (h : Link G T u v) : Link G T v u := by
  obtain ⟨t, ht, k, hk⟩ := h
  exact ⟨t, ht, k, by tauto⟩

section cost

variable {T : Finset (V × V)} {m : V × V → ℕ}

private lemma cutCost_compl (B : Set V) : cutCost G T m Bᶜ = cutCost G T m B := by
  simp only [cutCost, boundary_compl]

private lemma cutCost_smul (g : G) (B : Set V) : cutCost G T m (g • B) = cutCost G T m B := by
  simp only [cutCost, ncard_boundary_smul]

private lemma IsCut.smul {x : V} {F B : Set V} (h : IsCut G T x F B) (g : G) :
    IsCut G T (g • x) (g • F) (g • B) :=
  ⟨by simpa [Set.smul_mem_smul_set_iff] using h.notMem, Set.smul_set_mono h.sub,
    fun t ht => finite_boundary_smul g (h.fin t ht)⟩

private lemma cutCost_inter_union {A B : Set V}
    (hA : ∀ t ∈ T, (boundary (G := G) A t.1 t.2).Finite)
    (hB : ∀ t ∈ T, (boundary (G := G) B t.1 t.2).Finite) :
    cutCost G T m (A ∩ B) + cutCost G T m (A ∪ B) ≤ cutCost G T m A + cutCost G T m B := by
  simp only [cutCost, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun t ht =>
    Nat.mul_le_mul_left _ (boundary_inter_union (hA t ht) (hB t ht)).2.2

private lemma cutCost_diff_diff {A B : Set V}
    (hA : ∀ t ∈ T, (boundary (G := G) A t.1 t.2).Finite)
    (hB : ∀ t ∈ T, (boundary (G := G) B t.1 t.2).Finite) :
    cutCost G T m (A \ B) + cutCost G T m (B \ A) ≤ cutCost G T m A + cutCost G T m B := by
  simp only [cutCost, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun t ht =>
    Nat.mul_le_mul_left _ (boundary_diff_diff (hA t ht) (hB t ht)).2.2.1

private lemma cutCost_diff_diff_lt (hm : ∀ t ∈ T, 0 < m t) {A B : Set V}
    (hA : ∀ t ∈ T, (boundary (G := G) A t.1 t.2).Finite)
    (hB : ∀ t ∈ T, (boundary (G := G) B t.1 t.2).Finite) {u v : V} (huv : Link G T u v)
    (hu : u ∈ A ∩ B) (hv : v ∉ A ∪ B) :
    cutCost G T m (A \ B) + cutCost G T m (B \ A) < cutCost G T m A + cutCost G T m B := by
  simp only [cutCost, ← Finset.sum_add_distrib, ← mul_add]
  obtain ⟨t, ht, g, hg⟩ := huv
  refine Finset.sum_lt_sum (fun t ht =>
    Nat.mul_le_mul_left _ (boundary_diff_diff (hA t ht) (hB t ht)).2.2.1) ⟨t, ht, ?_⟩
  refine Nat.mul_lt_mul_of_pos_left
    ((boundary_diff_diff (hA t ht) (hB t ht)).2.2.2 ⟨g, ?_⟩) (hm t ht)
  rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1 ▸ hu, h2 ▸ hv⟩
  · exact Or.inr ⟨h1 ▸ hu, h2 ▸ hv⟩

/-- Let a nonempty family of sets be directed downwards by inclusion. Finitely many elements of the
boundaries of its intersection for given pairs lie in the boundaries of one of its members for the
same pairs. -/
private lemma exists_mem_boundary_sInter {F : Set (Set V)} (hne : F.Nonempty)
    (hdir : ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ⊆ A ∩ B) (E : Finset (G × (V × V)))
    (hE : ∀ e ∈ E, e.1 ∈ boundary (G := G) (⋂₀ F) e.2.1 e.2.2) :
    ∃ C ∈ F, ∀ e ∈ E, e.1 ∈ boundary (G := G) C e.2.1 e.2.2 := by
  classical
  have step : ∀ e : G × (V × V), e.1 ∈ boundary (G := G) (⋂₀ F) e.2.1 e.2.2 →
      ∃ C ∈ F, ∀ D ∈ F, D ⊆ C → e.1 ∈ boundary (G := G) D e.2.1 e.2.2 := by
    intro e he
    simp only [boundary, Set.mem_ofPred_eq] at he ⊢
    by_cases h1 : e.1 • e.2.1 ∈ ⋂₀ F
    · have h2 : e.1 • e.2.2 ∉ ⋂₀ F := by tauto
      simp only [Set.mem_sInter, not_forall] at h2
      obtain ⟨C, hC, hCn⟩ := h2
      refine ⟨C, hC, fun D hD hDC hh => hCn (hDC (hh.1 (h1 D hD)))⟩
    · have h2 : e.1 • e.2.2 ∈ ⋂₀ F := by tauto
      simp only [Set.mem_sInter, not_forall] at h1
      obtain ⟨C, hC, hCn⟩ := h1
      refine ⟨C, hC, fun D hD hDC hh => hCn (hDC (hh.2 (h2 D hD)))⟩
  have main : ∃ C ∈ F, ∀ D ∈ F, D ⊆ C → ∀ e ∈ E, e.1 ∈ boundary (G := G) D e.2.1 e.2.2 := by
    induction E using Finset.induction_on with
    | empty => obtain ⟨C, hC⟩ := hne; exact ⟨C, hC, by simp⟩
    | insert e E heE ih =>
      obtain ⟨C, hC, hCE⟩ := ih fun e' he' => hE e' (Finset.mem_insert_of_mem he')
      obtain ⟨C', hC', hCe⟩ := step e (hE e (Finset.mem_insert_self _ _))
      obtain ⟨D, hD, hDC⟩ := hdir C hC C' hC'
      refine ⟨D, hD, fun D' hD' hD'D e' he' => ?_⟩
      rcases Finset.mem_insert.1 he' with rfl | he'
      · exact hCe D' hD' (hD'D.trans (hDC.trans Set.inter_subset_right))
      · exact hCE D' hD' (hD'D.trans (hDC.trans Set.inter_subset_left)) e' he'
  obtain ⟨C, hC, h⟩ := main
  exact ⟨C, hC, h C hC subset_rfl⟩

/-- Let the weights be positive, and let the members of a nonempty family directed downwards by
inclusion have finite boundaries for all pairs in `T` and weighted boundary sizes at most `N`. Then
the intersection of the family also has finite boundaries for these pairs and weighted boundary size
at most `N`. -/
private lemma cutCost_sInter_le (hm : ∀ t ∈ T, 0 < m t) {F : Set (Set V)} (hne : F.Nonempty)
    (hdir : ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ⊆ A ∩ B)
    (hfin : ∀ A ∈ F, ∀ t ∈ T, (boundary (G := G) A t.1 t.2).Finite) {N : ℕ}
    (hN : ∀ A ∈ F, cutCost G T m A ≤ N) :
    (∀ t ∈ T, (boundary (G := G) (⋂₀ F) t.1 t.2).Finite) ∧ cutCost G T m (⋂₀ F) ≤ N := by
  classical
  have hf : ∀ t ∈ T, (boundary (G := G) (⋂₀ F) t.1 t.2).Finite := by
    intro t ht
    by_contra hinf
    obtain ⟨E, hE, hEc⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    obtain ⟨C, hC, hCE⟩ := exists_mem_boundary_sInter (G := G) hne hdir (E.image fun a => (a, t))
      (by
        intro e he
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
        exact hE ha)
    have h1 : N + 1 ≤ (boundary (G := G) C t.1 t.2).ncard := by
      rw [← hEc, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun a ha => hCE (a, t) (Finset.mem_image_of_mem _ ha))
        (hfin C hC t ht)
    have h2 : m t * (boundary (G := G) C t.1 t.2).ncard ≤ cutCost G T m C :=
      Finset.single_le_sum (f := fun t => m t * (boundary (G := G) C t.1 t.2).ncard)
        (fun _ _ => Nat.zero_le _) ht
    have h3 := hN C hC
    have h4 := h1.trans ((Nat.le_mul_of_pos_left _ (hm t ht)).trans (h2.trans h3))
    omega
  refine ⟨hf, ?_⟩
  let E : Finset (G × (V × V)) := T.biUnion fun t =>
    if h : (boundary (G := G) (⋂₀ F) t.1 t.2).Finite then h.toFinset.image fun a => (a, t) else ∅
  obtain ⟨C, hC, hCE⟩ := exists_mem_boundary_sInter (G := G) hne hdir E (by
    intro e he
    obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.1 he
    rw [dite_eq_left (hf t ht)] at he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
    simpa using ha)
  refine le_trans (Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ ?_) (hN C hC)
  refine Set.ncard_le_ncard (fun a ha => hCE (a, t) ?_) (hfin C hC t ht)
  refine Finset.mem_biUnion.2 ⟨t, ht, ?_⟩
  rw [dite_eq_left (hf t ht)]
  exact Finset.mem_image_of_mem _ (by simpa using ha)

end cost

section core

variable {T : Finset (V × V)} {m : V × V → ℕ} {x₀ z y : V}

private lemma IsCut.inter {F A B : Set V} (hA : IsCut G T x₀ F A) (hB : IsCut G T x₀ F B) :
    IsCut G T x₀ F (A ∩ B) :=
  ⟨fun h => hA.notMem h.1, Set.subset_inter hA.sub hB.sub,
    fun t ht => (boundary_inter_union (hA.fin t ht) (hB.fin t ht)).1⟩

private lemma IsCut.union {F A B : Set V} (hA : IsCut G T x₀ F A) (hB : IsCut G T x₀ F B) :
    IsCut G T x₀ F (A ∪ B) :=
  ⟨fun h => h.elim hA.notMem hB.notMem, hA.sub.trans Set.subset_union_left,
    fun t ht => (boundary_inter_union (hA.fin t ht) (hB.fin t ht)).2.1⟩

private lemma IsCut.mono {F F' A : Set V} (hA : IsCut G T x₀ F A) (h : F' ⊆ F) :
    IsCut G T x₀ F' A :=
  ⟨hA.notMem, h.trans hA.sub, hA.fin⟩

private lemma IsCut.smul' {F B : Set V} (h : IsCut G T x₀ F B) {g : G} (hg : g ∈ stabilizer G x₀)
    {F' : Set V} (hF : F' ⊆ g • B) : IsCut G T x₀ F' (g • B) := by
  have := h.smul g
  rw [mem_stabilizer_iff.1 hg] at this
  exact ⟨this.notMem, hF, this.fin⟩

/-- Let the weights be positive. If there is a cut of least cost separating `x₀` from `z`, there is
a largest one. -/
private lemma exists_largest (hm : ∀ t ∈ T, 0 < m t) {N : ℕ} {B : Set V}
    (hB : IsCut G T x₀ {z} B) (hBN : cutCost G T m B ≤ N)
    (hN : ∀ B', IsCut G T x₀ {z} B' → N ≤ cutCost G T m B') :
    ∃ B₁, IsCut G T x₀ {z} B₁ ∧ cutCost G T m B₁ ≤ N ∧
      ∀ A, IsCut G T x₀ {z} A → cutCost G T m A ≤ N → A ⊆ B₁ := by
  let F : Set (Set V) := {C | IsCut G T x₀ {z} Cᶜ ∧ cutCost G T m C ≤ N}
  have hne : F.Nonempty := ⟨Bᶜ, by simpa using hB, by rwa [cutCost_compl]⟩
  have hdir : ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ⊆ A ∩ B := by
    rintro A ⟨hA, hA'⟩ C ⟨hC, hC'⟩
    refine ⟨A ∩ C, ⟨?_, ?_⟩, subset_rfl⟩
    · rw [Set.compl_inter]; exact hA.union hC
    · have h1 := cutCost_inter_union (m := m) hA.fin hC.fin
      have h2 := hN _ (hA.inter hC)
      rw [cutCost_compl, cutCost_compl, ← Set.compl_inter, cutCost_compl] at h1
      omega
  have hfin : ∀ A ∈ F, ∀ t ∈ T, (boundary (G := G) A t.1 t.2).Finite := by
    rintro A ⟨hA, -⟩ t ht
    rw [← boundary_compl]
    exact hA.fin t ht
  obtain ⟨h1, h2⟩ := cutCost_sInter_le hm hne hdir hfin (N := N) fun A hA => hA.2
  refine ⟨(⋂₀ F)ᶜ, ⟨?_, ?_, ?_⟩, by rwa [cutCost_compl], ?_⟩
  · intro hx
    apply hx
    intro A hA
    by_contra hxA
    exact hA.1.notMem hxA
  · rw [Set.singleton_subset_iff]
    intro hz
    have := hz Bᶜ (by exact ⟨by simpa using hB, by rwa [cutCost_compl]⟩)
    exact this (hB.sub rfl)
  · intro t ht
    rw [boundary_compl]
    exact h1 t ht
  · intro A hA hAN
    rw [Set.subset_compl_comm]
    exact Set.sInter_subset_of_mem ⟨by simpa using hA, by rwa [cutCost_compl]⟩

private lemma boundary_nonempty_of_link (hz : Link G T x₀ z) {B : Set V} (hx : x₀ ∉ B)
    (hzB : z ∈ B) :
    ∃ t ∈ T, (boundary (G := G) B t.1 t.2).Nonempty := by
  obtain ⟨t, ht, g, hg⟩ := hz
  refine ⟨t, ht, g, ?_⟩
  rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [boundary, h1, h2, hx, hzB]
  · simp [boundary, h1, h2, hx, hzB]

/-- Let the stabiliser of `x₀` be torsion-free and let `z` be linked to `x₀`. Nontrivial elements of
this stabiliser move the largest cut of least cost separating `x₀` from `z` to a set which does not
contain `z`. -/
private lemma notMem_smul_largest (hH : ∀ h ∈ stabilizer G x₀, h ≠ 1 → ¬ IsOfFinOrder h)
    {N : ℕ} {B : Set V} (hz : Link G T x₀ z) (hB : IsCut G T x₀ {z} B)
    (hBN : cutCost G T m B ≤ N)
    (hmax : ∀ A, IsCut G T x₀ {z} A → cutCost G T m A ≤ N → A ⊆ B)
    {h : G} (hh : h ∈ stabilizer G x₀) (h1 : h ≠ 1) : z ∉ h • B := by
  intro hzh
  have hzB : z ∈ B := hB.sub rfl
  have e1 : h • B ⊆ B := hmax _ (hB.smul' hh (by simpa using hzh)) (by rwa [cutCost_smul])
  have hz' : z ∈ h⁻¹ • B := by
    rw [Set.mem_inv_smul_set_iff]
    exact e1 (Set.smul_mem_smul_set hzB)
  have e2 : h⁻¹ • B ⊆ B := hmax _ (hB.smul' (inv_mem hh) (by simpa using hz'))
    (by rwa [cutCost_smul])
  have e3 : h • B = B := by
    refine e1.antisymm ?_
    rwa [Set.subset_smul_set_iff]
  obtain ⟨t, ht, a, ha⟩ := boundary_nonempty_of_link hz hB.notMem hzB
  have hinv : ∀ n : ℕ, h ^ n * a ∈ boundary (G := G) B t.1 t.2 := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have : boundary (G := G) (h • B) t.1 t.2 = boundary B t.1 t.2 := by rw [e3]
      rw [boundary_smul] at this
      rw [← this]
      exact ⟨_, ih, rfl⟩
  have hinj : Function.Injective fun n : ℕ => h ^ n * a := by
    intro n k hnk
    have := mul_right_cancel hnk
    exact injective_pow_iff_not_isOfFinOrder.2 (hH h hh h1) this
  exact Set.infinite_of_injective_forall_mem hinj hinv (hB.fin t ht)

/-- The difference of a cut and a translate which does not contain `z` is again a cut. -/
private lemma IsCut.diff_smul {S : Set V} (hS : IsCut G T x₀ {z} S) {h : G} (hzS : z ∉ h • S) :
    IsCut G T x₀ {z} (S \ h • S) :=
  ⟨fun hx => hS.notMem hx.1, Set.singleton_subset_iff.2 ⟨hS.sub rfl, hzS⟩, fun t ht =>
    (boundary_diff_diff (hS.fin t ht) (finite_boundary_smul h (hS.fin t ht))).1⟩

/-- Let the weights be positive and the stabiliser of `x₀` torsion-free, and let `z` and `y` be
linked to `x₀`. If a cut of least cost separating `x₀` from `z` contains `y`, there is one which
contains `y` and whose translates under the stabiliser of `x₀` are disjoint. -/
private lemma exists_disjoint_cut (hH : ∀ h ∈ stabilizer G x₀, h ≠ 1 → ¬ IsOfFinOrder h)
    (hm : ∀ t ∈ T, 0 < m t) {N : ℕ} {B : Set V} (hz : Link G T x₀ z) (hy : Link G T x₀ y)
    (hB : IsCut G T x₀ {z} B) (hBN : cutCost G T m B ≤ N)
    (hN : ∀ B', IsCut G T x₀ {z} B' → N ≤ cutCost G T m B') (hyB : y ∈ B) :
    ∃ S, IsCut G T x₀ {z, y} S ∧ cutCost G T m S ≤ N ∧
      ∀ h ∈ stabilizer G x₀, h ≠ 1 → ∀ v ∈ S, h • v ∉ S := by
  obtain ⟨B₁, hB₁, hB₁N, hmax⟩ := exists_largest hm hB hBN hN
  have hBB₁ : B ⊆ B₁ := hmax B hB hBN
  have hzn : ∀ S ⊆ B₁, ∀ h ∈ stabilizer G x₀, h ≠ 1 → z ∉ h • S := fun S hSB h hh h1 hzS =>
    notMem_smul_largest hH hz hB₁ hB₁N hmax hh h1 (Set.smul_set_mono hSB hzS)
  -- the difference of a cut inside `B₁` and a translate is not cheaper
  have hdiff : ∀ S, IsCut G T x₀ {z} S → S ⊆ B₁ → ∀ h ∈ stabilizer G x₀, h ≠ 1 →
      N ≤ cutCost G T m (h • S \ S) := by
    intro S hS hSB h hh h1
    have := hN _ (hS.diff_smul (hzn S hSB h⁻¹ (inv_mem hh) (inv_ne_one.2 h1)))
    rwa [← cutCost_smul h, Set.smul_set_sdiff, smul_inv_smul] at this
  have hyn : ∀ h ∈ stabilizer G x₀, h ≠ 1 → y ∉ h • B₁ := by
    intro h hh h1 hyh
    have h2 := hN _ (hB₁.diff_smul (hzn B₁ subset_rfl h hh h1))
    have h3 := hdiff B₁ hB₁ subset_rfl h hh h1
    have hx : x₀ ∉ B₁ ∪ h • B₁ := fun hx => hx.elim hB₁.notMem
      (hB₁.smul' hh (F' := ∅) (Set.empty_subset _)).notMem
    have h5 := cutCost_diff_diff_lt (G := G) hm hB₁.fin
      (fun t ht => finite_boundary_smul h (hB₁.fin t ht)) hy.symm ⟨hBB₁ hyB, hyh⟩ hx
    rw [cutCost_smul] at h5
    omega
  -- the smallest cut of least cost containing `z` and `y`
  let F : Set (Set V) := {S | IsCut G T x₀ {z, y} S ∧ cutCost G T m S ≤ N}
  have hsub : ({z} : Set V) ⊆ {z, y} := by simp
  have hB₁F : B₁ ∈ F := by
    refine ⟨⟨hB₁.notMem, ?_, hB₁.fin⟩, hB₁N⟩
    rintro v (rfl | rfl)
    · exact hB₁.sub rfl
    · exact hBB₁ hyB
  have hdir : ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ⊆ A ∩ B := by
    rintro A ⟨hA, hA'⟩ C ⟨hC, hC'⟩
    refine ⟨A ∩ C, ⟨hA.inter hC, ?_⟩, subset_rfl⟩
    have h1 := cutCost_inter_union (G := G) (m := m) hA.fin hC.fin
    have h2 := hN _ ((hA.union hC).mono hsub)
    omega
  obtain ⟨h1, h2⟩ := cutCost_sInter_le hm ⟨B₁, hB₁F⟩ hdir (fun A hA => hA.1.fin) (N := N)
    fun A hA => hA.2
  have hSB : ⋂₀ F ⊆ B₁ := Set.sInter_subset_of_mem hB₁F
  have hS : IsCut G T x₀ {z, y} (⋂₀ F) :=
    ⟨fun hx => hB₁.notMem (hSB hx), Set.subset_sInter fun A hA => hA.1.sub, h1⟩
  refine ⟨⋂₀ F, hS, h2, fun h hh hne v hv hhv => ?_⟩
  have h3 := (hS.mono hsub).diff_smul (hzn _ hSB h hh hne)
  have h4 := hdiff _ (hS.mono hsub) hSB h hh hne
  have h5 := cutCost_diff_diff (G := G) (m := m) hS.fin
    (fun t ht => finite_boundary_smul h (hS.fin t ht))
  rw [cutCost_smul] at h5
  have h6 : (⋂₀ F) \ h • (⋂₀ F) ∈ F := by
    refine ⟨⟨h3.notMem, ?_, h3.fin⟩, by omega⟩
    rintro w (rfl | rfl)
    · exact h3.sub rfl
    · exact ⟨hS.sub (by simp), fun hw => hyn h hh hne (Set.smul_set_mono hSB hw)⟩
  exact (Set.sInter_subset_of_mem h6 hhv).2 (Set.smul_mem_smul_set hv)

/-- Let the weights be positive and the stabiliser of `x₀` torsion-free, and let `τ` be a section
with finitely many separating elements for the pairs in `T` and least cost among the sections with
this property. Let `z` and `y` be linked to `x₀`, and let a cut of least cost separating `x₀` from
`z` contain `y`. If `τ` is `1` at `z`, it is `1` at `y`. -/
private lemma eq_one_of_minimal (hH : ∀ h ∈ stabilizer G x₀, h ≠ 1 → ¬ IsOfFinOrder h)
    (hm : ∀ t ∈ T, 0 < m t) {τ : V → G} (hτ : IsSection x₀ τ)
    (hfin : ∀ t ∈ T, (separators x₀ τ t.1 t.2).Finite)
    (hmin : ∀ τ', IsSection x₀ τ' → (∀ t ∈ T, (separators x₀ τ' t.1 t.2).Finite) →
      sectionCost (G := G) T m x₀ τ ≤ sectionCost (G := G) T m x₀ τ')
    {B : Set V} (hz : Link G T x₀ z) (hy : Link G T x₀ y) (hB : IsCut G T x₀ {z} B)
    (hBmin : ∀ B', IsCut G T x₀ {z} B' → cutCost G T m B ≤ cutCost G T m B') (hyB : y ∈ B)
    (hz1 : τ z = 1) : τ y = 1 := by
  obtain ⟨S, hS, hSN, hSd⟩ := exists_disjoint_cut hH hm hz hy hB le_rfl hBmin hyB
  by_contra hy1
  have hex := fun t (ht : t ∈ T) => pair_exchange hτ hSd hS.notMem t.1 t.2 (hfin t ht) (hS.fin t ht)
  have hP : IsCut G T x₀ {z} {w ∈ S | τ w = 1} := by
    refine ⟨fun h => hS.notMem h.1, ?_, fun t ht => (hex t ht).2.1⟩
    rw [Set.singleton_subset_iff]
    exact ⟨hS.sub (by simp), hz1⟩
  have h1 := hBmin _ hP
  have h2 := hmin _ (hτ.modify hSd) fun t ht => (hex t ht).1
  have h3 : sectionCost (G := G) T m x₀ (modify x₀ τ S) + cutCost G T m {w ∈ S | τ w = 1} <
      sectionCost (G := G) T m x₀ τ + cutCost G T m S := by
    simp only [sectionCost, cutCost, ← Finset.sum_add_distrib, ← mul_add]
    obtain ⟨t, ht, g, hg⟩ := hy
    refine Finset.sum_lt_sum (fun t ht => Nat.mul_le_mul_left _ (hex t ht).2.2.1) ⟨t, ht, ?_⟩
    refine Nat.mul_lt_mul_of_pos_left ((hex t ht).2.2.2 ⟨g, ?_⟩) (hm t ht)
    have hyS : y ∈ S := hS.sub (by simp)
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2 ▸ hyS, h2 ▸ hy1⟩
    · exact Or.inr ⟨h1, h2 ▸ hyS, h2 ▸ hy1⟩
  omega

end core

/-- **Normalising a separating element.** Let $\tau$ be a section and let $a \in G$ be such that
$a u$ and $a v$ are different from $x_0$ and $\tau(a u) \ne \tau(a v)$. Then $\tau(a u)^{-1} a$ is
a separating element of $u$ and $v$. -/
public lemma inv_mul_mem_separators {x₀ : V} {τ : V → G} (hτ : IsSection x₀ τ) {u v : V} {a : G}
    (hu : a • u ≠ x₀) (hv : a • v ≠ x₀) (h : τ (a • u) ≠ τ (a • v)) :
    (τ (a • u))⁻¹ * a ∈ separators x₀ τ u v := by
  have hh := inv_mem (hτ.mem _ hu)
  simp only [separators, Set.mem_ofPred_eq, mul_smul]
  rw [smul_ne_iff hh, smul_ne_iff hh, hτ.smul _ hh _ hu, hτ.smul _ hh _ hv]
  refine ⟨hu, hv, by simp, ?_⟩
  rwa [ne_eq, inv_mul_eq_one]

private lemma finite_boundary_fibre {x₀ : V} {τ : V → G} (hτ : IsSection x₀ τ) (k : G) {u v : V}
    (h : (separators x₀ τ u v).Finite) :
    (boundary (G := G) {w | w ≠ x₀ ∧ τ w = k} u v).Finite := by
  -- the elements moving a given vertex to `x₀` and another one into the fibre
  have aux : ∀ p q : V, {a : G | a • p = x₀ ∧ a • q ≠ x₀ ∧ τ (a • q) = k}.Subsingleton := by
    rintro p q a ⟨ha1, ha2, ha3⟩ b ⟨hb1, hb2, hb3⟩
    have hab : b * a⁻¹ ∈ stabilizer G x₀ := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.2 ha1.symm, hb1]
    have h1 : τ (b • q) = (b * a⁻¹) * τ (a • q) := by
      rw [← hτ.smul _ hab _ ha2, ← mul_smul]; simp
    rw [hb3, ha3, right_eq_mul, mul_inv_eq_one] at h1
    exact h1.symm
  refine ((((aux u v).finite.union (aux v u).finite).union ((h.image fun a => k * a).union
    (h.image fun a => k * (τ (a • v))⁻¹ * a)))).subset ?_
  intro a ha
  simp only [boundary, Set.mem_ofPred_eq] at ha
  by_cases hu : a • u = x₀
  · left; left
    exact ⟨hu, by tauto⟩
  by_cases hv : a • v = x₀
  · left; right
    exact ⟨hv, by tauto⟩
  right
  have hne : τ (a • u) ≠ τ (a • v) := by
    intro he
    rw [he] at ha
    tauto
  have hmem := inv_mul_mem_separators hτ hu hv hne
  by_cases huk : τ (a • u) = k
  · left
    exact ⟨_, hmem, by simp [huk]⟩
  · right
    have hvk : τ (a • v) = k := by tauto
    refine ⟨_, hmem, ?_⟩
    simp only [mul_smul]
    rw [hτ.smul _ (inv_mem (hτ.mem _ hu)) _ hv, hvk]
    group

/-- **Nestedness at a pair of translates.** For a map $\tau : V \to G$, an element $g \in G$ and
$y \in V$: $\tau(y) = \tau(g x_0)$ or $\tau(g^{-1} y) = \tau(g^{-1} x_0)$. -/
@[expose] public def NestedAt (x₀ : V) (τ : V → G) (g : G) (y : V) : Prop :=
  τ y = τ (g • x₀) ∨ τ (g⁻¹ • y) = τ (g⁻¹ • x₀)

section minimal

variable {T : Finset (V × V)} {m : V × V → ℕ} {x₀ z y : V}

/-- Let the weights be positive and the stabiliser of `x₀` torsion-free, and let `τ` be a section
with finitely many separating elements for the pairs in `T` and least cost among the sections with
this property. Let `z` and `y` be linked to `x₀` and different from it, and let a cut of least cost
separating `x₀` from `z` contain `y`. Then `τ` has the same value at `y` and at `z`. -/
private lemma eq_of_minimal (hH : ∀ h ∈ stabilizer G x₀, h ≠ 1 → ¬ IsOfFinOrder h)
    (hm : ∀ t ∈ T, 0 < m t) {τ : V → G} (hτ : IsSection x₀ τ)
    (hfin : ∀ t ∈ T, (separators x₀ τ t.1 t.2).Finite)
    (hmin : ∀ τ', IsSection x₀ τ' → (∀ t ∈ T, (separators x₀ τ' t.1 t.2).Finite) →
      sectionCost (G := G) T m x₀ τ ≤ sectionCost (G := G) T m x₀ τ')
    {B : Set V} (hz : Link G T x₀ z) (hy : Link G T x₀ y) (hB : IsCut G T x₀ {z} B)
    (hBmin : ∀ B', IsCut G T x₀ {z} B' → cutCost G T m B ≤ cutCost G T m B') (hyB : y ∈ B)
    (hz0 : z ≠ x₀) (hy0 : y ≠ x₀) : τ y = τ z := by
  have hh := inv_mem (hτ.mem _ hz0)
  have hx : (τ z)⁻¹ • x₀ = x₀ := hh
  have h1 : τ ((τ z)⁻¹ • y) = 1 := by
    refine eq_one_of_minimal (z := (τ z)⁻¹ • z) (B := (τ z)⁻¹ • B) hH hm hτ hfin hmin ?_ ?_ ?_ ?_
      (Set.smul_mem_smul_set hyB) (by rw [hτ.smul _ hh _ hz0]; simp)
    · simpa [hx] using hz.smul (τ z)⁻¹
    · simpa [hx] using hy.smul (τ z)⁻¹
    · refine hB.smul' hh ?_
      rw [Set.singleton_subset_iff]
      exact Set.smul_mem_smul_set (hB.sub rfl)
    · intro B' hB'
      rw [cutCost_smul, ← cutCost_smul (τ z) B']
      refine hBmin _ ?_
      refine hB'.smul' (hτ.mem _ hz0) ?_
      rw [Set.singleton_subset_iff, Set.mem_smul_set_iff_inv_smul_mem]
      exact hB'.sub rfl
  rw [hτ.smul _ hh _ hy0, inv_mul_eq_one] at h1
  exact h1.symm

/-- **Sections of least cost are nested.** Let a group $G$ act on a set $V$, let $x_0 \in V$ have a
torsion-free stabiliser, and let $T$ be a finite set of pairs of elements of $V$ with positive
weights. Let $\tau$ be a section with finitely many separating elements for every pair in $T$, and
of least cost among these sections. If $g x_0$ and $y$ are elements of $V$ such that $x_0$, $g x_0$
and $y$ are distinct and the pairs $(x_0, g x_0)$, $(x_0, y)$ and $(g x_0, y)$ belong to $T$, then
$\tau(y) = \tau(g x_0)$ or $\tau(g^{-1} y) = \tau(g^{-1} x_0)$. -/
public theorem nestedAt_of_isLeast (hH : ∀ h ∈ stabilizer G x₀, h ≠ 1 → ¬ IsOfFinOrder h)
    (hm : ∀ t ∈ T, 0 < m t) {τ : V → G} (hτ : IsSection x₀ τ)
    (hfin : ∀ t ∈ T, (separators x₀ τ t.1 t.2).Finite)
    (hmin : ∀ τ', IsSection x₀ τ' → (∀ t ∈ T, (separators x₀ τ' t.1 t.2).Finite) →
      sectionCost (G := G) T m x₀ τ ≤ sectionCost (G := G) T m x₀ τ')
    {g : G} (hg : g • x₀ ≠ x₀) (hy0 : y ≠ x₀) (hyg : y ≠ g • x₀)
    (h1 : (x₀, g • x₀) ∈ T) (h2 : (x₀, y) ∈ T) (h3 : (g • x₀, y) ∈ T) :
    NestedAt x₀ τ g y := by
  have hlink : ∀ {u v : V}, (u, v) ∈ T → Link G T u v := fun {u v} huv =>
    ⟨(u, v), huv, 1, Or.inl ⟨one_smul _ _, one_smul _ _⟩⟩
  replace h1 := hlink h1
  replace h2 := hlink h2
  replace h3 := hlink h3
  have hne : {B | IsCut G T x₀ {g • x₀} B}.Nonempty := by
    refine ⟨{w | w ≠ x₀ ∧ τ w = τ (g • x₀)}, ⟨by simp, by simpa using hg, fun t ht => ?_⟩⟩
    exact finite_boundary_fibre hτ _ (hfin t ht)
  let B := Function.argminOn (cutCost G T m) {B | IsCut G T x₀ {g • x₀} B} hne
  have hB : IsCut G T x₀ {g • x₀} B := Function.argminOn_mem (cutCost G T m) _ hne
  have hBmin : ∀ B', IsCut G T x₀ {g • x₀} B' → cutCost G T m B ≤ cutCost G T m B' := fun B' hB' =>
    Function.argminOn_le (cutCost G T m) _ hB'
  by_cases hyB : y ∈ B
  · exact Or.inl (eq_of_minimal hH hm hτ hfin hmin h1 h2 hB hBmin hyB hg hy0)
  · right
    have hg' : g⁻¹ • x₀ ≠ x₀ := by
      rw [ne_eq, inv_smul_eq_iff]
      exact fun h => hg h.symm
    refine eq_of_minimal (B := g⁻¹ • Bᶜ) hH hm hτ hfin hmin ?_ ?_ ⟨?_, ?_, ?_⟩ ?_ ?_ hg' ?_
    · simpa using (h1.smul g⁻¹).symm
    · simpa using h3.smul g⁻¹
    · rw [Set.mem_inv_smul_set_iff]
      simpa using hB.sub rfl
    · rw [Set.singleton_subset_iff]
      exact Set.smul_mem_smul_set hB.notMem
    · intro t ht
      refine finite_boundary_smul _ ?_
      rw [boundary_compl]
      exact hB.fin t ht
    · intro B' hB'
      rw [cutCost_smul, cutCost_compl, ← cutCost_smul g B', ← cutCost_compl (g • B')]
      refine hBmin _ ⟨?_, ?_, ?_⟩
      · rw [Set.mem_compl_iff, not_not, Set.mem_smul_set_iff_inv_smul_mem]
        exact hB'.sub rfl
      · rw [Set.singleton_subset_iff, Set.mem_compl_iff, Set.smul_mem_smul_set_iff]
        exact hB'.notMem
      · intro t ht
        rw [boundary_compl]
        exact finite_boundary_smul _ (hB'.fin t ht)
    · exact Set.smul_mem_smul_set hyB
    · rw [ne_eq, inv_smul_eq_iff]
      exact hyg

end minimal

end AlmostInvariant
