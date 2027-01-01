/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RangedHashFunction

/-!
# Agreement laws for ranged hash functions

The monotonicity rule lets two-bucket choices determine behavior on all views. For two views of one monotone hash,
agreement of their choices is the event that their union chooses from their intersection.
-/

public section

open scoped ENNReal

namespace Cslib.Algorithms.Lean.RangedHashFunction

open scoped Classical in
/-- **Representation, family laws and monotonicity of ranged hash functions, as a statement.**
A view is any nonempty subset of the buckets. A ranged hash
function assigns every item a bucket in every view. Conversely, every assignment respecting
all views is represented by a ranged hash function. A family is indexed by `S`; drawing an
index with law `μ` gives the law `μ.map family` on whole functions, so evaluations in different
views use the same draw. No uniformity or independence is required.

Monotonicity means that, for nested views, a bucket chosen in the larger view that belongs
to the smaller view is also chosen there. A π-hash function chooses the first available
bucket in an item-specific permutation. For this refinement only, the source's finite bucket
universe is encoded by `rank : I → B ≃ Fin n`, with rank zero first; the general ranged hash
function and family definitions impose no finiteness assumption on items or buckets.

Source: D. Karger, E. Lehman, T. Leighton, R. Panigrahy, M. Levine and D. Lewin,
*Consistent hashing and random trees: distributed caching protocols for relieving hot spots
on the World Wide Web*, Proceedings of the 29th Annual ACM Symposium on Theory of Computing,
654–663, 1997, §4.1 (views, ranged hash functions, families and monotonicity) and §4.4
(π-hash functions). -/
theorem rangedHashFunction_specification {I B S : Type*}
    (f : RangedHashFunction I B) (family : S → RangedHashFunction I B) (μ : PMF S) :
    (∀ (V : Set B) (hV : V.Nonempty) (i : I), (f V hV i).val ∈ V) ∧
    (∀ g : ∀ V : Set B, V.Nonempty → I → B,
      (∀ V hV i, g V hV i ∈ V) → ∃ h : RangedHashFunction I B,
        ∀ V hV i, (h V hV i).val = g V hV i) ∧
    (∀ g : RangedHashFunction I B,
      (μ.map family) g = ∑' s, if g = family s then μ s else 0) ∧
    (f.IsMonotone ↔ ∀ (V W : Set B) (hV : V.Nonempty) (hW : W.Nonempty),
      V ⊆ W → ∀ i : I, (f W hW i).val ∈ V → (f V hV i).val = (f W hW i).val) ∧
    (∀ (n : ℕ) (rank : I → B ≃ Fin n),
      f = ofRanks rank ↔ ∀ (V : Set B) (hV : V.Nonempty) (i : I) (b : B),
        (f V hV i).val = b ↔ b ∈ V ∧ ∀ c ∈ V, rank i b ≤ rank i c) := by
  classical
  refine ⟨fun _ _ _ => Subtype.property _, fun g hg => ⟨fun V hV i => ⟨g V hV i, hg V hV i⟩,
    fun _ _ _ => rfl⟩, fun g => PMF.map_apply _ _ _, ?_, ?_⟩
  · exact ⟨fun mono _ _ => mono, fun h {_ _} => h _ _⟩
  · intro n rank
    constructor
    · rintro rfl; exact fun _ hV i b => ofRanks_eq_iff rank hV i b
    · intro spec; funext V hV i
      apply Subtype.ext
      exact ((ofRanks_eq_iff rank hV i _).mpr ((spec V hV i _).mp rfl)).symm


/-- **Pair views determine a monotone ranged hash on all views.** If two monotone hashes
agree on the choice for every pair of buckets and every item, they agree on every nonempty
view. The bucket space and the views may be infinite.

Source: Karger et al., [§4.1, monotonicity](https://people.csail.mit.edu/karger/Papers/web.pdf#page=6).
This pairwise determination statement for arbitrary bucket sets follows from contraction. -/
theorem eq_of_pair_choices {I B : Type*} {f g : RangedHashFunction I B} (hf : f.IsMonotone)
    (hg : g.IsMonotone) (pairs : ∀ x y : B, ∀ i : I,
      (f {x, y} ⟨x, Set.mem_insert _ _⟩ i).val = (g {x, y} ⟨x, Set.mem_insert _ _⟩ i).val) :
    f = g := by
  funext V hV i; apply Subtype.ext
  let x := (f V hV i).val
  let y := (g V hV i).val
  let P : Set B := {x, y}
  have ne : P.Nonempty := ⟨x, Set.mem_insert _ _⟩
  have sub : P ⊆ V := Set.insert_subset (f V hV i).property
    (Set.singleton_subset_iff.mpr (g V hV i).property)
  have a := hf ne hV sub i (Set.mem_insert x {y})
  have b := hg ne hV sub i (Set.mem_insert_of_mem x (Set.mem_singleton y))
  exact a.symm.trans ((pairs x y i).trans b)

/-- **Agreement of an entire family of views.** A shared monotone ranged hash gives the same bucket on
every nonempty view in a nonempty family exactly when the winner of their union belongs
to their intersection. Neither the family of views nor the bucket space need be finite.

Source: Karger et al., [§4.4, Theorem 4.4](https://people.csail.mit.edu/karger/Papers/web.pdf#page=7),
for expected agreement on two views. The many-view event identity is derived here. -/
theorem all_agree_iff_union_mem_iInter {I B J : Type*} [Nonempty J] {f : RangedHashFunction I B}
    (h : f.IsMonotone) (V : J → Set B) (non : ∀ j, (V j).Nonempty) (i : I) :
    let hU : (⋃ j, V j).Nonempty := (non (Classical.arbitrary J)).mono (Set.subset_iUnion ..)
    (∃ b : B, ∀ j, (f (V j) (non j) i).val = b) ↔ (f (⋃ j, V j) hU i).val ∈ ⋂ j, V j := by
  intro hU
  let u := f (⋃ j, V j) hU i
  have localEq (j) (mem : u.val ∈ V j) := h (non j) hU (Set.subset_iUnion V j) i mem
  constructor
  · rintro ⟨b, agreed⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp u.property
    have bu := (agreed j).symm.trans (localEq j hj)
    exact Set.mem_iInter.mpr fun k => (agreed k |>.trans bu) ▸ (f (V k) (non k) i).property
  · intro all; exact ⟨u.val, fun j => localEq j (Set.mem_iInter.mp all j)⟩

/-- **Two monotone choices agree exactly when the union winner is in the overlap.** For one
item and two nonempty views, both views return the same bucket if and only if their union's
bucket belongs to both. No condition is imposed on the size of the bucket universe.

Sources:
- Karger et al., [§4.4, Theorems 4.3–4.4](https://people.csail.mit.edu/karger/Papers/web.pdf#page=7), for permutation hashes on finite buckets and the expected agreement fraction.
- A. Z. Broder, [*Identifying and Filtering Near-Duplicate Documents*, proof of (1), p. 6](https://cs.brown.edu/courses/cs253/papers/nearduplicate.pdf#page=6), for the pointwise union-minimum event in the permutation case. Here the identity holds for every monotone choice, even on infinite views. -/
theorem agree_iff_union_mem_inter {I B : Type*} {f : RangedHashFunction I B} (h : f.IsMonotone)
    {V W : Set B} (v : V.Nonempty) (w : W.Nonempty) (i : I) :
    (f V v i).val = (f W w i).val ↔ (f (V ∪ W) (v.mono Set.subset_union_left) i).val ∈ V ∩ W := by
  let u := f (V ∪ W) (v.mono Set.subset_union_left) i
  have hv (hx : u.val ∈ V) := h v (v.mono Set.subset_union_left) Set.subset_union_left i hx
  have hw (hx : u.val ∈ W) := h w (v.mono Set.subset_union_left) Set.subset_union_right i hx
  constructor
  · intro eq; rcases u.property with hx | hx
    · exact ⟨hx, (eq.symm.trans (hv hx)) ▸ (f W w i).property⟩
    · exact ⟨(eq.trans (hw hx)) ▸ (f V v i).property, hx⟩
  · intro both; exact (hv both.1).trans (hw both.2).symm

/-- **For a law supported on monotone hashes, the agreement probability is the union-winner
mass on the intersection.** Draw one ranged hash from a discrete family and use that same draw
for both nonempty finite views. For a fixed item, the agreement probability is the sum of the
union-winner masses on their overlap.
If that winner is uniform on the union, the probability is precisely the intersection size
divided by the union size. Only supported seeds must be monotone; no independence is assumed.

Sources:
- Karger et al., [§4.4, Theorem 4.4](https://people.csail.mit.edu/karger/Papers/web.pdf#page=7), for expected agreement of a universal monotone hash.
- Broder, [*Identifying and Filtering Near-Duplicate Documents*, (1)–(2), p. 6](https://cs.brown.edu/courses/cs253/papers/nearduplicate.pdf#page=6), for collision under a shared permutation with a uniform minimum. Here only the union-winner distribution matters and it need not be uniform. -/
theorem agreement_mass {I B S : Type*} [DecidableEq B] (family : S → RangedHashFunction I B)
    (μ : PMF S) (h : ∀ s ∈ μ.support, (family s).IsMonotone) (V W : Finset B)
    (v : (V : Set B).Nonempty) (w : (W : Set B).Nonempty) (i : I) :
    let pick := fun s => (family s ((V : Set B) ∪ W) (v.mono Set.subset_union_left) i).val
    let mass := μ.toOuterMeasure {s | (family s V v i).val = (family s W w i).val}
    mass = ∑ b ∈ V ∩ W, (μ.map pick) b ∧
      ((∀ b ∈ V ∪ W, (μ.map pick) b = (1 : ℝ≥0∞) / (V ∪ W).card) →
        mass = ((V ∩ W).card : ℝ≥0∞) / (V ∪ W).card) := by
  classical
  intro pick mass
  have event : mass = (μ.map pick).toOuterMeasure ((V ∩ W : Finset B) : Set B) := by
    rw [PMF.toOuterMeasure_map_apply]
    apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
    ext s
    by_cases hs : s ∈ μ.support
    · simpa [hs, pick] using agree_iff_union_mem_inter (h s hs) v w i
    · simp [hs]
  rw [PMF.toOuterMeasure_apply_finset] at event
  refine ⟨event, fun uniform => ?_⟩
  rw [event, Finset.sum_congr rfl (fun b hb => uniform b (Finset.mem_union_left _
    (Finset.mem_inter.mp hb).1)), Finset.sum_const, nsmul_eq_mul, mul_one_div]

end Cslib.Algorithms.Lean.RangedHashFunction
