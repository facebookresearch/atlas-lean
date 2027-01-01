/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Tactic.Abel

/-!
# Finite covers and coarser group topologies

The avoidance lemma deals with finitely many tests at once, without any independence
assumption. The topology construction adds a directed family of sets to the original
zero neighborhoods.
-/

open Filter Set Topology
open scoped Pointwise

namespace CoarserCompleteness

variable {G : Type*} [AddCommGroup G]

/-- A finite set of translates of `U` covers `S`. -/
@[expose] public def Covered (S U : Set G) : Prop := ∃ F : Set G, F.Finite ∧ S ⊆ F + U

/-- A finite family of integer multiples can simultaneously avoid prescribed finite unions
of translates when none of their ranges is covered by translates of the difference set. -/
public theorem avoid {ι : Type*} (s : Set ι) (hs : s.Finite) (a : ι → ℤ) (V : ι → Set G)
    (h : ∀ i ∈ s, ¬ Covered (range fun x : G => a i • x) (V i - V i))
    (F : ι → Set G) (hf : ∀ i ∈ s, (F i).Finite) :
    ∃ x : G, ∀ i ∈ s, a i • x ∉ F i + V i := by
  induction s, hs using Set.Finite.induction_on generalizing F with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ hs ih =>
    have fi := hf i (mem_insert i s)
    obtain ⟨y, ⟨t, rfl⟩, ht⟩ := Set.not_subset.mp
      (show ¬ range (fun x : G => a i • x) ⊆ (F i - F i) + (V i - V i) from
        fun sub => h i (mem_insert i s) ⟨_, fi.sub fi, sub⟩)
    let F' (j : ι) := F j ∪ (F j - {a j • t})
    obtain ⟨x, hx⟩ := ih (fun j hj => h j (mem_insert_of_mem _ hj)) F' (by
      intro j hj
      have fj := hf j (mem_insert_of_mem _ hj)
      exact fj.union (fj.sub (finite_singleton _)))
    by_cases hi : a i • x ∈ F i + V i
    · refine ⟨x + t, ?_⟩
      intro j hj bad
      rw [smul_add] at bad
      rcases mem_insert_iff.mp hj with rfl | hj
      · obtain ⟨b, hb, c, hc, e⟩ := Set.mem_add.mp bad
        obtain ⟨d, hd, f, hf, ef⟩ := Set.mem_add.mp hi
        apply ht
        refine ⟨b - d, sub_mem_sub hb hd, c - f, sub_mem_sub hc hf, ?_⟩
        change b - d + (c - f) = a j • t
        rw [sub_add_sub_comm, e, ef, add_sub_cancel_left]
      · obtain ⟨b, hb, c, hc, e⟩ := Set.mem_add.mp bad
        apply hx j hj
        exact ⟨b - a j • t, Or.inr (sub_mem_sub hb (mem_singleton _)), c, hc, by
          change b - a j • t + c = a j • x
          rw [sub_add_eq_add_sub, e, add_sub_cancel_right]⟩
    · refine ⟨x, fun j hj => ?_⟩
      rcases mem_insert_iff.mp hj with rfl | hj
      · exact hi
      · exact fun bad => hx j hj (add_subset_add subset_union_left Subset.rfl bad)

/-- Only finitely many sums arise by choosing one coefficient from each of finitely many
finite sets. -/
public theorem finite_sums (x : ℕ → G) (b : ℕ → Set ℤ) (hb : ∀ i, (b i).Finite) (n : ℕ) :
    {y | ∃ c : ℕ → ℤ, (∀ i < n, c i ∈ b i) ∧ ∑ i ∈ Finset.range n, c i • x i = y}.Finite := by
  induction n with
  | zero =>
    apply (finite_singleton (0 : G)).subset
    rintro _ ⟨c, _, rfl⟩
    simp
  | succ n ih =>
    apply (ih.add ((hb n).image fun a => a • x n)).subset
    rintro _ ⟨c, hc, rfl⟩
    rw [Finset.sum_range_succ]
    exact add_mem_add ⟨c, fun i hi => hc i (by omega), rfl⟩ ⟨c n, hc n (by omega), rfl⟩

/-- Let `G` be an abelian group. At each stage `n`, suppose that the test set `J n` is finite
and that for every `j ∈ J n`, no finite family of translates of `V j - V j` covers the range
of `x ↦ a j • x`. Given finite sets `b j i` of integer coefficients, there is a sequence `x`
such that for every `n`, every `j ∈ J n`, and every choice of `c i ∈ b j i` for `i < n`,
the sum of `a j • x n` and all `c i • x i` for `i < n` lies outside `V j`. -/
public theorem avoid_sequence {ι : Type*} (J : ℕ → Set ι) (hj : ∀ n, (J n).Finite)
    (a : ι → ℤ) (V : ι → Set G) (b : ι → ℕ → Set ℤ) (hb : ∀ j i, (b j i).Finite)
    (h : ∀ n, ∀ j ∈ J n, ¬ Covered (range fun x : G => a j • x) (V j - V j)) :
    ∃ x : ℕ → G, ∀ n, ∀ j ∈ J n, ∀ c : ℕ → ℤ, (∀ i < n, c i ∈ b j i) →
      (∑ i ∈ Finset.range n, c i • x i) + a j • x n ∉ V j := by
  let prev (n : ℕ) (p : ∀ i, i < n → G) (i : ℕ) := if hi : i < n then p i hi else 0
  have step (n : ℕ) (p : ∀ i, i < n → G) : ∃ y : G, ∀ j ∈ J n, ∀ c : ℕ → ℤ,
      (∀ i < n, c i ∈ b j i) → (∑ i ∈ Finset.range n, c i • prev n p i) + a j • y ∉ V j := by
    obtain ⟨y, hy⟩ := avoid (J n) (hj n) a V (h n) _
      (fun j _ => (finite_sums (prev n p) (b j) (hb j) n).neg)
    refine ⟨y, fun j hj c hc bad => hy j hj ?_⟩
    let z := ∑ i ∈ Finset.range n, c i • prev n p i
    exact ⟨-z, neg_mem_neg.mpr ⟨c, hc, rfl⟩, z + a j • y, bad, neg_add_cancel_left _ _⟩
  choose f hf using step
  let x (n : ℕ) := Nat.strongRecOn (motive := fun _ => G) n f
  refine ⟨x, fun n j hj c hc => ?_⟩
  have he : x n = f n (fun i _ => x i) := Nat.strongRecOn_eq (motive := fun _ => G) f n
  have hs : (∑ i ∈ Finset.range n, c i • x i) =
      ∑ i ∈ Finset.range n, c i • prev n (fun i _ => x i) i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [prev, Finset.mem_range.mp hi]
  rw [hs, he]
  exact hf n _ j hj c hc

/-- In a uniform abelian group, a set `S` is totally bounded if and only if for every zero
neighborhood `U` there is a finite set `F` with `S ⊆ F + U`. This is a direct corollary of
`totallyBounded_iff_subset_finite_iUnion_nhds_zero`. -/
public theorem totallyBounded_iff_covered [UniformSpace G] [IsUniformAddGroup G] {S : Set G} :
    TotallyBounded S ↔ ∀ U ∈ 𝓝 (0 : G), Covered S U := by
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero]
  simp only [iUnion_vadd_set]
  rfl

variable [τ : TopologicalSpace G] [IsTopologicalAddGroup G]

/-- In an abelian topological group, let `D` be a nonempty family of sets containing zero,
directed by reverse inclusion. Suppose each `D i` contains `D j + D j` and `-D k` for some
`j` and `k`. If only zero belongs to every `U + D i` as `U` ranges over the original zero
neighborhoods and `i` over the indices, these sums form a neighborhood basis at zero for a
coarser Hausdorff group topology. -/
public theorem coarsen {ι : Type*} [Nonempty ι] (D : ι → Set G)
    (zero : ∀ i, 0 ∈ D i) (inter : ∀ i j, ∃ k, D k ⊆ D i ∩ D j)
    (add : ∀ i, ∃ j, D j + D j ⊆ D i) (neg : ∀ i, ∃ j, ∀ x ∈ D j, -x ∈ D i)
    (sep : ∀ x, (∀ U ∈ 𝓝 (0 : G), ∀ i, x ∈ U + D i) → x = 0) :
    ∃ σ : TopologicalSpace G, @IsTopologicalAddGroup G σ _ ∧ τ ≤ σ ∧ @T2Space G σ ∧
      ∀ A, A ∈ @nhds G σ 0 ↔ ∃ U ∈ @nhds G τ 0, ∃ i, U + D i ⊆ A := by
  let S := {A : Set G | ∃ U ∈ 𝓝 (0 : G), ∃ i, U + D i = A}
  let B : AddGroupFilterBasis G := addGroupFilterBasisOfComm S
    (by obtain ⟨i⟩ := ‹Nonempty ι›; exact ⟨_, univ, univ_mem, i, rfl⟩)
    (by
      rintro _ _ ⟨U, hU, i, rfl⟩ ⟨V, hV, j, rfl⟩
      obtain ⟨k, hk⟩ := inter i j
      exact ⟨_, ⟨U ∩ V, inter_mem hU hV, k, rfl⟩,
        subset_inter (add_subset_add inter_subset_left (hk.trans inter_subset_left))
          (add_subset_add inter_subset_right (hk.trans inter_subset_right))⟩)
    (by
      rintro _ ⟨U, hU, i, rfl⟩
      simpa using add_mem_add (mem_of_mem_nhds hU) (zero i))
    (by
      rintro _ ⟨U, hU, i, rfl⟩
      obtain ⟨W, hW, _, _, hWW⟩ := exists_closed_nhds_zero_neg_eq_add_subset hU
      obtain ⟨j, hj⟩ := add i
      exact ⟨_, ⟨W, hW, j, rfl⟩, by rw [add_add_add_comm]; exact add_subset_add hWW hj⟩)
    (by
      rintro _ ⟨U, hU, i, rfl⟩
      obtain ⟨j, hj⟩ := neg i
      refine ⟨_, ⟨-U, neg_mem_nhds_zero G hU, j, rfl⟩, ?_⟩
      rintro _ ⟨u, hu, d, hd, rfl⟩
      change -(u + d) ∈ U + D i
      rw [neg_add]
      exact add_mem_add (mem_neg.mp hu) (hj d hd))
  have basis (A) : A ∈ @nhds G B.topology 0 ↔ ∃ U ∈ 𝓝 (0 : G), ∃ i, U + D i ⊆ A := by
    rw [B.nhds_zero_hasBasis.mem_iff]
    exact ⟨fun ⟨_, ⟨U, hU, i, rfl⟩, h⟩ => ⟨U, hU, i, h⟩,
      fun ⟨U, hU, i, h⟩ => ⟨_, ⟨U, hU, i, rfl⟩, h⟩⟩
  refine ⟨B.topology, B.isTopologicalAddGroup, ?_, ?_, basis⟩
  · apply continuous_id_iff_le.mp
    apply @continuous_of_continuousAt_zero G τ _ _ G (G →+ G) _ B.topology
      B.isTopologicalAddGroup.toContinuousAdd _ _ (AddMonoidHom.id G)
    intro A hA
    obtain ⟨U, hU, i, h⟩ := (basis A).mp hA
    exact mem_of_superset hU ((subset_add_left U (zero i)).trans h)
  · apply (B.t2Space_iff_sInter_subset (t := B.topology) rfl).mpr
    exact fun x hx => sep x fun U hU i => mem_sInter.mp hx _ ⟨U, hU, i, rfl⟩

end CoarserCompleteness
