/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StackerCrane
import Mathlib.Data.List.ProdSigma

/-!
# Reachability obstructions to covering all service arcs

Prices affect the optimum but not existence. A closed service tour exists precisely
when for each ordered pair of service IDs the head of the first reaches the tail of
the second. This includes a service paired with itself. A failed pair yields a concrete
forward-closed set of original vertex labels separating its endpoints.
-/

public section
namespace Cslib.Algorithms.Lean.StackerCrane
open Finset

private theorem connector_of_tour {M S c} (tour : Tour M S c) {a b : Id M} (ma : a ∈ S)
    (mb : b ∈ S) : ∃ p, Walk M (dst M a) (src M b) p := by
  obtain ⟨q,walk,cover,_⟩ := cut_at_service tour ma
  by_cases same : b = a
  · subst b; exact ⟨q,walk⟩
  obtain ⟨p,t,rfl⟩ := List.append_of_mem (cover b (mem_erase.mpr ⟨same,mb⟩))
  obtain ⟨z,pre,post⟩ := (walk_append _ _).mp walk
  exact ⟨p,(List.cons.inj post).1 ▸ pre⟩

private theorem finish {M : Catalog} {S : Finset (Id M)}
    (links : ∀ a ∈ S, ∀ b ∈ S, ∃ p, Walk M (dst M a) (src M b) p)
    (K : Finset (Id M)) (sub : K ⊆ S) (a j : Id M) (ma : a ∈ S) (mj : j ∈ S) :
    ∃ r, Residual M a j K r := by
  induction K using Finset.induction generalizing j with
  | empty => obtain ⟨p,walk⟩ := links _ mj _ ma; exact ⟨p,walk,by simp [Covers]⟩
  | insert i K fresh ih =>
    have mi := sub (mem_insert_self ..); obtain ⟨p,pre⟩ := links _ mj i mi
    obtain ⟨r,after,cover⟩ := ih (fun _ m => sub (mem_insert_of_mem m)) i mi
    refine ⟨p++i::r,(walk_append _ _).mpr ⟨_,pre,congrArg (List.cons (src M i)) after⟩,?_⟩
    intro b mb; apply List.mem_append_right; rcases mem_insert.mp mb with rfl|m
    · exact .head _
    · exact .tail _ (cover b m)

/-- **Existence depends only on directed reachability between services.** A closed
cover exists iff every ordered pair of required IDs has a connector from the first
head to the second tail. With one service this requires a return path; with none the
empty tour suffices. Physical vertices unrelated to services need not be connected.

Source: service-order characterization proved here. -/
theorem tour_iff_connectors (M : Catalog) (S : Finset (Id M)) : (∃ c, Tour M S c) ↔
    ∀ a ∈ S, ∀ b ∈ S, ∃ p, Walk M (dst M a) (src M b) p := by
  constructor
  · rintro ⟨c,h⟩ a ma b mb; exact connector_of_tour h ma mb
  · intro links; by_cases ne : S.Nonempty
    · obtain ⟨a,ma⟩ := ne; obtain ⟨r,back,cov⟩ := finish links S (by rfl) a a ma ma
      exact ⟨a::r,⟨src M a,congrArg (List.cons (src M a)) back⟩,fun i m => .tail _ (cov i m)⟩
    · obtain rfl := not_nonempty_iff_eq_empty.mp ne; exact ⟨[],⟨0,rfl⟩,by simp [Covers]⟩

/-- **Checkable directed cut for a failed service pair.** `Cut M a b U` holds when `U` contains the
head of `a`, does not contain the tail of `b`, and every catalog move whose tail is in `U` has its
head in `U`.

Source: reachability obstruction defined on original IDs here. -/
@[expose] def Cut (M : Catalog) (a b : Id M) (U : Finset ℕ) :=
  dst M a ∈ U ∧ src M b ∉ U ∧ ∀ e, src M e ∈ U → dst M e ∈ U

private theorem read_some_iff (M : Catalog) (a b : Id M) :
    (closure M)[b.val][a.val].isSome ↔ ∃ p, Walk M (dst M a) (src M b) p := by
  have spec := closure_spec M a b; constructor
  · intro h; obtain ⟨p,ret⟩ := Option.isSome_iff_exists.mp h; exact ⟨p,spec.1 _ ret⟩
  · rintro ⟨p,ok⟩; obtain ⟨q,ret,_⟩ := spec.2 _ ok; exact Option.isSome_iff_exists.mpr ⟨q,ret⟩

-- `none` means that covering all services is possible, not that any particular budget suffices.
/-- **Report a pair of required moves and a separating set.** `obstruction M S` returns the first
pair `(a, b)` of moves of `S`, in lexicographic order of their sorted IDs, for which the closure
table has no connector from the head of `a` to the tail of `b`, together with the set made of the
head of `a` and the heads of all moves `e` for which the table has a connector from the head of `a`
to the tail of `e`; it returns `none` if there is no such pair.

Source: constructive reachability diagnostic proved here. -/
def obstruction (M : Catalog) (S : Finset (Id M)) : Option (Id M × Id M × Finset ℕ) :=
  let D := closure M; let ids := S.sort
  ((ids ×ˢ ids).find? (fun (a,b) => D[b.val][a.val].isNone)).map (fun (a,b) =>
    (a,b,insert (dst M a) ((univ.filter (fun e : Id M => D[e.val][a.val].isSome)).image (dst M))))

-- A consumer can check the memberships and the forward-closure test on the original move catalog,
-- without trusting a shortest-path table or enumerating service orders.
/-- **The diagnostic is complete and every returned cut is valid.** `obstruction M S = none` exactly
when some closed walk traverses every move of `S`, and every returned `(a, b, U)` has `a ∈ S`,
`b ∈ S` and `Cut M a b U`.

Source: closed-set certificate and tour reachability equivalence proved here. -/
theorem obstruction_spec (M : Catalog) (S : Finset (Id M)) :
    (obstruction M S = none ↔ ∃ c, Tour M S c) ∧
    ∀ a b U, obstruction M S = some (a,b,U) → a ∈ S ∧ b ∈ S ∧ Cut M a b U := by
  let D := closure M; let pairs := S.sort ×ˢ S.sort
  let found := pairs.find? (fun (a,b) => D[b.val][a.val].isNone)
  have mem {a b : Id M} : (a,b) ∈ pairs ↔ a ∈ S ∧ b ∈ S := by simp [pairs]
  have iff : found = none ↔ ∃ c, Tour M S c := by
    rw [tour_iff_connectors]; constructor
    · intro h a ma b mb; have good := List.find?_eq_none.mp h (a,b) (mem.mpr ⟨ma,mb⟩)
      apply (read_some_iff M a b).mp
      change D[b.val][a.val].isSome = true
      change ¬D[b.val][a.val].isNone = true at good
      cases hD : D[b.val][a.val] <;> simp_all
    · intro all; apply List.find?_eq_none.mpr; rintro ⟨a,b⟩ m
      have yes := (read_some_iff M a b).mpr (all _ (mem.mp m).1 _ (mem.mp m).2)
      change D[b.val][a.val].isSome = true at yes
      change ¬D[b.val][a.val].isNone = true
      cases hD : D[b.val][a.val] <;> simp_all
  constructor
  · simpa [obstruction,found,pairs,D] using iff
  · intro a b U h; unfold obstruction at h
    obtain ⟨⟨i,j⟩,ret,eq⟩ := Option.map_eq_some_iff.mp h; cases eq
    change found = some (a,b) at ret
    obtain ⟨ma,mb⟩ := mem.mp (List.mem_of_find?_eq_some ret)
    have bad := List.find?_some ret
    change D[b.val][a.val].isNone = true at bad
    let reach := (univ.filter (fun e : Id M => D[e.val][a.val].isSome)).image (dst M)
    have accessible {z} (m : z ∈ insert (dst M a) reach) : ∃ p, Walk M (dst M a) z p := by
      rcases mem_insert.mp m with rfl|m
      · exact ⟨[],rfl⟩
      · obtain ⟨e,he,rfl⟩ := mem_image.mp m
        obtain ⟨p,ok⟩ := (read_some_iff M a e).mp (mem_filter.mp he).2
        exact ⟨p++[e],(walk_append _ _).mpr ⟨_,ok,rfl⟩⟩
    refine ⟨ma,mb,mem_insert_self ..,?_,?_⟩
    · intro m; have yes := (read_some_iff M a b).mpr (accessible m); simp_all [D]
    · intro e me; apply mem_insert_of_mem; apply mem_image_of_mem
      exact mem_filter.mpr ⟨mem_univ _,(read_some_iff M a e).mpr (accessible me)⟩

end Cslib.Algorithms.Lean.StackerCrane
