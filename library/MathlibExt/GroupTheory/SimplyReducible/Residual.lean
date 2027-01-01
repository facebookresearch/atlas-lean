/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimplyReducible.IntertwinerGroup


/-!
# A simple representation detecting a perfect subgroup

A finite nonsoluble group has a nontrivial perfect normal subgroup. Choose a
least-degree simple whose restriction to it contains a nontrivial simple.
Perfectness excludes nontrivial normal types of degree one.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BurnsidePaqb Finset

namespace SimplyReducible

variable {G H : Type} [Group G] [Group H]

/-- A finite nonsoluble group has a nontrivial perfect normal subgroup. -/
theorem exists_perfect [Finite G] (h : ¬Group.IsSolvable G) :
    ∃ N : Subgroup G, N.Normal ∧ Group.IsPerfect N ∧ Nontrivial N := by
  obtain ⟨i, j, hn, he⟩ := Finite.exists_ne_map_eq_of_infinite (Subgroup.derivedSeries G)
  suffices ∃ n, Subgroup.derivedSeries G (n + 1) = Subgroup.derivedSeries G n by
    obtain ⟨n, hst⟩ := this
    exact ⟨_, Subgroup.derivedSeries_normal G n, Subgroup.isPerfect_iff.mpr hst,
      (Subgroup.nontrivial_iff_ne_bot _).mpr (fun e => h ⟨⟨n, e⟩⟩)⟩
  have step (a b : ℕ) (hab : a < b)
      (heq : Subgroup.derivedSeries G a = Subgroup.derivedSeries G b) :
      Subgroup.derivedSeries G (a + 1) = Subgroup.derivedSeries G a :=
    le_antisymm (Subgroup.derivedSeries_antitone G (Nat.le_succ a))
      (heq.le.trans (Subgroup.derivedSeries_antitone G hab))
  rcases lt_or_gt_of_ne hn with e | e
  · exact ⟨i, step i j e he⟩
  · exact ⟨j, step j i e he.symm⟩

/-- The pullback of `V` along `f` to the finite group `H` contains a nontrivial simple. -/
def Active [Fintype H] (f : H →* G) (V : FDRep ℂ G) : Prop :=
  ∃ a : Irr H, a ≠ Irr.triv H ∧ 0 < pair (pull f V) (rep a)

variable {N : Subgroup G} [Fintype N]

/-- Every nontrivial simple complex representation of a finite perfect subgroup has degree greater
than one. -/
theorem type_deg [Group.IsPerfect N] (a : Irr N) (ha : a ≠ Irr.triv N) :
    1 < deg (rep a) := by
  by_contra! h
  have hd : deg (rep a) = 1 := le_antisymm h (deg_pos _)
  apply ha
  apply Irr.charFun_inj
  funext t
  rw [← Irr.charFun_repBundle, Irr.charFun_triv]
  obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd ((rep a).ρ t)
  unfold deg at hd
  have he := det_one (rep a) t
  rw [hc, LinearMap.det_smul, LinearMap.det_id, hd, pow_one, mul_one] at he
  change LinearMap.trace ℂ (rep a) ((rep a).ρ t) = 1
  rw [hc, he, one_smul, LinearMap.trace_id, hd, Nat.cast_one]

/-- Some simple of a finite group contains any given simple of a subgroup
on restriction, by the regular character sum. -/
theorem exists_above [Finite G] (H : Subgroup G) (Y : FDRep ℂ H) [Simple Y] :
    ∃ i : Irr G, 0 < pair (pull H.subtype (rep i)) Y := by
  classical
  let _ := Fintype.ofFinite G
  have h := regular_sum H Y
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero
    (h.trans_ne (Nat.mul_pos Subgroup.index_pos (deg_pos Y)).ne')
  exact ⟨i, Nat.pos_of_ne_zero (right_ne_zero_of_mul hi)⟩

/-- For a nontrivial subgroup `N` of a finite group `G`, there exists a simple representation of
`G` of least degree among those whose restriction to `N` has a nontrivial simple constituent. -/
theorem exists_min_active [Finite G] [Nontrivial N] :
    ∃ i : Irr G, Active N.subtype (rep i) ∧
      ∀ j : Irr G, Active N.subtype (rep j) → deg (rep i) ≤ deg (rep j) := by
  classical
  obtain ⟨t, ht⟩ := exists_ne (1 : N)
  have hn : ∃ a : Irr N, a ≠ Irr.triv N := by
    by_contra! h
    have e := regular_character_vanishes N t ht
    rw [sum_eq_single (Irr.triv N) (fun b _ hb => (hb (h b)).elim) (by simp),
      Irr.charFun_triv, Irr.charFun_triv, one_mul] at e
    exact one_ne_zero e
  obtain ⟨a, ha⟩ := hn
  obtain ⟨i, hi⟩ := exists_above N (rep a)
  have h : ∃ d : ℕ, ∃ i : Irr G, Active N.subtype (rep i) ∧ deg (rep i) = d :=
    ⟨_, i, ⟨a, ha, hi⟩, rfl⟩
  obtain ⟨j, hj, he⟩ := Nat.find_spec h
  exact ⟨j, hj, fun k hk => he.le.trans (Nat.find_min' h ⟨k, hk, rfl⟩)⟩

/-- Let `N ≤ K` be subgroups of a finite group. If a simple constituent of the restriction of `V`
to `K` has a nontrivial simple constituent on restriction to `N`, so does the restriction of `V`
to `N`. -/
theorem active_of_restriction [Finite G] {K : Subgroup G} (h : N ≤ K)
    {V : FDRep ℂ G} {Y : FDRep ℂ K} [Simple Y]
    (hy : Active (Subgroup.inclusion h) Y) (hv : 0 < pair (pull K.subtype V) Y) :
    Active N.subtype V := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨a, ha, he⟩ := hy
  refine ⟨a, ha, ?_⟩
  let j : Irr K := Quotient.mk (BurnsidePaqb.Simple.isoSetoid K) ⟨Y, inferInstance⟩
  have hj : (rep j).character = Y.character := Irr.charFun_repBundle K j
  change 0 < pair (pull (Subgroup.inclusion h) (pull K.subtype V)) (rep a)
  rw [← sum_pull]
  apply lt_of_lt_of_le _ (single_le_sum (f := fun i => pair (pull K.subtype V) (rep i) *
    pair (pull (Subgroup.inclusion h) (rep i)) (rep a)) (fun _ _ => Nat.zero_le _) (mem_univ j))
  apply Nat.mul_pos
  · exact hv.trans_eq (pair_congr (by intro g; rw [hj]))
  · exact he.trans_eq (pair_congr (by intro g; rw [char_pull, char_pull, hj]))

/-- If the pullback of `V` along a homomorphism from a finite group has no nontrivial simple
constituent, the multiplicity of the trivial representation in that pullback is the degree of `V`.
-/
theorem trivial_count {D K : Type} [Group D] [Group K] [Fintype D] (f : D →* K) (V : FDRep ℂ K)
    (h : ¬Active f V) : pair (pull f V) (rep (Irr.triv D)) = deg V := by
  classical
  have he := sum_deg (pull f V)
  rw [sum_eq_single (Irr.triv D), deg_triv, one_mul] at he
  · exact he
  · intro i _ hi
    rw [show pair (pull f V) (rep i) = 0 from
      Nat.eq_zero_of_not_pos (fun hp => h ⟨i, hi, hp⟩), mul_zero]
  · simp

end SimplyReducible
