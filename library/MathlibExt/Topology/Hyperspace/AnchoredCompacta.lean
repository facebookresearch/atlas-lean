/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic

/-! # Intermediate compacta whose components all meet the lower endpoint -/

public noncomputable section

open Set Function Topology TopologicalSpace

namespace VietorisGrowth

variable {X : Type*} [TopologicalSpace X]
local notation "K(" X ")" => NonemptyCompacts X

/-- **Compacta anchored on a lower set.**

A nonempty compact set is anchored on $A$ when the connected component of each of its
points, taken *within that compact set*, contains a point of $A$. This condition alone
does not require that the entire lower set be contained in the compact set.

Source: Component condition in the classical hyperspace order-arc criterion. For the
order-arc convention for subcontinua see F. Corona-Vázquez, R. A. Quiñones-Estrella,
J. Sánchez-Martínez and H. Villanueva, [*Hyperspaces $C(p,X)$ of finite graphs*](https://arxiv.org/pdf/1905.00564v1),
§2, p. 4. -/
@[expose] def anchored (A : Set X) (K : K(X)) : Prop :=
  ∀ x ∈ K, ∃ a ∈ A, a ∈ connectedComponentIn (K : Set X) x

variable [T2Space X]

private lemma partition {K T : Set X} (k : IsCompact K) (closed : IsClosed T) {x : X} (hx : x ∈ K)
    (dis : Disjoint (connectedComponentIn K x) T) : ∃ H J : Set X,
    IsCompact H ∧ IsCompact J ∧ K = H ∪ J ∧ Disjoint H J ∧ x ∈ H ∧ Disjoint H T := by
  let := isCompact_iff_compactSpace.mp k
  let y : K := ⟨x, hx⟩
  have no : Disjoint ((Subtype.val : K → X) ⁻¹' T) (connectedComponent y) := by
    apply disjoint_left.mpr; intro u ht hu
    have mem : u.val ∈ connectedComponentIn K x :=
      connectedComponentIn_eq_image hx ▸ mem_image_of_mem Subtype.val hu
    exact disjoint_left.mp dis mem ht
  rw [connectedComponent_eq_iInter_isClopen] at no
  have compact := (closed.preimage (continuous_subtype_val (p := (· ∈ K)))).isCompact
  obtain ⟨s, hs⟩ := compact.elim_finite_subfamily_closed
    (fun V : {V : Set K // IsClopen V ∧ y ∈ V} ↦ V.val) (fun V ↦ V.prop.1.isClosed) no
  let V := ⋂ i ∈ s, i.val
  have cv : IsClopen V := isClopen_biInter_finset fun i _ ↦ i.prop.1
  let v := (Subtype.val : K → X)
  refine ⟨v '' V, v '' Vᶜ, cv.isClosed.isCompact.image continuous_subtype_val,
    cv.isOpen.isClosed_compl.isCompact.image continuous_subtype_val, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_val]
  · exact disjoint_compl_right.image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)
  · exact ⟨y, mem_iInter₂.mpr fun i _ ↦ i.prop.2, rfl⟩
  · apply disjoint_left.mpr; rintro _ ⟨u, hu, rfl⟩ ht; exact disjoint_left.mp hs ht hu

private lemma partition_opens {K T : Set X} (k : IsCompact K) (closed : IsClosed T) {x : X}
    (hx : x ∈ K) (sub : T ⊆ K) (dis : Disjoint (connectedComponentIn K x) T) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ K ⊆ U ∪ V ∧ x ∈ U ∧ Disjoint T U := by
  obtain ⟨H, J, hH, hJ, eq, d, xH, no⟩ := partition k closed hx dis
  obtain ⟨U, V, ou, ov, hU, jV, dj⟩ := SeparatedNhds.of_isCompact_isCompact hH hJ d
  refine ⟨U, V, ou, ov, dj, eq ▸ union_subset_union hU jV, hU xH, ?_⟩
  apply disjoint_left.mpr; intro t ht hu
  have h := eq ▸ sub ht
  exact disjoint_left.mp dj hu (jV (h.resolve_left (fun hh ↦ disjoint_left.mp no hh ht)))

omit [T2Space X] in
private lemma no_new_piece {A B : K(X)} (anc : anchored (A : Set X) B) {U V : Set X}
    (ou : IsOpen U) (ov : IsOpen V) (d : Disjoint U V) (sub : (B : Set X) ⊆ U ∪ V)
    (hit : ((B : Set X) ∩ U).Nonempty) : ((A : Set X) ∩ U).Nonempty := by
  obtain ⟨x, xb, xu⟩ := hit; obtain ⟨a, ha, mem⟩ := anc x xb
  have side := isPreconnected_connectedComponentIn.subset_or_subset ou ov d
    ((connectedComponentIn_subset (B : Set X) x).trans sub)
  have all := side.resolve_right (fun h ↦ disjoint_left.mp d xu (h (mem_connectedComponentIn xb)))
  exact ⟨a, ha, all mem⟩

/-- **The admissible intermediate compacta form a compact hyperspace.**

Fix nonempty compact endpoints $A,B$ in a Hausdorff space. Between them, the family of
all $K$ with $A\subseteq K\subseteq B$ and with every component of $K$ meeting $A$ is
compact. This assertion does not require the ambient space to be compact or metrizable.

Source: Admissible-family compactness derived here. F. Corona-Vázquez, R. A. Quiñones-Estrella,
J. Sánchez-Martínez and H. Villanueva, [*Hyperspaces $C(p,X)$ of finite graphs*](https://arxiv.org/pdf/1905.00564v1),
§2, p. 4, gives the order-arc convention for nested subcontinua only. -/
theorem compact_family (A B : K(X)) :
    IsCompact {K : K(X) | A ≤ K ∧ K ≤ B ∧ anchored (A : Set X) K} := by
  let S := {K : K(X) | A ≤ K ∧ anchored (A : Set X) K}
  have cl : IsClosed S := by
    apply isOpen_compl_iff.mp; apply isOpen_iff_mem_nhds.mpr; intro K nk
    by_cases ak : A ≤ K
    · have no : ¬ anchored (A : Set X) K := fun h ↦ nk ⟨ak, h⟩
      change ¬ ∀ x ∈ K, ∃ a ∈ A, a ∈ connectedComponentIn (K : Set X) x at no
      push Not at no; obtain ⟨x, xk, h⟩ := no
      obtain ⟨U,V,ou,ov,d,sub,xu,miss⟩ := partition_opens K.isCompact A.isCompact.isClosed xk ak
        (disjoint_left.mpr (fun a m ma ↦ h a ma m))
      have hitK : ((K : Set X) ∩ U).Nonempty := ⟨x, xk, xu⟩
      filter_upwards [(NonemptyCompacts.isOpen_subsets_of_isOpen (ou.union ov)).mem_nhds sub,
        (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen ou).mem_nhds hitK] with L cover hit
      rintro ⟨_, anc⟩
      exact (not_disjoint_iff_nonempty_inter.mpr (no_new_piece anc ou ov d cover hit)) miss
    · filter_upwards [(NonemptyCompacts.isClosed_supersets (A : Set X)).isOpen_compl.mem_nhds ak]
        with L no h
      exact no h.1
  have closed : IsClosed {K : K(X) | A ≤ K ∧ K ≤ B ∧ anchored (A : Set X) K} := by
    convert (isClosed_Iic (a := B)).inter cl using 1; ext L; exact and_left_comm
  exact (NonemptyCompacts.isCompact_subsets_of_isCompact B.isCompact).of_isClosed_subset closed
    (fun _ h ↦ h.2.1)

/-- **Strict interpolation between anchored compacta.**

If $A\subseteq K\subsetneq L$ are nonempty compacta in a Hausdorff space and every
component of both $K$ and $L$ meets $A$, there is a nonempty compact $M$ strictly between
$K$ and $L$ whose components also all meet $A$.

Source: Anchored interpolation derived here. For the classical nested-subcontinuum
order-arc statement see F. Corona-Vázquez, R. A. Quiñones-Estrella, J. Sánchez-Martínez
and H. Villanueva, [*Hyperspaces $C(p,X)$ of finite graphs*](https://arxiv.org/pdf/1905.00564v1),
§2, p. 4. -/
theorem intermediate {A K L : K(X)} (ak : A ≤ K) (kl : K < L) (k : anchored (A : Set X) K)
    (l : anchored (A : Set X) L) : ∃ M : K(X), K < M ∧ M < L ∧ anchored (A : Set X) M := by
  obtain ⟨z, zl, zk⟩ := Set.exists_of_ssubset (show (K : Set X) ⊂ L from kl)
  obtain ⟨U, V, ou, ov, ku, zv, dj⟩ := K.isCompact.separation_of_notMem zk
  -- A component in this collar reaches past K but cannot reach the excluded point z.
  let E := (L : Set X) ∩ closure U
  have ec : IsCompact E := L.isCompact.inter_right isClosed_closure
  obtain ⟨x, xa, comp⟩ := l z zl
  have xe : x ∈ E := ⟨kl.le (ak xa), subset_closure (ku (ak xa))⟩
  let D := connectedComponentIn E x
  have dc : IsCompact D := by
    rw [show D = _ from connectedComponentIn_eq_image xe]; let := isCompact_iff_compactSpace.mp ec
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have more : ¬ D ⊆ (K : Set X) := by
    intro sub
    obtain ⟨H, J, hH, hJ, e, d, xH, inside⟩ := partition ec ou.isClosed_compl xe
      (disjoint_compl_right_iff_subset.mpr (sub.trans ku))
    -- H would otherwise be clopen relative to L and separate x from z.
    let O := J ∪ ((L : Set X) ∩ Uᶜ)
    have hO : IsCompact O := hJ.union (L.isCompact.inter_right ou.isClosed_compl)
    have dis : Disjoint H O := d.union_right (inside.mono_right inter_subset_right)
    obtain ⟨u, v, uo, vo, hu, hv, ds⟩ := SeparatedNhds.of_isCompact_isCompact hH hO dis
    have cover : (L : Set X) ⊆ u ∪ v := by
      intro y yl; by_cases yu : y ∈ U
      · have ey : y ∈ E := ⟨yl, subset_closure yu⟩
        exact (e ▸ ey : y ∈ H ∪ J).elim (fun a ↦ Or.inl (hu a)) (fun b ↦ Or.inr (hv (Or.inl b)))
      · exact Or.inr (hv (Or.inr ⟨yl, yu⟩))
    have side := isPreconnected_connectedComponentIn.subset_or_subset uo vo ds
      ((connectedComponentIn_subset (L : Set X) z).trans cover)
    have zv' := hv (show z ∈ O from Or.inr ⟨zl, fun h ↦ disjoint_left.mp dj h zv⟩)
    exact side.elim (fun h ↦ disjoint_left.mp ds (h (mem_connectedComponentIn zl)) zv')
      (fun h ↦ disjoint_left.mp ds (hu xH) (h comp))
  let M : K(X) := ⟨⟨(K : Set X) ∪ D, K.isCompact.union dc⟩, K.nonempty.mono subset_union_left⟩
  refine ⟨M, lt_of_le_not_ge subset_union_left (fun le ↦ more (subset_union_right.trans le)),
    lt_of_le_not_ge (union_subset kl.le
      ((connectedComponentIn_subset E x).trans inter_subset_left)) ?_, ?_⟩
  · intro le; rcases le zl with old | new
    · exact zk old
    · exact disjoint_left.mp (dj.closure_left ov) ((connectedComponentIn_subset E x new).2) zv
  · intro y hy; rcases hy with old | new
    · obtain ⟨a, ha, ca⟩ := k y old
      exact ⟨a, ha, connectedComponentIn_mono y subset_union_left ca⟩
    · have sub := isPreconnected_connectedComponentIn.subset_connectedComponentIn new
        (show D ⊆ (M : Set X) from subset_union_right)
      exact ⟨x, xa, sub (mem_connectedComponentIn xe)⟩

/-- **A connected family confined to its upper endpoint cannot acquire a new component.**

Let a continuous family of nonempty compacta in a Hausdorff space be indexed by a
preconnected space. If its values all lie inside the member $B$ and one member is $A$,
then every component of $B$ meets $A$. No monotonicity is assumed.

Source: Confined-family obstruction derived here. For order arcs of subcontinua see
F. Corona-Vázquez, R. A. Quiñones-Estrella, J. Sánchez-Martínez and H. Villanueva,
[*Hyperspaces $C(p,X)$ of finite graphs*](https://arxiv.org/pdf/1905.00564v1), §2, p. 4. -/
theorem confined {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (f : C(T, K(X)))
    (s t : T) (bound : ∀ u, f u ≤ f t) : anchored (f s : Set X) (f t) := by
  intro x hx; by_contra! miss
  obtain ⟨U,V,ou,ov,d,cover,xu,no⟩ := partition_opens (f t).isCompact (f s).isCompact.isClosed hx
    (bound s) (disjoint_left.mpr fun a h m ↦ miss a m h)
  let hit := {i : T | ((f i : Set X) ∩ U).Nonempty}
  have op : IsOpen hit :=
    (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen ou).preimage f.continuous
  have co : hitᶜ = {i : T | (f i : Set X) ⊆ V} := by
    ext i; constructor
    · intro nh a ha; exact (cover (bound i ha)).resolve_left (fun h ↦ nh ⟨a, ha, h⟩)
    · intro sub ⟨a, ha, h⟩; exact disjoint_left.mp d h (sub ha)
  have cl : IsClosed hit := isOpen_compl_iff.mp (co ▸
    (NonemptyCompacts.isOpen_subsets_of_isOpen ov).preimage f.continuous)
  have all := (show IsClopen hit from ⟨cl, op⟩).eq_univ (show hit.Nonempty from ⟨t, x, hx, xu⟩)
  obtain ⟨a, ha, hu⟩ := (show s ∈ hit from all ▸ mem_univ s); exact disjoint_left.mp no ha hu

end VietorisGrowth
