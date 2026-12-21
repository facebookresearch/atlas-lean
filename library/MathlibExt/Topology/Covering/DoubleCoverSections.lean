/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.NumberOfSheets
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Data.Set.Card
import MathlibExt.Topology.Covering.Lemmas

/-!
# Sections and components of a two-sheeted covering

For a connected nonempty base, separation of the total space trivializes a double cover over
the base itself. The result does not require local path connectedness or Hausdorffness.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  proof of Proposition 3.25, pp. 234–235, for the orientation cover of a connected manifold.
  §1.3, Proposition 1.32, p. 61, gives the sheet count as a subgroup index for a path-connected
  covering of a path-connected base. Page numbers here are those of the online edition.
-/

public noncomputable section

open Set Topology Function

namespace IsCoveringMap.DoubleCover

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **Continuous sections of a projection.**
For a map $p:E\to X$ between topological spaces, a continuous section is a continuous map
$s:X\to E$ satisfying $p(s(x))=x$ for every $x\in X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 235, for the projection of local homology classes. The formulation
for an arbitrary map of spaces is used here. -/
abbrev Sections (p : E → X) := {s : C(X, E) // RightInverse s p}

private lemma clopen_image (hp : IsCoveringMap p) (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
    {U : Set E} (hU : IsClopen U) : IsClopen (p '' U) := by
  have hproper := hp.isProperMap_iff_finite_preimage_singleton.mpr (fun x =>
    finite_of_ncard_ne_zero ((h₂ x).trans_ne (by decide : 2 ≠ 0)))
  exact ⟨hproper.isClosedMap U hU.isClosed, hp.isOpenMap U hU.isOpen⟩

private lemma section_range (hp : IsCoveringMap p) (s : Sections p) : IsClopen (range s.val) := by
  have he : p ∘ (s.val ∘ p) = p ∘ id := funext fun y => s.property _
  have eq : range s.val = {y | (s.val ∘ p) y = id y} := by
    ext y; exact ⟨fun ⟨x, h⟩ => h ▸ congrArg s.val (s.property x), fun h => ⟨p y, h⟩⟩
  rw [eq]
  exact ⟨hp.isSeparatedMap.isClosed_eqLocus (s.val.continuous.comp hp.continuous) continuous_id he,
    hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus
      (s.val.continuous.comp hp.continuous) continuous_id he⟩

private lemma not_preconnected_of_section [Nonempty X] (hp : IsCoveringMap p)
    (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (s : Sections p) : ¬PreconnectedSpace E := by
  intro h
  let x := Classical.arbitrary X
  let y : p ⁻¹' {x} := ⟨s.val x, s.property x⟩
  obtain ⟨z, hzy, _⟩ := (Nat.card_eq_two_iff' y).mp (h₂ x)
  have hall := (section_range hp s).eq_univ (range_nonempty s.val)
  obtain ⟨w, hw⟩ := hall.ge (mem_univ z.val)
  have hx : w = x := (s.property w).symm.trans ((congrArg p hw).trans z.property)
  exact hzy (Subtype.ext (hw.symm.trans (congrArg s.val hx)))

omit [TopologicalSpace E] [TopologicalSpace X] in
private lemma unique_in_piece {U : Set E} (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
    (other : p '' Uᶜ = univ) : Injective (U.domRestrict p) := by
  intro a b hab
  obtain ⟨c, hc, hpc⟩ := other.ge (mem_univ (p a.val))
  let z : p ⁻¹' {p a.val} := ⟨c, hpc⟩
  have eq := (Nat.card_eq_two_iff' z).mp (h₂ (p a.val))
  have ha : (⟨a.val, rfl⟩ : p ⁻¹' {p a.val}) ≠ z := fun h =>
    hc ((show a.val = c from congrArg Subtype.val h) ▸ a.property)
  have hb : (⟨b.val, hab.symm⟩ : p ⁻¹' {p a.val}) ≠ z := fun h =>
    hc ((show b.val = c from congrArg Subtype.val h) ▸ b.property)
  exact Subtype.ext (congrArg (fun w : p ⁻¹' {p a.val} => w.val) (eq.unique ha hb))

private def pieceEquiv (hp : IsCoveringMap p) (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
    {U : Set E} (ho : IsOpen U) (h : p '' U = univ) (hc : p '' Uᶜ = univ) : U ≃ₜ X :=
  let f := U.domRestrict p
  let e := Equiv.ofBijective f ⟨unique_in_piece h₂ hc, fun x => by
    obtain ⟨y, hy, he⟩ := h.ge (mem_univ x); exact ⟨⟨y, hy⟩, he⟩⟩
  e.toHomeomorphOfContinuousOpen (hp.continuous.comp continuous_subtype_val)
    (hp.isOpenMap.comp ho.isOpenMap_subtype_val)

private lemma split_of_separation [PreconnectedSpace X] (hp : IsCoveringMap p)
    (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (hd : ¬PreconnectedSpace E) :
    ∃ e : E ≃ₜ X × Bool, ∀ y, (e y).1 = p y := by
  classical
  rw [preconnectedSpace_iff_clopen] at hd
  push Not at hd
  obtain ⟨U, hU, hne, hnu⟩ := hd
  have h0 : p '' U = univ := (clopen_image hp h₂ hU).eq_univ (hne.image p)
  have hne' : (Uᶜ).Nonempty := nonempty_iff_ne_empty.mpr (by simpa using hnu)
  have h1 : p '' Uᶜ = univ := (clopen_image hp h₂ hU.compl).eq_univ (hne'.image p)
  let e0 := pieceEquiv hp h₂ hU.isOpen h0 h1
  let e1 := pieceEquiv hp h₂ hU.compl.isOpen h1 (by simpa using h0)
  let f : X × Bool → E := fun (x, b) => if b then (e0.symm x).val else (e1.symm x).val
  have cont : Continuous f := continuous_prod_of_discrete_right.mpr fun b => by
    cases b
    · exact continuous_subtype_val.comp e1.symm.continuous
    · exact continuous_subtype_val.comp e0.symm.continuous
  refine ⟨{
    toFun := fun y => (p y, U.boolIndicator y)
    invFun := f
    continuous_toFun := hp.continuous.prodMk ((continuous_boolIndicator_iff_isClopen U).2 hU)
    continuous_invFun := cont
    left_inv := ?_
    right_inv := ?_ }, fun _ => rfl⟩
  · intro y
    change f (p y, U.boolIndicator y) = y
    by_cases hy : y ∈ U
    · rw [(U.mem_iff_boolIndicator y).mp hy]
      exact congrArg Subtype.val (e0.symm_apply_apply ⟨y, hy⟩)
    · rw [(U.notMem_iff_boolIndicator y).mp hy]
      exact congrArg Subtype.val (e1.symm_apply_apply ⟨y, hy⟩)
  · rintro ⟨x, b⟩; cases b
    · exact Prod.ext (e1.apply_symm_apply x)
        ((U.notMem_iff_boolIndicator _).mp (e1.symm x).property)
    · exact Prod.ext (e0.apply_symm_apply x) ((U.mem_iff_boolIndicator _).mp (e0.symm x).property)

/-- **When a two-sheeted covering has a section.**
Let $p:E\to X$ be a two-sheeted covering of a nonempty connected space $X$. The following
are equivalent: $p$ has a continuous section; $E$ is disconnected; there is a homeomorphism
$h:E\to X\times\{0,1\}$ with first coordinate $p$, where $\{0,1\}$ is discrete.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Proposition 3.25, pp. 234–235, for the orientation cover of a
connected manifold. The criterion for arbitrary two-sheeted coverings is derived here. -/
theorem section_iff_split [ConnectedSpace X] (hp : IsCoveringMap p)
    (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2) :
    (Nonempty (Sections p) ↔ ¬PreconnectedSpace E) ∧
      (¬PreconnectedSpace E ↔ ∃ e : E ≃ₜ X × Bool, ∀ y, (e y).1 = p y) := by
  have sec (e : E ≃ₜ X × Bool) (h : ∀ y, (e y).1 = p y) : Nonempty (Sections p) := by
    refine ⟨⟨⟨fun x => e.symm (x, false),
      e.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      fun x => (h _).symm.trans (congrArg Prod.fst (e.apply_symm_apply (x, false)))⟩⟩
  have d := split_of_separation hp h₂
  have f := not_preconnected_of_section hp h₂
  exact ⟨⟨fun ⟨s⟩ => f s, fun h => (d h).elim sec⟩, ⟨d, fun ⟨e, h⟩ => (sec e h).elim f⟩⟩

private lemma componentCount [ConnectedSpace X] (e : E ≃ₜ X × Bool) :
    Nat.card (ConnectedComponents E) = 2 := by
  let f : E → Bool := fun y => (e y).2
  let U (b : Bool) := f ⁻¹' {b}
  have ho (b : Bool) : IsClopen (U b) :=
    (isClopen_discrete _).preimage (continuous_snd.comp e.continuous)
  have disj : Pairwise (Function.onFun Disjoint U) := fun _ _ h =>
    (Set.disjoint_singleton.mpr h).preimage f
  have hu : ⋃ b, U b = univ := eq_univ_of_forall fun y => mem_iUnion.mpr ⟨f y, rfl⟩
  have hc (b : Bool) : IsConnected (U b) := by
    have eq : U b = range (fun x : X => e.symm (x, b)) := by
      ext y
      change (e y).2 = b ↔ _
      exact ⟨fun h => ⟨(e y).1, e.injective ((e.apply_symm_apply _).trans (Prod.ext rfl h.symm))⟩,
        fun ⟨x, hx⟩ => hx ▸ congrArg Prod.snd (e.apply_symm_apply (x, b))⟩
    rw [eq]
    exact isConnected_range (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
  exact (Nat.card_congr (ConnectedComponents.equivOfIsClopenOfIsConnected ho disj hu hc)).trans
    (by simp)

/-- **Sections and the two connected components of a double cover.**
A two-sheeted cover of a nonempty connected base has a continuous section exactly when its
total space has two connected components. This counts connected components, not path components.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Proposition 3.25 and its proof, pp. 234–235, for orientability of a
connected manifold and its orientation cover. The covering-space statement is derived here. -/
theorem section_iff_two_components [ConnectedSpace X] (hp : IsCoveringMap p)
    (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2) :
    Nonempty (Sections p) ↔ Nat.card (ConnectedComponents E) = 2 := by
  obtain ⟨hs, ht⟩ := section_iff_split hp h₂
  refine ⟨fun s => ?_, fun h => hs.mpr (fun he => ?_)⟩
  · obtain ⟨e, _⟩ := ht.mp (hs.mp s)
    exact componentCount e
  · obtain ⟨a, b, hab, _⟩ := Nat.card_eq_two_iff.mp h
    exact hab (Subsingleton.elim a b)

/-- **Determination of sections of a split double cover by one value.**
For a two-sheeted covering of a nonempty connected space admitting a continuous section,
evaluation at any base point is a bijection from all continuous sections to that fibre.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Proposition 3.25, p. 235, for the two orientations of a connected
orientable manifold. The evaluation bijection for a split double cover is derived here. -/
theorem bijective_section_evaluation [ConnectedSpace X] (hp : IsCoveringMap p)
    (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (hs : Nonempty (Sections p)) (x : X) :
    Bijective (fun s : Sections p => (⟨s.val x, s.property x⟩ : p ⁻¹' {x})) := by
  obtain ⟨e, he⟩ := (section_iff_split hp h₂).2.mp ((section_iff_split hp h₂).1.mp hs)
  constructor
  · intro a b h
    apply Subtype.ext; apply ContinuousMap.ext
    exact congrFun (hp.eq_of_comp_eq a.val.continuous b.val.continuous
      (funext fun y => (a.property y).trans (b.property y).symm) x (congrArg Subtype.val h))
  · intro z
    let b := (e z.val).2
    let s : C(X, E) := ⟨fun y => e.symm (y, b),
      e.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have sec : RightInverse s p := fun y =>
      (he _).symm.trans (congrArg Prod.fst (e.apply_symm_apply _))
    refine ⟨⟨s, sec⟩, Subtype.ext (e.injective ?_)⟩
    exact (e.apply_symm_apply (x, b)).trans (Prod.ext ((he z.val).trans z.property).symm rfl)

/-- **Number of sections of a split double cover.**
If a two-sheeted covering of a nonempty connected base admits a continuous section, then it
has precisely two continuous sections.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Proposition 3.25, p. 235, for the two orientations of a connected
orientable manifold. The count for general two-sheeted coverings with a section is derived here. -/
theorem card_sections [ConnectedSpace X] (hp : IsCoveringMap p)
    (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (hs : Nonempty (Sections p)) :
    Nat.card (Sections p) = 2 := by
  let x := Classical.arbitrary X
  exact (Nat.card_congr (Equiv.ofBijective _ (bijective_section_evaluation hp h₂ hs x))).trans
    (h₂ x)

/-- **Splitting when the fundamental group has no subgroup of index two.**
Let $p:E\to X$ be a two-sheeted covering, with $X$ nonempty and connected and $E$ locally
path connected. If the fundamental group at $x\in X$ has no subgroup of index two, then $p$
admits a continuous section.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Proposition 3.25, pp. 234–235, for the orientation cover of a
connected manifold. The statement for a supplied two-sheeted cover is derived here. -/
theorem section_of_no_index_two [ConnectedSpace X] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (h₂ : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (x : X)
    (hn : ∀ H : Subgroup (FundamentalGroup X x), H.index ≠ 2) : Nonempty (Sections p) := by
  apply (section_iff_split hp h₂).1.mpr
  intro h
  obtain ⟨z, _, _, _⟩ := Nat.card_eq_two_iff.mp (h₂ x)
  have : ConnectedSpace E := { toPreconnectedSpace := h, toNonempty := ⟨z.val⟩ }
  have : PathConnectedSpace E := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact hn _ ((hp.natCard_fiber_eq_index z).symm.trans (h₂ x))

end IsCoveringMap.DoubleCover
