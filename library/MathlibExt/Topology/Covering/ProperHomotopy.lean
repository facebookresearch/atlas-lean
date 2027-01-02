/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.Lemmas

/-!
# Proper homotopies on universal covers

To control an entire lifted cylinder, follow its projected tracks backwards from a variable
time. Their endpoints and starting sheets form a closed pullback over a compact parameter
space. This avoids assuming the covering projections themselves are proper.
-/

public noncomputable section

open Function ContinuousMap Topology Set Filter Metric
open scoped unitInterval

namespace CoverProperHomotopy

variable {A B X Y E D : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace D]
  {q : D → Y}

private abbrev Tracks (q : D → Y) (H : C(I × X, Y)) :=
  {z : (I × X) × D // H z.1 = q z.2}

private def returnPath (q : D → Y) (H : C(I × X, Y)) (a : I) : C(I × Tracks q H, Y) :=
  ⟨fun z ↦ H (Icc.convexComb z.2.val.1.1 a z.1, z.2.val.1.2), by fun_prop⟩

private abbrev sheet (q : D → Y) (H : C(I × X, Y)) : C(Tracks q H, D) :=
  ⟨fun z ↦ z.val.2, by fun_prop⟩

private theorem return_zero (q : D → Y) (H : C(I × X, Y)) (a : I) (z : Tracks q H) :
    returnPath q H a (0, z) = q (sheet q H z) := by
  change H (Icc.convexComb _ _ 0, _) = _; rw [Icc.convexComb_zero]; exact z.property

private def back (hq : IsCoveringMap q) (H : C(I × X, Y)) (a : I) : C(Tracks q H, D) :=
  (hq.liftHomotopy (returnPath q H a) (sheet q H) (return_zero q H a)).curry 1

private theorem back_lift (hq : IsCoveringMap q) (H : C(I × X, Y)) (a : I)
    (L : C(I × A, D)) (p : C(A, X)) (hL : ∀ t z, q (L (t, z)) = H (t, p z)) (t : I) (z : A) :
    back hq H a ⟨((t, p z), L (t, z)), (hL t z).symm⟩ = L (a, z) := by
  let u : Tracks q H := ⟨((t, p z), L (t, z)), (hL t z).symm⟩
  let K := hq.liftHomotopy (returnPath q H a) (sheet q H) (return_zero q H a)
  have eq : (fun s : I ↦ K (s, u)) = fun s ↦ L (Set.Icc.convexComb t a s, z) := by
    refine hq.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
    · funext s
      exact (congrFun (hq.liftHomotopy_lifts _ _ (return_zero q H a)) (s, u)).trans (hL _ _).symm
    · rw [Set.Icc.convexComb_zero]; exact hq.liftHomotopy_zero _ _ (return_zero q H a) u
  change K (1, u) = L (a, z)
  simpa only [Set.Icc.convexComb_one] using congrFun eq 1

/-- **A compact family of projected paths preserves joint properness of a lifted homotopy.**
Let a cylinder map $L:I\times A\\to D$ project through a covering $q:D\\to Y$ to paths
$H(t,p(z))$ parametrized by a compact Hausdorff space $X$, with Hausdorff base $Y$. Then
$L$ is proper as a map on the entire cylinder if and only if its slice at one prescribed
time is proper. Neither $A$ nor $D$ needs to be compact; the covering can have infinitely
many sheets. No freeness, simple connectivity or CW structure is assumed.

Source: Derived for the universal-cover problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.H, Exercise 4, p. 336. Homotopy lifting is Proposition 1.30, p. 60. -/
theorem cylinder_iff [CompactSpace X] [T2Space X] [T2Space Y] (hq : IsCoveringMap q)
    (H : C(I × X, Y)) (p : C(A, X)) (L : C(I × A, D))
    (hL : ∀ t z, q (L (t, z)) = H (t, p z)) (a : I) :
    IsProperMap L ↔ IsProperMap (fun z ↦ L (a, z)) := by
  constructor
  · intro h
    exact h.comp (((isProperMap_const (X := PUnit.{1}) a).prodMap isProperMap_id).comp
      (Homeomorph.punitProd A).symm.isProperMap)
  · intro h
    let _ : T2Space D := hq.t2Space
    let M : C(I × A, Tracks q H) := ⟨fun z ↦ ⟨((z.1, p z.2), L z), (hL z.1 z.2).symm⟩,
      by fun_prop⟩
    have ini : IsProperMap ((back hq H a) ∘ M) := by
      have e : (back hq H a) ∘ M = fun z : I × A ↦ L (a, z.2) :=
        funext fun z ↦ back_lift hq H a L p hL z.1 z.2
      rw [e]; exact h.comp isProperMap_snd_of_compactSpace
    have hm := isProperMap_of_comp_of_t2 M.continuous (back hq H a).continuous ini
    have cl : IsClosed {z : (I × X) × D | H z.1 = q z.2} :=
      isClosed_eq (H.continuous.comp continuous_fst) (hq.continuous.comp continuous_snd)
    exact (isProperMap_snd_of_compactSpace.comp cl.isProperMap_subtypeVal).comp hm

/-- **Starting points of lifted tracks meeting a compact set form a compact set.**
Suppose a covering of a Hausdorff space carries a lifted cylinder whose projected paths
factor through a compact Hausdorff parameter space. If a single time slice is proper,
then the starting parameters whose tracks meet a given compact set form a compact set.
The time of the hit may vary with the starting parameter.

Source: Derived here for the proper universal-cover equivalences posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §3.H, Exercise 4, p. 336. -/
theorem compact_hits [CompactSpace X] [T2Space X] [T2Space Y] (hq : IsCoveringMap q)
    (H : C(I × X, Y)) (p : C(A, X)) (L : C(I × A, D))
    (hL : ∀ t z, q (L (t, z)) = H (t, p z)) (a : I) (ha : IsProperMap fun z ↦ L (a, z))
    {K : Set D} (hK : IsCompact K) : IsCompact {z | ∃ t, L (t, z) ∈ K} := by
  have h := (((cylinder_iff hq H p L hL a).mpr ha).isCompact_preimage hK).image continuous_snd
  convert! h using 1; ext z; constructor
  · rintro ⟨t, ht⟩; exact ⟨(t, z), ht, rfl⟩
  · rintro ⟨⟨t, z⟩, ht, rfl⟩; exact ⟨t, ht⟩

/- A proper homotopy here means an ordinary homotopy with a proper *uncurried* map. -/
def ProperlyHomotopic (f g : C(A, B)) : Prop := ∃ H : f.Homotopy g, IsProperMap H

private theorem proper_symm {f g : C(A, B)} : ProperlyHomotopic f g → ProperlyHomotopic g f := by
  rintro ⟨H, h⟩
  exact ⟨H.symm, h.comp (unitInterval.symmHomeomorph.isProperMap.prodMap isProperMap_id)⟩

private theorem proper_pre {f g : C(A, B)} (h : ProperlyHomotopic f g) (k : C(X, A))
    (hk : IsProperMap k) : ProperlyHomotopic (f.comp k) (g.comp k) := by
  obtain ⟨H, hH⟩ := h; exact ⟨H.compContinuousMap k, hH.comp (isProperMap_id.prodMap hk)⟩

private theorem proper_post {f g : C(A, B)} (h : ProperlyHomotopic f g) (k : C(B, X))
    (hk : IsProperMap k) : ProperlyHomotopic (k.comp f) (k.comp g) := by
  obtain ⟨H, hH⟩ := h; exact ⟨(Homotopy.refl k).comp H, hk.comp hH⟩

private theorem proper_trans [T2Space B] {f g k : C(A, B)} (h : ProperlyHomotopic f g)
    (j : ProperlyHomotopic g k) : ProperlyHomotopic f k := by
  obtain ⟨H, hH⟩ := h; obtain ⟨J, hJ⟩ := j
  refine ⟨H.trans J, isProperMap_iff_ultrafilter_of_t2.mpr ⟨(H.trans J).continuous, ?_⟩⟩
  intro F y hy
  let left : I → I := fun t ↦ Set.projIcc 0 1 zero_le_one (2 * t)
  let right : I → I := fun t ↦ Set.projIcc 0 1 zero_le_one (2 * t - 1)
  have hl : Continuous left := by dsimp [left]; fun_prop
  have hr : Continuous right := by dsimp [right]; fun_prop
  rcases F.mem_or_compl_mem {z : I × A | (z.1 : ℝ) ≤ 1 / 2} with l | r
  · have he : (H.trans J : I × A → B) =ᶠ[F] H ∘ Prod.map left id := by
      filter_upwards [l] with z hz
      rw [Homotopy.trans_apply, dite_eq_left (show (z.1 : ℝ) ≤ 1 / 2 from hz)]
      change H (_, _) = H (Set.projIcc _ _ _ _, _); congr 2; symm; exact Set.projIcc_of_mem _ _
    exact (isProperMap_iff_ultrafilter_of_t2.mp (hH.comp (hl.isProperMap.prodMap isProperMap_id))).2
      (hy.congr' he)
  · have he : (H.trans J : I × A → B) =ᶠ[F] J ∘ Prod.map right id := by
      filter_upwards [r] with z hz
      rw [Homotopy.trans_apply, dite_eq_right (show ¬ (z.1 : ℝ) ≤ 1 / 2 from hz)]
      change J (_, _) = J (Set.projIcc _ _ _ _, _); congr 2; symm; exact Set.projIcc_of_mem _ _
    exact (isProperMap_iff_ultrafilter_of_t2.mp (hJ.comp (hr.isProperMap.prodMap isProperMap_id))).2
      (hy.congr' he)

variable {p : E → X}

private abbrev dm (d : deck p) : C(E, E) := .ofClass (d : E ≃ₜ E)

-- A lifted self-homotopy ends at some deck map. Properness comes from *that* endpoint,
-- independently of whether the map from which we started was known to be proper.
private lemma correct [CompactSpace X] [T2Space X] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (hp : IsCoveringMap p) {u : C(X, X)} (H : u.Homotopy (.id X))
    (U : C(E, E)) (hU : ∀ z, p (U z) = u (p z)) :
    ∃ d : deck p, ProperlyHomotopic U (dm d) ∧ IsProperMap U := by
  let P : C(E, X) := ⟨p, hp.continuous⟩
  let J := H.compContinuousMap P
  have h₀ (z : E) : J (0, z) = p (U z) := (H.apply_zero _).trans (hU z).symm
  let L := hp.liftHomotopy J.toContinuousMap U h₀
  have proj (t : I) (z : E) : p (L (t, z)) = H (t, p z) :=
    congrFun (hp.liftHomotopy_lifts J.toContinuousMap U h₀) (t, z)
  have endp (z : E) : p (L (1, z)) = p z := (proj 1 z).trans (H.apply_one _)
  let z := Classical.arbitrary E
  obtain ⟨d, hd⟩ := hp.exists_deck_smul_eq (endp z).symm
  have eq : (fun w ↦ L (1, w)) = (d : E ≃ₜ E) := hp.eq_of_comp_eq (by fun_prop) d.val.continuous
    (funext fun w ↦ (endp w).trans (deck.proj_smul d w).symm) z hd.symm
  have hL := (cylinder_iff hp H.toContinuousMap P L proj 1).mpr (eq ▸ d.val.isProperMap)
  have start : U = L.curry 0 := ContinuousMap.ext fun w ↦ (hp.liftHomotopy_zero _ _ h₀ w).symm
  exact ⟨d, ⟨⟨L, hp.liftHomotopy_zero _ _ h₀, congrFun eq⟩, hL⟩, start ▸
    (cylinder_iff hp H.toContinuousMap P L proj 0).mp hL⟩

/-- **A lift of a homotopy equivalence of compact bases admits a proper homotopy inverse.**
For universal covers of compact Hausdorff, locally path-connected spaces, fix a homotopy
equivalence downstairs and a forward lift upstairs. This lift and a lift of the specified
inverse are proper, and the two compositions are homotopic to the identities by maps proper
on the entire cylinders. The inverse lift may need a deck correction; its value at an
independently chosen point is not prescribed.

Source: The finite connected CW case is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.H, Exercise 4, p. 336. The compact-base form with prescribed forward lift is
derived here; ordinary lifting of a homotopy equivalence is posed in §1.3, Exercise 8, p. 79. -/
theorem inverse_of_lift [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    [SimplyConnectedSpace E] [SimplyConnectedSpace D] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (e : X ≃ₕ Y) (F : C(E, D)) (hF : ∀ z, q (F z) = e (p z)) :
    IsProperMap F ∧ ∃ G : C(D, E), (∀ b, p (G b) = e.symm (q b)) ∧ IsProperMap G ∧
      ProperlyHomotopic (G.comp F) (.id E) ∧ ProperlyHomotopic (F.comp G) (.id D) := by
  let _ := hp.locallyPathConnectedSpace; let _ := hq.locallyPathConnectedSpace
  let _ := hp.t2Space; let _ := hq.t2Space
  let a := Classical.arbitrary E
  obtain ⟨a', ha'⟩ : e.symm (e (p a)) ∈ range p := hp.isClopen_range.connectedComponent_subset
    (mem_range_self a) (pathComponent_subset_component _ ⟨(e.left_inv.some.evalAt (p a)).symm⟩)
  obtain ⟨G, ⟨_, hG⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    (e.invFun.comp ⟨q, hq.continuous⟩) (F a) a' (ha'.trans (congrArg e.symm (hF a)).symm)
  obtain ⟨d, K, hGF⟩ := correct hp e.left_inv.some (G.comp F) fun z ↦
    (congrFun hG _).trans (congrArg e.symm (hF z))
  obtain ⟨c, M, hFG⟩ := correct hq e.right_inv.some (F.comp G) fun z ↦
    (hF _).trans (congrArg e (congrFun hG z))
  have pf := isProperMap_of_comp_of_t2 F.continuous G.continuous hGF
  have pg := isProperMap_of_comp_of_t2 G.continuous F.continuous hFG
  let L := (dm d⁻¹).comp G
  let R := G.comp (dm c⁻¹)
  have pl : IsProperMap L := (d⁻¹ : deck p).val.isProperMap.comp pg
  have pr : IsProperMap R := pg.comp (c⁻¹ : deck q).val.isProperMap
  have hl : ProperlyHomotopic (L.comp F) (.id E) := by
    have idl : (dm d⁻¹).comp (dm d) = .id E := by ext z; exact inv_smul_smul d z
    exact idl ▸ proper_post K (dm d⁻¹) (d⁻¹ : deck p).val.isProperMap
  have hr : ProperlyHomotopic (F.comp R) (.id D) := by
    have idr : (dm c).comp (dm c⁻¹) = .id D := by ext z; exact smul_inv_smul c z
    exact idr ▸ proper_pre M (dm c⁻¹) (c⁻¹ : deck q).val.isProperMap
  have lr : ProperlyHomotopic L R := proper_trans
    (proper_post (proper_symm hr) L pl) (proper_pre hl R pr)
  exact ⟨pf, L, fun z ↦ (deck.proj_smul d⁻¹ _).trans (congrFun hG z), pl, hl,
    proper_trans (proper_post lr F pf) hr⟩

/-- **Universal covers of compact homotopy-equivalent bases have the same proper homotopy type.**
Let two connected compact Hausdorff, locally path-connected bases be homotopy equivalent,
and choose a point on each universal cover above corresponding basepoints. The forward
map can be lifted with this prescribed value; the lift and a lift of the inverse are proper.
There are homotopies from both composites to the identities that are jointly proper.
The required properness is for both time and the starting point together.

Source: The finite connected CW case is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.H, Exercise 4, p. 336. This compact-base version keeps track of the chosen lift. -/
theorem based [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    [SimplyConnectedSpace E] [SimplyConnectedSpace D] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (e : X ≃ₕ Y) (a : E) (b : D) (hb : q b = e (p a)) :
    ∃ F : C(E, D), F a = b ∧ (∀ z, q (F z) = e (p z)) ∧ IsProperMap F ∧
      ∃ G : C(D, E), (∀ z, p (G z) = e.symm (q z)) ∧ IsProperMap G ∧
        ProperlyHomotopic (G.comp F) (.id E) ∧ ProperlyHomotopic (F.comp G) (.id D) := by
  let _ := hp.locallyPathConnectedSpace
  obtain ⟨F, ⟨ha, hF⟩, _⟩ := hq.existsUnique_continuousMap_lifts
    (e.toFun.comp ⟨p, hp.continuous⟩) a b hb
  exact ⟨F, ha, congrFun hF, inverse_of_lift hp hq e F (congrFun hF)⟩

private theorem finite_base (X : Type*) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)] :
    CompactSpace X ∧ LocallyPathConnectedSpace X := by
  let C := (univ : Set X)
  let idx := Σ n, RelCWComplex.cell C n
  let disk (i : idx) := Metric.closedBall (0 : Fin i.1 → ℝ) 1
  let _ : Finite idx := RelCWComplex.finite_cells_of_finite (C := C)
  let _ (i : idx) : CompactSpace (disk i) := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let _ (i : idx) : LocallyPathConnectedSpace (disk i) :=
    (convex_closedBall (0 : Fin i.1 → ℝ) 1).locallyPathConnectedSpace
  let m (z : Σ i : idx, disk i) : X := RelCWComplex.map z.1.1 z.1.2 z.2.val
  have hc : Continuous m := continuous_sigma fun i ↦
    continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn (C := C) i.1 i.2)
  have sur : Surjective m := by
    intro x
    have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell C n), CWComplex.closedCell n j := by
      rw [CWComplex.union]; exact mem_univ x
    obtain ⟨n, j, y, hy, he⟩ := (show ∃ n, ∃ j : RelCWComplex.cell C n,
        x ∈ CWComplex.closedCell n j from by simpa only [mem_iUnion] using hx)
    exact ⟨⟨⟨n, j⟩, ⟨y, hy⟩⟩, he⟩
  exact ⟨sur.compactSpace hc, (hc.isClosedMap.isQuotientMap hc sur).locallyPathConnectedSpace⟩

/-- **Universal covers of homotopy-equivalent finite CW spaces are proper homotopy equivalent.**
For two finite connected Hausdorff CW spaces, a homotopy equivalence downstairs lifts to
proper maps upstairs whose composites are properly homotopic to the identities. No finite
sheet number is required. Compactness and local path connectivity of the bases follow from
the finite family of characteristic disks; neither is an extra assumption on the CW spaces.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.H, Exercise 4, p. 336. -/
theorem finite_cw [T2Space X] [T2Space Y]
    [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)]
    [CWComplex (univ : Set Y)] [CWComplex.Finite (univ : Set Y)] [PreconnectedSpace Y]
    [SimplyConnectedSpace E] [SimplyConnectedSpace D] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (e : X ≃ₕ Y) : ∃ (F : C(E, D)) (G : C(D, E)),
      (∀ z, q (F z) = e (p z)) ∧ (∀ z, p (G z) = e.symm (q z)) ∧
      IsProperMap F ∧ IsProperMap G ∧ ProperlyHomotopic (G.comp F) (.id E) ∧
      ProperlyHomotopic (F.comp G) (.id D) := by
  obtain ⟨_, _⟩ := finite_base X; obtain ⟨_, _⟩ := finite_base Y
  let a := Classical.arbitrary E
  obtain ⟨b, hb⟩ := hq.surjective (e (p a))
  obtain ⟨F, _, hF, pf, G, hG, pg, L, R⟩ := based hp hq e a b hb
  exact ⟨F, G, hF, hG, pf, pg, L, R⟩

end CoverProperHomotopy
