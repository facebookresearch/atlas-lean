/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Metric
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Radon
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Distinct distances in convex polygons (Erdős problem 93)

Cut the polygon along a diameter. For a chord `AB` bounding one of the resulting arcs,
compare the angles at `A` and `X` in each triangle `ABX`. The difference is nonpositive
exactly when replacing `A` by `X` does not lengthen the chord. We control the *sum* of
these differences at the two ends, allowing different test points. Removing the first
vertex makes the bound on this sum strict, so from then on we can shorten the chord at
one end or the other. Counting the available lengths on each side of the diameter gives
the result, since the two sides cannot both have a tie at the first step.

The proof is derived here. Statement provenance: UnsolvedMath, record UM-30006718 (`EP-93`),
ulamai/UnsolvedMath v1.8.0, CC BY 4.0 (not read; unverified). The original formulation also
references `ErdosProblems/93.lean` in Formal Conjectures (not read; unverified).
-/

namespace MathlibExt.Geometry.ConvexPolygonDistinctDistancesErdosProblem93Wanted

@[expose] public section

/-- Erdős Problem 93: `n` points of the plane forming a convex polygon (in convex position: none
lies in the convex hull of the others) determine at least `⌊n / 2⌋` distinct distances
(`distinctDistances`, MathlibExt). -/
def convexPositionDistinctDistances : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    ConvexIndependent ℝ (fun x : A => (x : EuclideanSpace ℝ (Fin 2))) →
      A.card / 2 ≤ distinctDistances A

end

open Finset EuclideanGeometry
open scoped EuclideanSpace Module.Oriented.Arbitrary

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} {p : ι → Plane} {a b x y : ι}

private lemma noncol (hp : ConvexIndependent ℝ p) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    ¬Collinear ℝ {p a, p b, p x} := by
  have aux {i j k : ι} (h : Wbtw ℝ (p i) (p j) (p k)) : j = i ∨ j = k := by
    apply hp {i, k}
    rw [Set.image_pair, convexHull_pair]
    exact h.mem_segment
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h <;> have := aux h <;> grind

private def Cross (A B X Y : Plane) : Prop :=
  ∃ q, Sbtw ℝ A q B ∧ Sbtw ℝ X q Y

private lemma Cross.split {A B X Y : Plane} (h : Cross A B X Y) :
    ∠ A X Y + ∠ Y X B = ∠ A X B := by
  obtain ⟨q, hab, hxy⟩ := h
  rw [← hxy.angle_eq_right A, ← hxy.angle_eq_left B]
  exact angle_add_angle_eq_of_sbtw hab

private lemma Cross.side {A B X Y : Plane} (h : Cross A X B Y) :
    (∡ A B X).sign = (∡ A B Y).sign := by
  obtain ⟨q, hax, hby⟩ := h
  rw [← hax.oangle_sign_eq_left B, hby.oangle_eq_right]

private lemma Cross.opposite {A B X Y : Plane} (h : Cross A B X Y) :
    (∡ A B X).sign = -(∡ A B Y).sign := by
  obtain ⟨q, hab, hxy⟩ := h
  rw [← hab.symm.oangle_eq_left, ← hab.symm.oangle_eq_left,
    oangle_swap₁₃_sign, hxy.symm.oangle_sign_eq B]

private lemma partition_four (I : Set (Fin 4)) (h : ∀ i, ¬I ⊆ {i}) (h' : ∀ i, ¬Iᶜ ⊆ {i})
    (h0 : 0 ∈ I) :
    (I ⊆ {0, 1} ∧ Iᶜ ⊆ {2, 3}) ∨ (I ⊆ {0, 2} ∧ Iᶜ ⊆ {1, 3}) ∨
      (I ⊆ {0, 3} ∧ Iᶜ ⊆ {1, 2}) := by
  have cover (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun h i ↦ by
      fin_cases i
      exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩
  simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
    cover] at h h' ⊢
  grind

/- Radon gives intersecting convex hulls. Neither part is a singleton, and the
intersection point cannot be a vertex, so two open segments cross. -/
private lemma quadrangle_aux {g : Fin 4 → Plane} (hg : ConvexIndependent ℝ g) :
    Cross (g 0) (g 1) (g 2) (g 3) ∨ Cross (g 0) (g 2) (g 1) (g 3) ∨
      Cross (g 0) (g 3) (g 1) (g 2) := by
  have hdep : ¬AffineIndependent ℝ g := by
    apply (finrank_vectorSpan_le_iff_not_affineIndependent ℝ g (n := 2) (by simp)).mp
    simpa [Plane] using (vectorSpan ℝ (Set.range g)).finrank_le
  obtain ⟨J, q, hq, hq'⟩ := Convex.radon_partition hdep
  obtain ⟨I, h0, hi, hi'⟩ : ∃ I : Set (Fin 4), 0 ∈ I ∧ q ∈ convexHull ℝ (g '' I) ∧
      q ∈ convexHull ℝ (g '' Iᶜ) := by
    by_cases hj : 0 ∈ J
    · exact ⟨J, hj, hq, hq'⟩
    · exact ⟨Jᶜ, hj, hq', by simpa⟩
  have hne (i) : q ≠ g i := by
    intro e
    exact hg _ i (e ▸ hi' : g i ∈ convexHull ℝ (g '' Iᶜ)) (hg I i (e ▸ hi))
  have many {s : Set (Fin 4)} (hs : q ∈ convexHull ℝ (g '' s)) (i) (h : s ⊆ {i}) : False := by
    have := convexHull_mono (Set.image_mono h) hs
    rw [Set.image_singleton, convexHull_singleton] at this
    exact hne i this
  have pair {s : Set (Fin 4)} (hs : q ∈ convexHull ℝ (g '' s)) {i j} (h : s ⊆ {i, j}) :
      Sbtw ℝ (g i) q (g j) := by
    have := convexHull_mono (Set.image_mono h) hs
    rw [Set.image_pair, convexHull_pair, mem_segment_iff_wbtw] at this
    exact ⟨this, hne i, hne j⟩
  rcases partition_four I (many hi) (many hi') h0 with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · exact .inl ⟨q, pair hi h, pair hi' k⟩
  · exact .inr (.inl ⟨q, pair hi h, pair hi' k⟩)
  · exact .inr (.inr ⟨q, pair hi h, pair hi' k⟩)

private lemma quadrangle (hp : ConvexIndependent ℝ p) (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hxy : x ≠ y) :
    Cross (p a) (p b) (p x) (p y) ∨ Cross (p a) (p x) (p b) (p y) ∨
      Cross (p a) (p y) (p b) (p x) := by
  let f : Fin 4 ↪ ι := ⟨![a, b, x, y], by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab, hxa, hxb, hya, hyb, hxy, hab.symm, hxa.symm, hxb.symm, hya.symm,
        hyb.symm, hxy.symm]⟩
  have h := quadrangle_aux (hp.comp_embedding f)
  simpa only [Function.comp_apply, show f 0 = a from rfl, show f 1 = b from rfl,
    show f 2 = x from rfl, show f 3 = y from rfl] using h

/- The interior vertices of an arc all lie strictly on one side of the line `ab`.
No cyclic enumeration of the polygon is needed. -/
private structure Arc (p : ι → Plane) (a b : ι) (s : Finset ι) : Prop where
  ne : a ≠ b
  left : ∀ x ∈ s, x ≠ a
  right : ∀ x ∈ s, x ≠ b
  side : ∀ x ∈ s, ∀ y ∈ s, (∡ (p a) (p b) (p x)).sign = (∡ (p a) (p b) (p y)).sign

variable {s : Finset ι}

private lemma Arc.rev (h : Arc p a b s) : Arc p b a s := by
  refine ⟨h.ne.symm, h.right, h.left, fun x hx y hy ↦ ?_⟩
  rw [← oangle_swap₁₂_sign, ← oangle_swap₁₂_sign (p a) (p b) (p y), h.side x hx y hy]

/- The first vertex after `a` minimises the angle at `b`. For every other vertex
`y`, the crossing diagonals of the quadrilateral must then be `ay` and `bx`. -/
private lemma Arc.next (hp : ConvexIndependent ℝ p) (h : Arc p a b s) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, y ≠ x → Cross (p a) (p y) (p b) (p x) := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image (fun i ↦ ∠ (p a) (p b) (p i)) hs
  refine ⟨x, hx, fun y hy hyx ↦ ?_⟩
  rcases quadrangle hp h.ne (h.left x hx) (h.right x hx) (h.left y hy) (h.right y hy)
    hyx.symm with c | c | c
  · have hn := (oangle_sign_eq_zero_iff_collinear.not.mpr
      (noncol hp h.ne (h.left x hx).symm (h.right x hx).symm))
    have he := c.opposite.trans (congrArg Neg.neg (h.side x hx y hy).symm)
    exfalso
    revert hn he
    generalize (∡ (p a) (p b) (p x)).sign = z
    cases z <;> decide
  · have hpos := angle_pos_of_not_collinear (noncol hp (h.right y hy) hyx (h.right x hx).symm)
    linarith only [c.split, hpos, hmin y hy]
  · exact c

/- The sign of this difference compares `BX` with `BA`. -/
private noncomputable def excess (A B X : Plane) := ∠ B A X - ∠ B X A

/- Moving the left endpoint from `A` to `C` costs less than the angle `ABC` on
the left and saves more than that angle on the right. In the sum the angles cancel. -/
private lemma excess_lt {A B C X : Plane} (h : Cross A X B C) (hab : A ≠ B)
    (hcb : C ≠ B) (hpos : 0 < ∠ A X C) :
    excess C B X < excess A B X + ∠ A B C ∧ excess B C X < excess B A X - ∠ A B C := by
  have h' : Cross B C X A := by
    obtain ⟨q, hx, hc⟩ := h
    exact ⟨q, hc, hx.symm⟩
  have t₁ := angle_add_angle_add_angle_eq_pi X hab
  have t₂ := angle_add_angle_add_angle_eq_pi X hcb
  rw [angle_comm A X B, angle_comm X B A] at t₁
  rw [angle_comm C X B, angle_comm X B C] at t₂
  unfold excess
  rw [angle_comm C X B, angle_comm A X B]
  constructor <;> linarith only [h.split, h'.split, hpos, t₁, t₂]

private lemma Arc.excess_nonneg (hp : ConvexIndependent ℝ p) (h : Arc p a b s) (hx : x ∈ s)
    (hd : dist (p b) (p a) ≤ dist (p b) (p x)) : 0 ≤ excess (p a) (p b) (p x) :=
  sub_nonneg.mpr ((angle_le_iff_dist_le (noncol hp h.ne.symm (h.right x hx).symm
    (h.left x hx).symm)).mpr hd)

private lemma Arc.excess_nonpos (hp : ConvexIndependent ℝ p) (h : Arc p a b s) (hx : x ∈ s) :
    excess (p a) (p b) (p x) ≤ 0 ↔ dist (p b) (p x) ≤ dist (p b) (p a) :=
  sub_nonpos.trans (angle_le_iff_dist_le (noncol hp (h.right x hx).symm h.ne.symm (h.left x hx)))

private lemma Arc.trim [DecidableEq ι] (hp : ConvexIndependent ℝ p) (h : Arc p a b s)
    (hs : s.Nonempty)
    (hle : ∀ x ∈ s, ∀ y ∈ s, excess (p a) (p b) (p x) + excess (p b) (p a) (p y) ≤ 0) :
    ∃ c ∈ s, Arc p c b (s.erase c) ∧ ∀ x ∈ s.erase c, ∀ y ∈ s.erase c,
      excess (p c) (p b) (p x) + excess (p b) (p c) (p y) < 0 := by
  obtain ⟨c, hc, hn⟩ := h.next hp hs
  have cut {x} (hx : x ∈ s.erase c) := hn x (mem_of_mem_erase hx) (mem_erase.mp hx).1
  have sign {x} (hx : x ∈ s.erase c) : (∡ (p c) (p b) (p x)).sign = (∡ (p a) (p b) (p x)).sign := by
    obtain ⟨q, hax, hbc⟩ := cut hx
    rw [← hbc.oangle_eq_left, hax.oangle_sign_eq_right]
  have drop {x} (hx : x ∈ s.erase c) := excess_lt (cut hx) (hp.injective.ne h.ne)
    (hp.injective.ne (h.right c hc)) (angle_pos_of_not_collinear
      (noncol hp (h.left x (mem_of_mem_erase hx)).symm (h.left c hc).symm (mem_erase.mp hx).1))
  refine ⟨c, hc, ⟨h.right c hc, fun x hx ↦ (mem_erase.mp hx).1,
    fun x hx ↦ h.right x (mem_of_mem_erase hx), fun x hx y hy ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
  · rw [sign hx, sign hy, h.side x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)]
  · linarith only [(drop hx).1, (drop hy).2, hle x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)]

private noncomputable def rank (D : Finset ℝ) (t : ℝ) := #(D.filter (· ≤ t))

private lemma rank_lt {D : Finset ℝ} {u v : ℝ} (hv : v ∈ D) (huv : u < v) :
    rank D u < rank D v := by
  apply card_lt_card
  refine ⟨fun _ ht ↦ ?_, fun h ↦ ?_⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp ht).1, le_trans (mem_filter.mp ht).2 huv.le⟩
  exact huv.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨hv, le_rfl⟩))).2

/- The rank of `ab` counts available distances at most `ab`. It bounds the number
of interior vertices, with equality possible only if neither end can be shortened. -/
private lemma Arc.count (hp : ConvexIndependent ℝ p) {D : Finset ℝ}
    (hd : ∀ i j, i ≠ j → dist (p i) (p j) ∈ D) (h : Arc p a b s)
    (hle : ∀ x ∈ s, ∀ y ∈ s, excess (p a) (p b) (p x) + excess (p b) (p a) (p y) ≤ 0) :
    #s ≤ rank D (dist (p a) (p b)) ∧
      (rank D (dist (p a) (p b)) ≤ #s → ∃ x ∈ s, ∃ y ∈ s,
        dist (p b) (p a) ≤ dist (p b) (p x) ∧ dist (p a) (p b) ≤ dist (p a) (p y)) := by
  classical
  induction s using Finset.strongInductionOn generalizing a b with
  | _ s ih =>
    have hdab := hd a b h.ne
    rcases lt_or_ge #s (rank D (dist (p a) (p b))) with hlt | hge
    · exact ⟨hlt.le, fun ht ↦ (hlt.not_ge ht).elim⟩
    have hs : s.Nonempty := by
      apply card_pos.mp
      apply lt_of_lt_of_le _ hge
      exact card_pos.mpr ⟨_, mem_filter.mpr ⟨hdab, le_rfl⟩⟩
    /- Either choice of the endpoint to remove yields a strict angle bound.
    Thus the induction hypothesis on the smaller arc cannot give equality. -/
    have step {i j} (harc : Arc p i j s)
        (hl : ∀ x ∈ s, ∀ y ∈ s, excess (p i) (p j) (p x) + excess (p j) (p i) (p y) ≤ 0) :
        ∃ c ∈ s, #s ≤ rank D (dist (p j) (p c)) := by
      obtain ⟨c, hc, harc', hlt⟩ := harc.trim hp hs hl
      refine ⟨c, hc, ?_⟩
      rw [dist_comm]
      have count := ih _ (erase_ssubset hc) harc' (fun u hu v hv ↦ (hlt u hu v hv).le)
      have hc' := card_erase_of_mem hc
      by_contra! he
      obtain ⟨u, hu, v, hv, h₁, h₂⟩ := count.2 (by omega)
      exact (hlt u hu v hv).not_ge (add_nonneg (harc'.excess_nonneg hp hu h₁)
        (harc'.rev.excess_nonneg hp hv h₂))
    obtain ⟨x, hx, h₁⟩ := step h hle
    obtain ⟨y, hy, h₂⟩ := step h.rev (fun u hu v hv ↦ by rw [add_comm]; exact hle v hv u hu)
    have hx' : dist (p b) (p a) ≤ dist (p b) (p x) := by
      rw [dist_comm (p b) (p a)]
      exact le_of_not_gt fun ht ↦ (rank_lt hdab ht).not_ge (hge.trans h₁)
    have hy' : dist (p a) (p b) ≤ dist (p a) (p y) :=
      le_of_not_gt fun ht ↦ (rank_lt hdab ht).not_ge (hge.trans h₂)
    refine ⟨?_, fun _ ↦ ⟨x, hx, y, hy, hx', hy'⟩⟩
    have he : dist (p a) (p y) ≤ dist (p a) (p b) := by
      apply (h.rev.excess_nonpos hp hy).mp
      linarith only [h.excess_nonneg hp hx hx', hle x hx y hy]
    rwa [he.antisymm hy'] at h₂

/- Two disjoint diameters cannot lie on opposite sides of `ab`: the diagonal
`xy` crossing `ab` would have to be longer than a diameter. -/
private lemma opposite (hp : ConvexIndependent ℝ p) (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hs : (∡ (p a) (p b) (p x)).sign ≠ (∡ (p a) (p b) (p y)).sign)
    (hx : dist (p a) (p b) ≤ dist (p a) (p x)) (hy : dist (p b) (p a) ≤ dist (p b) (p y))
    (hmax : ∀ i j, i ≠ j → dist (p i) (p j) ≤ dist (p a) (p b)) : False := by
  have hxy : x ≠ y := fun h ↦ hs (by rw [h])
  have hc : Cross (p a) (p b) (p x) (p y) := by
    rcases quadrangle hp hab hxa hxb hya hyb hxy with h | h | h
    · exact h
    · exact (hs h.side).elim
    · exact (hs h.side.symm).elim
  have hc' : Cross (p x) (p y) (p b) (p a) := by
    obtain ⟨q, h, k⟩ := hc
    exact ⟨q, k, h.symm⟩
  rw [dist_comm (p b) (p a)] at hy
  have h₁ := (angle_le_iff_dist_le (noncol hp hab hxa.symm hxb.symm)).mpr hx
  have h₂ := (angle_le_iff_dist_le (noncol hp hxy.symm hyb hxb)).mpr
    ((hmax y x hxy.symm).trans (hy.trans (dist_comm _ _).le))
  have h₃ := angle_pos_of_not_collinear (noncol hp hab hya.symm hyb.symm)
  have h₄ := angle_pos_of_not_collinear (noncol hp hxa.symm hya.symm hxy)
  rw [angle_comm (p y) (p b) (p x), angle_comm (p y) (p x) (p b)] at h₂
  linarith only [h₁, h₂, h₃, h₄, hc.split, hc'.split, angle_comm (p x) (p b) (p a),
    angle_comm (p y) (p x) (p b)]

private lemma bound [Fintype ι] (hp : ConvexIndependent ℝ p) {D : Finset ℝ}
    (hd : ∀ i j, i ≠ j → dist (p i) (p j) ∈ D) : Fintype.card ι / 2 ≤ #D := by
  classical
  rcases le_or_gt (Fintype.card ι) 1 with hsmall | hlarge
  · omega
  have htwo : 1 < #(univ : Finset ι) := by simpa
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp htwo
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := univ.offDiag.exists_max_image (fun z : ι × ι ↦ dist (p z.1) (p z.2))
    ⟨(i, j), mem_offDiag.mpr ⟨hi, hj, hij⟩⟩
  have hn : a ≠ b := (mem_offDiag.mp hab).2.2
  have hdiam (x y) (hxy : x ≠ y) : dist (p x) (p y) ≤ dist (p a) (p b) :=
    hmax (x, y) (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hxy⟩)
  let s := (univ.erase a).erase b
  have hleft (x) (hx : x ∈ s) : x ≠ a := (mem_erase.mp (mem_of_mem_erase hx)).1
  have hright (x) (hx : x ∈ s) : x ≠ b := (mem_erase.mp hx).1
  let f (x : ι) := (∡ (p a) (p b) (p x)).sign
  let l := s.filter (fun x ↦ f x = 1)
  let r := s.filter (fun x ↦ ¬f x = 1)
  have hl : Arc p a b l := ⟨hn, fun x hx ↦ hleft x (mem_filter.mp hx).1,
    fun x hx ↦ hright x (mem_filter.mp hx).1,
    fun _ hx _ hy ↦ (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  have hneg (x) (hx : x ∈ r) : f x = -1 := by
    obtain ⟨hx, hne⟩ := mem_filter.mp hx
    have nz : f x ≠ 0 := oangle_sign_eq_zero_iff_collinear.not.mpr
      (noncol hp hn (hleft x hx).symm (hright x hx).symm)
    exact ((f x).trichotomy.resolve_right (not_or.mpr ⟨nz, hne⟩))
  have hr : Arc p a b r := ⟨hn, fun x hx ↦ hleft x (mem_filter.mp hx).1,
    fun x hx ↦ hright x (mem_filter.mp hx).1,
    fun x hx y hy ↦ (hneg x hx).trans (hneg y hy).symm⟩
  have count {t} (h : Arc p a b t) := h.count hp hd (by
    intro x hx y hy
    apply add_nonpos
    · apply (h.excess_nonpos hp hx).mpr
      rw [dist_comm (p b) (p a)]
      exact hdiam _ _ (h.right x hx).symm
    · exact (h.rev.excess_nonpos hp hy).mpr (hdiam _ _ (h.left y hy).symm))
  /- If the bound fails, both sides must attain equality in the arc count. -/
  have hc : #l + #r = Fintype.card ι - 2 := by
    have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hn.symm, mem_univ _⟩
    unfold l r s
    rw [card_filter_add_card_filter_not, card_erase_of_mem hb, card_erase_of_mem (mem_univ a),
      card_univ, Nat.sub_sub]
  have h₁ := (count hl).1
  have h₂ := (count hr).1
  have hk : rank D (dist (p a) (p b)) ≤ #D := card_filter_le _ _
  by_contra! h
  obtain ⟨_, _, x, hx, _, hdx⟩ := (count hl).2 (by omega)
  obtain ⟨y, hy, _, _, hdy, _⟩ := (count hr).2 (by omega)
  exact opposite hp hn (hl.left x hx) (hl.right x hx) (hr.left y hy) (hr.right y hy)
    (fun e ↦ (mem_filter.mp hy).2 (e.symm.trans (mem_filter.mp hx).2)) hdx hdy hdiam

/-- **Erdős problem 93: distinct distances in convex polygons.**
Let $A$ be a finite set of $n$ points in the Euclidean plane, none in the convex hull of the
others. Then the distances between distinct points of $A$ take at least $\lfloor n/2\rfloor$
different values. If $n=0$ or $n=1$, the distance set is empty.

Source: T. F. Bloom, *Erdős Problems*, [Problem 93](https://www.erdosproblems.com/93)
(not read; unverified). The resolution is credited to [E. Altman, *On a problem of P. Erdős*,
American Mathematical Monthly (1963), pp. 148–157 (not read; unverified)][altman1963erdos]. -/
public theorem convexPositionDistinctDistances_holds : convexPositionDistinctDistances := by
  classical
  intro A hA
  rw [← Fintype.card_coe]
  apply bound (D := distanceSet A) hA
  intro i j hij
  exact mem_image.mpr ⟨(i, j), mem_offDiag.mpr ⟨i.property, j.property,
    fun e ↦ hij (Subtype.ext e)⟩, rfl⟩

end MathlibExt.Geometry.ConvexPolygonDistinctDistancesErdosProblem93Wanted
