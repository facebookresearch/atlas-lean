/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.LowerLinks
import CSLibExt.Algorithms.Lean.Geometry.UpwardFaces.Perturb
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Completing a straight-line upward drawing

Surround the active vertices by a triangle and perturb the drawing into general position.
After sorting by height, round on a fine grid to use the point-set triangulation lemmas.
The empty triangles give the links: in a sector of angle less than a half-turn the next
triangle cannot skip a neighbor. In particular, the lower neighbors form a connected arc.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open SimpleGraph.UpwardFaces Cslib.Algorithms.Lean.Geometry Filter Topology
open ConstrainedTriangulation (point SegmentsMeetAtEndpoints)
open FlipDistancePointSetTriangulation (FlipDistancePointSetTriangulationInstance pointSet
  IsTriangulation)
open FlipDistancePointSetTriangulation.Internal.Geometry
open Relation (ReflTransGen)

noncomputable section

variable {n : ℕ} {f : Fin n → ℝ × ℝ} {a b c x y z : Fin n}

/-- A counterclockwise triangle strictly enclosing every other vertex. -/
private def Encloses (f : Fin n → ℝ × ℝ) (a b c : Fin n) : Prop :=
  0 < Orient f a b c ∧ ∀ w, ¬ Corner a b c w →
    0 < Orient f a b w ∧ 0 < Orient f b c w ∧ 0 < Orient f c a w

private theorem Encloses.rotate (h : Encloses f a b c) : Encloses f b c a := by
  refine ⟨by rw [orient_cyclic]; exact h.1, fun w hw => ?_⟩
  obtain ⟨p, q, r⟩ := h.2 w (by unfold Corner at *; tauto)
  exact ⟨q, r, p⟩

private theorem Encloses.side (h : Encloses f a b c) (w : Fin n) : 0 ≤ Orient f a b w := by
  by_cases hw : Corner a b c w
  · rcases hw with rfl | rfl | rfl
    · exact (orient_self_right _ _ _).ge
    · exact (orient_self_mid _ _ _).ge
    · exact h.1.le
  exact (h.2 w hw).1.le

/-- Only a clockwise boundary dart can have no vertex to its left. -/
private theorem Encloses.boundary (h : Encloses f a b c) (gp : GeneralPosition f)
    (ne : x ≠ y) (empty : ∀ w, Orient f x y w ≤ 0) : Rim a c b x y := by
  have fromCorner {i j k : Fin n} (e : Encloses f i j k) (hx : x = i) : y = k := by
    subst i
    by_contra hn
    have pos : 0 < Orient f x y k := by
      by_cases hy : y = j
      · rw [hy]; exact e.1
      rw [orient_cyclic]
      exact (e.2 y (fun t => t.elim ne.symm (fun t => t.elim hy hn))).2.2
    exact pos.not_ge (empty k)
  by_cases hx : Corner a b c x
  · rcases hx with ha | hb | hc
    · exact Or.inl ⟨ha, fromCorner h ha⟩
    · exact Or.inr (Or.inr ⟨hb, fromCorner h.rotate hb⟩)
    · exact Or.inr (Or.inl ⟨hc, fromCorner h.rotate.rotate hc⟩)
  obtain ⟨ab, bc, ca⟩ := h.2 x hx
  have id := cross_plucker (f y - f x) (f a - f x) (f b - f x) (f c - f x)
  change Orient f x y b * Orient f x a c = Orient f x y a * Orient f x b c +
    Orient f x y c * Orient f x a b at id
  rw [orient_swap_bc f x c a, ← orient_cyclic f x b c, ← orient_cyclic f x c a,
    ← orient_cyclic f x a b] at id
  have ha := mul_nonpos_of_nonpos_of_nonneg (empty a) bc.le
  have hb := mul_nonpos_of_nonpos_of_nonneg (empty b) ca.le
  have hc := mul_nonpos_of_nonpos_of_nonneg (empty c) ab.le
  have ea : Orient f x y a = 0 := (mul_eq_zero.mp (by linarith :
    Orient f x y a * Orient f b c x = 0)).resolve_right bc.ne'
  have eb : Orient f x y b = 0 := (mul_eq_zero.mp (by linarith :
    Orient f x y b * Orient f c a x = 0)).resolve_right ca.ne'
  by_cases ya : y = a
  · subst y
    rw [← orient_cyclic f x a b] at eb
    exact (ab.ne' eb).elim
  exact (orient_ne_zero gp ne ya (fun t => hx (.inl t)) ea).elim

/-- The next ray of an empty triangle cannot jump over another incident edge. -/
private theorem nextRay (gp : GeneralPosition f) {T : SimpleGraph (Fin n)}
    (clear : ∀ i j k l, T.Adj i j → T.Adj k l → ¬ Crosses f i j k l)
    {u : Fin n} (face : EmptyTri f T x y u) (adj : T.Adj x z)
    (pos : 0 < Orient f x y z) (ne : u ≠ z) : 0 < Orient f x u z := by
  have yz : y ≠ z := by rintro rfl; exact pos.ne' (orient_self_mid _ _ _)
  have nz := orient_ne_zero gp face.distinct.2.2 ne adj.ne
  by_contra! h
  have neg := lt_of_le_of_ne h nz
  have rev : 0 < Orient f u x z := by rw [orient_swap_ab]; exact neg_pos.mpr neg
  by_cases inside : 0 ≤ Orient f y u z
  · apply face.not_mem_closed_of_ne gp adj.ne.symm yz.symm ne.symm
    exact (mem_triangle_iff_bary face.1.ne').1.mpr
      ⟨div_nonneg inside face.1.le, div_nonneg rev.le face.1.le, div_nonneg pos.le face.1.le⟩
  apply clear x z y u adj face.2.2.1
  exact ⟨Or.inl ⟨by rw [orient_cyclic f x y u]; exact face.1, lt_of_not_ge inside⟩,
    Or.inr ⟨by rw [orient_swap_bc]; exact neg_neg_of_pos pos,
      by rw [orient_swap_bc]; exact neg_pos.mpr neg⟩⟩

/-- A forward-closed set of neighbors is also backward-closed, by finiteness. -/
private theorem linkReturn {F : Fin n → Fin n → Fin n → Prop}
    (rot : ∀ ⦃i j k⦄, F i j k → F j k i)
    (uniq : ∀ ⦃i j k l⦄, F i j k → F i j l → k = l)
    (rev : ∀ ⦃i j⦄, Edge F i j → Edge F j i)
    (edge : Edge F x y) (path : ReflTransGen (F x) z y) : ReflTransGen (F x) y z := by
  let S := {u // Edge F x u ∧ ReflTransGen (F x) y u}
  let next (u : S) : S := ⟨u.2.1.choose, rev ⟨u.val, rot (rot u.2.1.choose_spec)⟩,
    u.2.2.tail u.2.1.choose_spec⟩
  have spec (u : S) : F x u.val (next u).val := u.2.1.choose_spec
  have inj : Function.Injective next := by
    intro u v huv
    have e := spec u
    rw [huv] at e
    exact Subtype.ext (uniq (rot (rot e)) (rot (rot (spec v))))
  suffices ∀ i, ReflTransGen (F x) i y → Edge F x i ∧ ReflTransGen (F x) y i from
    (this _ path).2
  intro i hi
  induction hi using ReflTransGen.head_induction_on with
  | refl => exact ⟨edge, .refl⟩
  | @head i j e _ ih =>
    obtain ⟨p, hp⟩ := Finite.surjective_of_injective inj (⟨j, ih⟩ : S)
    have g := spec p
    rw [hp] at g
    have eq : i = p.val := uniq (rot (rot e)) (rot (rot g))
    rw [eq]
    exact p.2

/-- Follow `exists_emptyTri_left` across a positive sector. If `P` holds at both ends and
persists on rays between the current ray and the final one, the entire link path satisfies it. -/
private theorem sector {j : FlipDistancePointSetTriangulationInstance}
    {T : SimpleGraph (Fin j.1)} (gp : GeneralPosition (point (pointSet j)))
    (tri : IsTriangulation j T) {x y z : Fin j.1} (ey : T.Adj x y) (ez : T.Adj x z)
    (pos : 0 < Orient (point (pointSet j)) x y z) (P : Fin j.1 → Prop)
    (closed : ∀ i u, P i → 0 < Orient (point (pointSet j)) x i u →
      0 < Orient (point (pointSet j)) x u z → 0 < Orient (point (pointSet j)) x i z → P u)
    (py : P y) (pz : P z) :
    ReflTransGen (fun i k => P i ∧ P k ∧ EmptyTri (point (pointSet j)) T x i k) y z := by
  classical
  let g := point (pointSet j)
  let arc (i : Fin j.1) := Finset.univ.filter fun u => 0 < Orient g x i u ∧ 0 < Orient g x u z
  suffices ∀ s : Finset (Fin j.1), ∀ i, arc i = s → T.Adj x i → 0 < Orient g x i z → P i →
      ReflTransGen (fun k l => P k ∧ P l ∧ EmptyTri g T x k l) i z from
    this _ y rfl ey pos py
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rintro i rfl ei hiz pi
    obtain ⟨u, face⟩ := exists_emptyTri_left gp tri ei ⟨z, hiz⟩
    by_cases ne : u = z
    · subst u; exact .single ⟨pi, pz, face⟩
    have huz := nextRay gp ((isTriangulation_iff gp T).mp tri).1 face ez hiz ne
    have pu := closed i u pi face.1 huz hiz
    refine .head ⟨pi, pu, face⟩ (ih (arc u) ?_ u rfl face.2.2.2.1.symm huz pu)
    simp only [arc, Finset.ssubset_def, Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun w hw => ⟨?_, hw.2⟩, fun sub => ?_⟩
    · have eq : Orient g x i w * Orient g x u z =
          Orient g x i u * Orient g x w z + Orient g x i z * Orient g x u w :=
        cross_plucker (g i - g x) (g u - g x) (g w - g x) (g z - g x)
      exact pos_of_mul_pos_left (eq.symm ▸ add_pos (mul_pos face.1 hw.2) (mul_pos hiz hw.1)) huz.le
    · have bad := (sub ⟨face.1, huz⟩).1
      exact bad.ne' (orient_self_mid _ _ _)

private theorem lowerSector (rise : StrictMono fun v => (f v).2) (hy : y < x) (hz : z < x)
    {u : Fin n} (hu : 0 < Orient f x y u) (hv : 0 < Orient f x u z)
    (pos : 0 < Orient f x y z) : u < x := by
  have eq := cross_plucker (f y - f x) (f u - f x) (f z - f x) (-1, 0)
  have vert (v : Fin n) : cross (f v - f x) (-1, 0) = (f v).2 - (f x).2 := by simp [cross]
  rw [vert, vert, vert] at eq
  have neg : Orient f x y z * ((f u).2 - (f x).2) < 0 :=
    eq.symm ▸ add_neg (mul_neg_of_pos_of_neg hu (sub_neg.mpr (rise hz)))
      (mul_neg_of_neg_of_pos (sub_neg.mpr (rise hy)) hv)
  exact rise.lt_iff_lt.mp (sub_neg.mp (neg_of_mul_neg_right neg pos.le))

/-- A full positive link cannot lie strictly on one side of the horizontal line. -/
private theorem mixedLink {F : Fin n → Fin n → Fin n → Prop}
    (rise : StrictMono fun v => (f v).2) (active : x ∈ support F)
    (step : ∀ i k, F x i k → Edge F x k ∧ 0 < Orient f x i k ∧ x ≠ i) :
    (∃ y, Edge F x y ∧ y < x) ∧ ∃ z, Edge F x z ∧ x < z := by
  classical
  let s := Finset.univ.filter fun i => Edge F x i
  have mem (i) : i ∈ s ↔ Edge F x i := by simp [s]
  obtain ⟨i, hi⟩ := active
  let d (v : Fin n) := (f v).2 - (f x).2
  let slope (v : Fin n) := ((f v).1 - (f x).1) / d v
  obtain ⟨y, hy, least⟩ := s.exists_min_image slope ⟨i, (mem i).mpr hi⟩
  obtain ⟨z, face⟩ := (mem y).mp hy
  obtain ⟨ez, pos, ny⟩ := step y z face
  have nz := (step z _ ez.choose_spec).2.2
  have diff : (slope y - slope z) * (d y * d z) = Orient f x y z := by
    have dy := sub_ne_zero.mpr (rise.injective.ne ny.symm)
    have dz := sub_ne_zero.mpr (rise.injective.ne nz.symm)
    simp only [slope, d, Orient, cross, Prod.fst_sub, Prod.snd_sub]
    field_simp
  have opp : ¬ 0 < d y * d z := by
    intro h
    exact pos.not_ge (diff ▸ mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (least z ((mem z).mpr ez))) h.le)
  rcases ny.lt_or_gt with a | a <;> rcases nz.lt_or_gt with b | b
  · exact (opp (mul_pos (sub_pos.mpr (rise a)) (sub_pos.mpr (rise b)))).elim
  · exact ⟨⟨z, ez, b⟩, y, ⟨z, face⟩, a⟩
  · exact ⟨⟨y, ⟨z, face⟩, a⟩, z, ez, b⟩
  · exact (opp (mul_pos_of_neg_of_neg (sub_neg.mpr (rise a)) (sub_neg.mpr (rise b)))).elim

section Triangulation

variable {j : FlipDistancePointSetTriangulationInstance}
local notation "V" => Fin (Prod.fst j)
local notation "pts" => point (pointSet j)

/-- Close the empty triangles of a maximal plane graph by its clockwise outer face. -/
private theorem complete {a b c : V} (gp : GeneralPosition pts)
    (rise : StrictMono fun i => (pts i).2) (box : Encloses pts a b c)
    {T : SimpleGraph V} (tri : IsTriangulation j T) :
    ∃ F, Ordered F a c b ∧ LowerLinks F ∧ ∀ x y, T.Adj x y → Edge F x y := by
  let F (x y z : V) := EmptyTri pts T x y z ∨ Cyc a c b x y z
  have ab : a ≠ b := by rintro rfl; apply box.1.ne'; simp [Orient, cross]
  have bc : b ≠ c := by rintro rfl; exact box.1.ne' (orient_self_mid _ _ _)
  have ca : c ≠ a := by rintro rfl; exact box.1.ne' (orient_self_right _ _ _)
  have rot : ∀ ⦃x y z⦄, F x y z → F y z x := by
    rintro x y z (h | h)
    · exact Or.inl h.cyclic
    · right; unfold Cyc at *; tauto
  have rim {x y z} (h : Cyc a c b x y z) : Rim a c b x y := by
    unfold Rim Cyc at *; tauto
  have right {x y} (h : Rim a c b x y) (w) : Orient pts x y w ≤ 0 := by
    rw [orient_swap_ab, neg_nonpos]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact box.rotate.rotate.side w
    · exact box.rotate.side w
    · exact box.side w
  have edge (x y) : Edge F x y ↔ T.Adj x y := by
    constructor
    · rintro ⟨z, h | h⟩
      · exact h.2.1
      have ne : x ≠ y := by unfold Cyc at h; grind
      by_contra miss
      obtain ⟨u, v, _, cross⟩ := ((isTriangulation_iff gp T).mp tri).2 x y ne miss
      rcases cross.2 with h' | h'
      · exact h'.1.not_ge (right (rim h) u)
      · exact h'.2.not_ge (right (rim h) v)
    · intro adj
      by_cases pop : ∃ w, 0 < Orient pts x y w
      · obtain ⟨z, face⟩ := exists_emptyTri_left gp tri adj pop
        exact ⟨z, .inl face⟩
      push Not at pop
      rcases box.boundary gp adj.ne pop with h | h | h
      · exact ⟨b, .inr (.inl ⟨h.1, h.2, rfl⟩)⟩
      · exact ⟨a, .inr (.inr (.inl ⟨h.1, h.2, rfl⟩))⟩
      · exact ⟨c, .inr (.inr (.inr ⟨h.1, h.2, rfl⟩))⟩
  have ne : ∀ ⦃x y z⦄, F x y z → x ≠ y := fun x y z h => ((edge x y).mp ⟨z, h⟩).ne
  have rev : ∀ ⦃x y⦄, Edge F x y → Edge F y x := fun x y h =>
    (edge y x).mpr ((edge x y).mp h).symm
  have uniq : ∀ ⦃x y z w⦄, F x y z → F x y w → z = w := by
    rintro x y z w (h | h) (g | g)
    · exact h.unique_left gp tri.prop g
    · exact (h.1.not_ge (right (rim g) z)).elim
    · exact (g.1.not_ge (right (rim h) w)).elim
    · unfold Cyc at *; grind
  have arc {x y z} (ey : Edge F x y) (ez : Edge F x z) (pos : 0 < Orient pts x y z) :
      ReflTransGen (F x) y z := by
    have path := sector gp tri ((edge _ _).mp ey) ((edge _ _).mp ez) pos (fun _ => True)
      (by intros; trivial) trivial trivial
    refine ReflTransGen.mono ?_ _ _ path
    exact fun _ _ h => Or.inl h.2.2
  have star : ∀ ⦃x y z⦄, Edge F x y → Edge F x z → ReflTransGen (F x) y z := by
    intro x y z ey ez
    by_cases eq : y = z
    · subst z; exact .refl
    rcases (orient_ne_zero gp ((edge _ _).mp ey).ne eq ((edge _ _).mp ez).ne).lt_or_gt with p | p
    · exact linkReturn rot uniq rev ey (arc ez ey (by rw [orient_swap_bc]; exact neg_pos.mpr p))
    · exact arc ey ez p
  have links : LowerLinks F := by
    intro x y z ey ez hy hz
    let R (i k : V) := i < x ∧ k < x ∧ (F x i k ∨ F x k i)
    have step {u v} (eu : Edge F x u) (ev : Edge F x v) (hu : u < x) (hv : v < x)
        (p : 0 < Orient pts x u v) : ReflTransGen R u v := by
      have path := sector gp tri ((edge _ _).mp eu) ((edge _ _).mp ev) p (· < x)
        (fun _ _ hi => lowerSector rise hi hv) hu hv
      refine ReflTransGen.mono ?_ _ _ path
      exact fun _ _ h => ⟨h.1, h.2.1, .inl (.inl h.2.2)⟩
    by_cases eq : y = z
    · subst z; exact .refl
    rcases (orient_ne_zero gp hy.ne' eq hz.ne').lt_or_gt with p | p
    · have back := step ez ey hz hy (by rw [orient_swap_bc]; exact neg_pos.mpr p)
      have sym : Function.swap R ≤ R := fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩
      exact ReflTransGen.mono sym _ _ (ReflTransGen.swap _ _ back)
    · exact step ey ez hy hz p
  refine ⟨F, ⟨⟨rot, ne, uniq, rev, star, links.label rot ne rev⟩,
    .inr (.inl ⟨rfl, rfl, rfl⟩), ?_⟩, links, fun x y => (edge x y).mpr⟩
  intro x active inner
  apply mixedLink rise active
  intro i k face
  refine ⟨rev ⟨i, rot (rot face)⟩, ?_, ne face⟩
  rcases face with h | h
  · exact h.1
  · unfold Corner at inner; unfold Cyc at h; tauto

end Triangulation

/-- Round each coordinate after dilation. Dividing back by the scale recovers the drawing
in the limit, so a single finite scale suffices for all strict comparisons. -/
private theorem integral (rise : StrictMono fun v => (f v).2) :
    ∃ l : List ((ℕ × ℕ) × (ℕ × ℕ)),
      let g := point (n, [], l)
      (StrictMono fun v => (g v).2) ∧
        ∀ i k m, 0 < Orient f i k m → 0 < Orient g i k m := by
  let pair (t r : ℝ) := (⌊max r 0 * t⌋₊, ⌊max (-r) 0 * t⌋₊)
  let l (t : ℝ) := List.ofFn fun i => (pair t (f i).1, pair t (f i).2)
  let g (t : ℝ) := point (n, [], l t)
  let q (t : ℝ) (i : Fin n) := ((g t i).1 / t, (g t i).2 / t)
  have limit (r : ℝ) : Tendsto (fun t => ((pair t r).1 : ℝ) / t - (pair t r).2 / t)
      atTop (𝓝 r) := by
    simpa only [max_zero_sub_max_neg_zero_eq_self] using
      (tendsto_nat_floor_mul_div_atTop (le_max_right r 0)).sub
      (tendsto_nat_floor_mul_div_atTop (le_max_right (-r) 0))
  have conv (i : Fin n) : Tendsto (fun t => q t i) atTop (𝓝 (f i)) := by
    simpa only [q, g, point, ConstrainedTriangulation.coord, l, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some, Int.cast_sub, Int.cast_natCast,
      sub_div, Prod.mk.eta] using (limit (f i).1).prodMk_nhds (limit (f i).2)
  have up : ∀ᶠ t in atTop, ∀ i k : Fin n, i < k → (q t i).2 < (q t k).2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun h => ?_
    exact (conv i).snd_nhds.eventually_lt (conv k).snd_nhds (rise h)
  have pos : ∀ᶠ t in atTop, ∀ i k m, 0 < Orient f i k m → 0 < Orient (q t) i k m := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun m =>
      eventually_all.mpr fun h => ?_
    have lim : Tendsto (fun t => Orient (q t) i k m) atTop (𝓝 (Orient f i k m)) := by
      unfold Orient cross
      exact (((conv k).sub (conv i)).fst_nhds.mul ((conv m).sub (conv i)).snd_nhds).sub
        (((conv m).sub (conv i)).fst_nhds.mul ((conv k).sub (conv i)).snd_nhds)
    exact lim.eventually_const_lt h
  obtain ⟨t, ht, hu, hp⟩ := ((eventually_gt_atTop 0).and (up.and pos)).exists
  refine ⟨l t, fun i k hik => (div_lt_div_iff_of_pos_right ht).mp (hu i k hik), ?_⟩
  intro i k m p
  have eq : Orient (g t) i k m = Orient (q t) i k m * t ^ 2 := by
    simp only [Orient, cross, q, Prod.fst_sub, Prod.snd_sub]
    field_simp
  exact eq.symm ▸ mul_pos (hp i k m p) (sq_pos_of_pos ht)

/-- Transfer the edge constraints to an integer point set and extend the graph maximally. -/
private theorem triangulate (gp : GeneralPosition f) (rise : StrictMono fun v => (f v).2)
    (box : Encloses f a b c) (G : SimpleGraph (Fin n))
    (clear : ∀ u v w z, G.Adj u v → G.Adj w z → ¬ Crosses f u v w z) :
    ∃ F, Ordered F a c b ∧ LowerLinks F ∧ ∀ u v, G.Adj u v → Edge F u v := by
  obtain ⟨l, up, pos⟩ := integral rise
  let j : FlipDistancePointSetTriangulationInstance := (n, l, [], [], 0)
  let g := point (pointSet j)
  have neg {i k m} (p : Orient f i k m < 0) : Orient g i k m < 0 := by
    rw [← neg_pos, ← orient_swap_bc]
    exact pos _ _ _ (by rw [orient_swap_bc]; exact neg_pos.mpr p)
  have gen : GeneralPosition g := by
    refine ⟨fun i k eq => up.injective (congrArg Prod.snd eq), fun i k m ik km im col => ?_⟩
    have zero : Orient g i k m = 0 := (collinear_iff_cross_eq_zero _ _ _).mp col
    rcases (orient_ne_zero gp ik km im).lt_or_gt with h | h
    · exact (neg h).ne zero
    · exact (pos _ _ _ h).ne' zero
  have sign (i k m : Fin n) (ik : i ≠ k) (km : k ≠ m) (im : i ≠ m) :
      (0 < Orient g i k m ↔ 0 < Orient f i k m) ∧
      (Orient g i k m < 0 ↔ Orient f i k m < 0) := by
    rcases (orient_ne_zero gp ik km im).lt_or_gt with h | h
    · exact ⟨iff_of_false (neg h).not_gt h.not_gt, iff_of_true (neg h) h⟩
    · exact ⟨iff_of_true (pos _ _ _ h) h, iff_of_false (pos _ _ _ h).not_gt h.not_gt⟩
  have clean : SegmentsMeetAtEndpoints (pointSet j) G := by
    apply (segmentsMeetAtEndpoints_iff_not_crosses gen G).mpr
    intro u v w z e d hit
    obtain ⟨uv, wz, uw, uz, vw, vz⟩ := hit.distinct
    apply clear u v w z e d
    change Crosses g u v w z at hit
    simpa only [Crosses, Straddles, (sign w z u wz uz.symm uw.symm).1,
      (sign w z u wz uz.symm uw.symm).2, (sign w z v wz vz.symm vw.symm).1,
      (sign w z v wz vz.symm vw.symm).2, (sign u v w uv vw uw).1, (sign u v w uv vw uw).2,
      (sign u v z uv vz uz).1, (sign u v z uv vz uz).2] using hit
  have enclosed : Encloses g a b c := by
    refine ⟨pos _ _ _ box.1, fun w hw => ?_⟩
    obtain ⟨p, q, r⟩ := box.2 w hw
    exact ⟨pos _ _ _ p, pos _ _ _ q, pos _ _ _ r⟩
  obtain ⟨T, sub, tri⟩ := Finite.exists_le_maximal clean
  obtain ⟨F, ord, links, edge⟩ := complete (j := j) gen up enclosed tri
  exact ⟨F, ord, links, fun u v e => edge u v (sub e)⟩

variable {α : Type} {p : α → ℝ × ℝ} {R : α → α → Prop} {o r s : α}

/-- Conditions on a framed drawing which survive a small displacement. We ask for separation
only for arcs without common endpoints. -/
private structure Safe (p : α → ℝ × ℝ) (R : α → α → Prop) (o r s : α) : Prop where
  up : ∀ i j, R i j → (p i).2 < (p j).2
  sep : ∀ i j k l, R i j → R k l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    ¬ (SimpleGraph.Segment (p i) (p j) ∩ SimpleGraph.Segment (p k) (p l)).Nonempty
  pos : 0 < planarTurn (p o) (p r) (p s)
  inside : ∀ w, ¬ Corner o r s w → 0 < planarTurn (p o) (p r) (p w) ∧
    0 < planarTurn (p r) (p s) (p w) ∧ 0 < planarTurn (p s) (p o) (p w)

/-- Apply compactness to the two segment parameters, not to the space of drawings. -/
private theorem stableSep (i j k l : α)
    (h : ¬ (SimpleGraph.Segment (p i) (p j) ∩ SimpleGraph.Segment (p k) (p l)).Nonempty) :
    ∀ᶠ g in 𝓝 p,
      ¬ (SimpleGraph.Segment (g i) (g j) ∩ SimpleGraph.Segment (g k) (g l)).Nonempty := by
  let line (g : α → ℝ × ℝ) (i j : α) (t : ℝ) :=
    ((g i).1 + t * ((g j).1 - (g i).1), (g i).2 + t * ((g j).2 - (g i).2))
  let I := Set.Icc (0 : ℝ) 1
  have stable : ∀ᶠ g in 𝓝 p, ∀ u ∈ I ×ˢ I, line g i j u.1 ≠ line g k l u.2 := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro u hu
    have c (a b : α) (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
        Continuous (fun q : (α → ℝ × ℝ) × ℝ × ℝ => line q.1 a b (f q.2)) := by
      unfold line
      fun_prop
    apply ((c i j _ continuous_fst).continuousAt.ne_iff_eventually_ne
      (c k l _ continuous_snd).continuousAt).mp
    intro eq
    exact h ⟨line p i j u.1, ⟨u.1, hu.1.1, hu.1.2, rfl, rfl⟩,
      ⟨u.2, hu.2.1, hu.2.2, congrArg Prod.fst eq, congrArg Prod.snd eq⟩⟩
  refine stable.mono ?_
  rintro g hg ⟨q, ⟨t, ht, ht', ex, ey⟩, ⟨u, hu, hu', fx, fy⟩⟩
  exact hg (t, u) ⟨⟨ht, ht'⟩, hu, hu'⟩ (Prod.ext (ex.symm.trans fx) (ey.symm.trans fy))

private theorem Safe.stable [Finite α] (h : Safe p R o r s) : ∀ᶠ g in 𝓝 p, Safe g R o r s := by
  have turn (i j k : α) (t : 0 < planarTurn (p i) (p j) (p k)) :
      ∀ᶠ g in 𝓝 p, 0 < planarTurn (g i) (g j) (g k) := by
    have cont : Continuous (fun g : α → ℝ × ℝ => planarTurn (g i) (g j) (g k)) := by
      simp only [turn_eq]; fun_prop
    exact cont.continuousAt.tendsto.eventually_const_lt t
  have up : ∀ᶠ g in 𝓝 p, ∀ i j, R i j → (g i).2 < (g j).2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun e => ?_
    exact (continuous_apply i).snd.continuousAt.eventually_lt
      (continuous_apply j).snd.continuousAt (h.up i j e)
  have sep : ∀ᶠ g in 𝓝 p, ∀ i j k l, R i j → R k l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ¬ (SimpleGraph.Segment (g i) (g j) ∩ SimpleGraph.Segment (g k) (g l)).Nonempty := by
    simp only [eventually_all]
    exact fun i j k l e d ik il jk jl => stableSep i j k l (h.sep i j k l e d ik il jk jl)
  have inside : ∀ᶠ g in 𝓝 p, ∀ w, ¬ Corner o r s w → 0 < planarTurn (g o) (g r) (g w) ∧
      0 < planarTurn (g r) (g s) (g w) ∧ 0 < planarTurn (g s) (g o) (g w) := by
    refine eventually_all.mpr fun w => eventually_all.mpr fun hw => ?_
    obtain ⟨a, b, c⟩ := h.inside w hw
    exact (turn _ _ _ a).and ((turn _ _ _ b).and (turn _ _ _ c))
  filter_upwards [up, sep, turn _ _ _ h.pos, inside] with g a b c d using ⟨a, b, c, d⟩

/-- Perturb, sort by height, and triangulate, retaining the original arc directions. -/
private theorem Safe.certificate [Fintype α] (h : Safe p R o r s) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∃ F, Ordered F (e.symm o) (e.symm s) (e.symm r) ∧
      LowerLinks F ∧ ∀ u v, R u v → e.symm u < e.symm v ∧ Edge F (e.symm u) (e.symm v) := by
  obtain ⟨g, valid, inj, gen⟩ := perturb h.stable
  let _ := LinearOrder.lift' (fun i => (g i).2) inj
  let e := Fintype.orderIsoFinOfCardEq α rfl
  let f := g ∘ e
  have rise : StrictMono fun v => (f v).2 := fun _ _ h => e.strictMono h
  have turn (i j k) : Orient f i j k = planarTurn (g (e i)) (g (e j)) (g (e k)) := by
    simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub, f, Function.comp_apply, turn_eq,
      mul_comm]
  have gp : GeneralPosition f := by
    refine ⟨fun _ _ eq => rise.injective (congrArg Prod.snd eq), fun i j k ij jk ik col => ?_⟩
    have zero : Orient f i j k = 0 := (collinear_iff_cross_eq_zero _ _ _).mp col
    exact gen _ _ _ (e.injective.ne ij) (e.injective.ne jk) (e.injective.ne ik.symm)
      ((turn _ _ _).symm.trans zero)
  have box : Encloses f (e.symm o) (e.symm r) (e.symm s) := by
    refine ⟨by simpa only [turn, e.apply_symm_apply] using valid.pos, fun w hw => ?_⟩
    have nc : ¬ Corner o r s (e w) := by simpa only [Corner, ← e.eq_symm_apply] using hw
    simpa only [turn, e.apply_symm_apply] using valid.inside (e w) nc
  let G := SimpleGraph.fromRel fun u v => R (e u) (e v)
  have avoid (u v w z) (a : R (e u) (e v)) (b : R (e w) (e z)) (hit : Crosses f u v w z) :
      False := by
    obtain ⟨_, _, uw, uz, vw, vz⟩ := hit.distinct
    have dis := valid.sep _ _ _ _ a b (e.injective.ne uw) (e.injective.ne uz)
      (e.injective.ne vw) (e.injective.ne vz)
    rw [segment_eq_segment, segment_eq_segment] at dis
    exact dis ((segment_inter_nonempty_iff_crosses gp uw uz vw vz).mpr hit)
  have clear : ∀ u v w z, G.Adj u v → G.Adj w z → ¬ Crosses f u v w z := by
    rintro u v w z ⟨_, a | a⟩ ⟨_, b | b⟩ hit
    · exact avoid _ _ _ _ a b hit
    · exact avoid _ _ _ _ a b hit.swap_right
    · exact avoid _ _ _ _ a b hit.swap_left
    · exact avoid _ _ _ _ a b hit.swap_left.swap_right
  obtain ⟨F, ord, links, edge⟩ := triangulate gp rise box G clear
  refine ⟨e.toEquiv, F, ord, links, fun u v arc => ?_⟩
  have lt : e.symm u < e.symm v := e.symm.strictMono (valid.up _ _ arc)
  refine ⟨lt, edge (e.symm u) (e.symm v) ⟨lt.ne, Or.inl ?_⟩⟩
  simpa only [e.apply_symm_apply] using arc

end

/-- Every well-formed feasible input admits a bounded ordered triangular extension. -/
public theorem extension_of_feasible (i : UpwardPlanarityTestingInstance) (h : WellFormed i)
    (e : UpwardPlanarityTestingFeasible i) : Extension i := by
  classical
  obtain ⟨f, inj, up, dis, _⟩ := e
  let S := (i.2.map Prod.fst).toFinset ∪ (i.2.map Prod.snd).toFinset
  have ends (a) (ha : a ∈ i.2) : a.1 ∈ S ∧ a.2 ∈ S := by
    simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact ⟨Or.inl ⟨a, ha, rfl⟩, Or.inr ⟨a, ha, rfl⟩⟩
  have bound (x : S) : x.val < i.1 := by
    have hx := x.property
    simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨a, ha, eq⟩ | ⟨a, ha, eq⟩
    · exact eq ▸ (h.2.1 a ha).1
    · exact eq ▸ (h.2.1 a ha).2
  let X := ↥S ⊕ Fin 3
  let label : X → ℕ := Sum.elim Subtype.val (fun k => i.1 + k.val)
  have one : Function.Injective label := by
    rintro (u | u) (v | v) eq <;> simp only [label, Sum.elim_inl, Sum.elim_inr] at eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · have := bound u; omega
    · have := bound v; omega
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel eq))
  have small (x : X) : label x < i.1 + 3 := by
    cases x with
    | inl u => exact (bound u).trans (by omega)
    | inr v => exact Nat.add_lt_add_left v.isLt _
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun x => max |(f x).1| |(f x).2|
  let M := max m 0 + 1
  have hm' : m < M := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have pos : 0 < M := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  let p : X → ℝ × ℝ := Sum.elim (fun x => f ⟨x.val, bound x⟩) fun k =>
    (if k = 1 then 3 * M else -M, if k = 2 then 3 * M else -M)
  have orig (x : X) (hx : label x < i.1) : p x = f ⟨label x, hx⟩ := by
    cases x with
    | inl => rfl
    | inr => simp [label] at hx
  let R (x y : X) := (label x, label y) ∈ i.2
  have safe : Safe p R (.inr 0) (.inr 1) (.inr 2) := by
    constructor
    · intro x y xy
      obtain ⟨hx, hy⟩ := h.2.1 _ xy
      rw [orig x hx, orig y hy]
      exact up xy
    · rintro x y u v xy uv xu xv yu yv ⟨q, hq⟩
      obtain ⟨hx, hy⟩ := h.2.1 _ xy
      obtain ⟨hu, hv⟩ := h.2.1 _ uv
      rw [orig x hx, orig y hy, orig u hu, orig v hv] at hq
      have neq : ({(⟨label x, hx⟩ : Fin i.1), ⟨label y, hy⟩} : Set (Fin i.1)) ≠
          {⟨label u, hu⟩, ⟨label v, hv⟩} := by
        intro eq
        have mem : (⟨label x, hx⟩ : Fin i.1) ∈
            ({⟨label u, hu⟩, ⟨label v, hv⟩} : Set (Fin i.1)) := by
          rw [← eq]; exact .inl rfl
        rcases mem with he | he
        · exact xu (one (congrArg Fin.val he))
        · exact xv (one (congrArg Fin.val he))
      obtain ⟨a | a, b | b⟩ := @dis ⟨label x, hx⟩ ⟨label y, hy⟩ ⟨label u, hu⟩ ⟨label v, hv⟩
        xy uv neq q hq
      · exact xu (one (congrArg Fin.val (inj (a.symm.trans b))))
      · exact xv (one (congrArg Fin.val (inj (a.symm.trans b))))
      · exact yu (one (congrArg Fin.val (inj (a.symm.trans b))))
      · exact yv (one (congrArg Fin.val (inj (a.symm.trans b))))
    · norm_num [p, turn_eq]
      nlinarith [sq_pos_of_pos pos]
    · rintro (x | k) hw
      · let v : Fin i.1 := ⟨x.val, bound x⟩
        have hmax := (hm (Set.mem_range_self v)).trans_lt hm'
        obtain ⟨lx, ux⟩ := abs_lt.mp (max_lt_iff.mp hmax).1
        obtain ⟨ly, uy⟩ := abs_lt.mp (max_lt_iff.mp hmax).2
        change 0 < planarTurn (-M, -M) (3 * M, -M) (f v) ∧
          0 < planarTurn (3 * M, -M) (-M, 3 * M) (f v) ∧
          0 < planarTurn (-M, 3 * M) (-M, -M) (f v)
        simp only [turn_eq]
        refine ⟨?_, ?_, ?_⟩
        · nlinarith [mul_pos pos (sub_pos.mpr ly)]
        · nlinarith [mul_pos pos (sub_pos.mpr ux), mul_pos pos (sub_pos.mpr uy)]
        · nlinarith [mul_pos pos (sub_pos.mpr lx)]
      · exfalso
        apply hw
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [Corner]
  obtain ⟨rank, F, ord, links, edges⟩ := safe.certificate
  refine ⟨Fintype.card X, ?_, F, _, _, _, label ∘ rank, ord, links, one.comp rank.injective,
    fun x => small _, fun a ha => ?_⟩
  · have size := Finset.card_union_le (i.2.map Prod.fst).toFinset (i.2.map Prod.snd).toFinset
    have le := size.trans (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _))
    simpa [X, S, Fintype.card_sum, two_mul] using Nat.add_le_add_right le 3
  · obtain ⟨l, r⟩ := ends a ha
    let u : X := .inl ⟨a.1, l⟩
    let v : X := .inl ⟨a.2, r⟩
    exact ⟨rank.symm u, rank.symm v, congrArg label (rank.apply_symm_apply u),
      congrArg label (rank.apply_symm_apply v), edges u v ha⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
