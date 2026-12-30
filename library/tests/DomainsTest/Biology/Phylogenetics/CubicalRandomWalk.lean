/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CubicalRandomWalk.Convergence
import Mathlib.Tactic.NormNum

/-!
# The unit segment as a cubical complex

The unit segment, with one edge and two vertices, is a cubical complex of dimension one with a face
atlas, is locally finite and has a connected incidence graph, so it satisfies the hypotheses on the
complex in `tendsto_randomWalk_brownian_endpoint`. Values of the folding and reflection maps, and
one move of the walk that is reflected at an end of the segment, are checked.
-/

namespace DomainsTest.Biology.CubicalRandomWalk

open WantedExt.Biology.CubicalRandomWalkWanted

private instance subsingleton_cube_zero : Subsingleton (Cube 0) := ⟨fun u v => by ext i; exact i.elim0⟩

/-- The point of the segment at the coordinate `x`. -/
private def pt (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : Cube 1 :=
  ⟨WithLp.toLp 2 fun _ => x, fun _ => hx⟩

/-- The end `0` or `1` of the segment. -/
private def endPt (b : Bool) : Cube 1 :=
  pt (if b then 1 else 0) (by split_ifs <;> constructor <;> norm_num)

private lemma cube_one_ext {u v : Cube 1} (h : u.1 0 = v.1 0) : u = v := by
  ext i; rwa [Subsingleton.elim i 0]

private def Cell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => Empty

private def chart : (k : ℕ) → Cell k → Cube k → Cube 1
  | 0, b, _ => endPt b
  | 1, _, u => u
  | _ + 2, c, _ => c.elim

private lemma endPt_injective : Function.Injective endPt := fun b b' h => by
  have h0 : (endPt b).1 0 = (endPt b').1 0 := by rw [h]
  change (if b then (1 : ℝ) else 0) = if b' then 1 else 0 at h0
  cases b <;> cases b' <;> simp_all

private lemma endPt_notMem (b : Bool) : endPt b ∉ cubeInterior 1 := fun h => by
  have h0 := h 0
  change 0 < (if b then (1 : ℝ) else 0) ∧ (if b then (1 : ℝ) else 0) < 1 at h0
  cases b <;> simp at h0

private lemma isFaceEmbedding_id (k : ℕ) : IsFaceEmbedding k k id :=
  ⟨isometry_id, fun _ => none, by simp, by ext; simp [cubeFace]⟩

private lemma isFaceEmbedding_endPt (b : Bool) : IsFaceEmbedding 0 1 fun _ => endPt b := by
  refine ⟨isometry_subsingleton, fun _ => some b, by simp, ?_⟩
  ext v
  constructor
  · rintro ⟨-, rfl⟩ i b' hb
    obtain rfl := Option.some.inj hb
    rfl
  · intro hv
    exact ⟨⟨WithLp.toLp 2 fun _ => 0, fun i => i.elim0⟩, cube_one_ext (hv 0 b rfl).symm⟩

private lemma dist_le_sum {r : ℕ} (p : Fin (r + 1) → Cube 1) :
    dist (p 0) (p (Fin.last r)) ≤ ∑ i : Fin r, dist (p i.castSucc) (p i.succ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    exact (dist_triangle _ (p (Fin.last r).castSucc) _).trans
      (add_le_add (ih fun i => p i.castSucc) le_rfl)

private lemma dist_chart_le : ∀ (k : ℕ) (c : Cell k) (u v : Cube k),
    dist (chart k c u) (chart k c v) ≤ dist u v
  | 0, _, _, _ => by simp [chart]
  | 1, _, _, _ => le_rfl
  | _ + 2, c, _, _ => c.elim

/-- The unit segment, with one edge and two vertices. -/
private def segment : CubicalComplex 1 (Cube 1) where
  Cell := Cell
  chart := chart
  dimension
    | 0, _ => Nat.zero_le _
    | 1, _ => le_rfl
    | _ + 2, ⟨c⟩ => c.elim
  embedding
    | 0, _ => .of_subsingleton _
    | 1, _ => .id
    | _ + 2, c => c.elim
  cover x := ⟨1, (), x, rfl⟩
  interiors
    | 0, 0, _, _, _, _, _, _, h => ⟨rfl, heq_of_eq (endPt_injective h)⟩
    | 0, 1, b, _, _, v, _, hv, h =>
      absurd (show endPt b ∈ cubeInterior 1 from (show endPt b = v from h) ▸ hv) (endPt_notMem b)
    | 1, 0, _, b, u, _, hu, _, h =>
      absurd (show endPt b ∈ cubeInterior 1 from (show u = endPt b from h) ▸ hu) (endPt_notMem b)
    | 1, 1, _, _, _, _, _, _, _ => ⟨rfl, HEq.rfl⟩
    | _ + 2, _, c, _, _, _, _, _, _ => c.elim
    | _, _ + 2, _, d, _, _, _, _, _ => d.elim
  faces
    | 0, b, a => ⟨0, b, id, isFaceEmbedding_id 0, by ext; simp [cubeFace], rfl⟩
    | 1, c, a => by
      rcases ha : a 0 with _ | b
      · refine ⟨1, c, id, isFaceEmbedding_id 1, ?_, rfl⟩
        ext u
        simp [cubeFace, Fin.forall_fin_one, ha]
      · obtain ⟨h1, a', h2, h3⟩ := isFaceEmbedding_endPt b
        refine ⟨0, b, fun _ => endPt b, ⟨h1, a', h2, h3⟩, ?_, rfl⟩
        ext v
        constructor
        · rintro ⟨-, rfl⟩ i b' hb
          obtain rfl : i = 0 := Subsingleton.elim _ _
          obtain rfl := Option.some.inj (ha.symm.trans hb)
          rfl
        · intro hv
          exact ⟨⟨WithLp.toLp 2 fun _ => 0, fun i => i.elim0⟩, cube_one_ext (hv 0 b ha).symm⟩
    | _ + 2, c, _ => c.elim
  gluing
    | 0, 0, b, b', u, v, h => by
      obtain rfl := endPt_injective h
      exact ⟨0, b, id, id, u, isFaceEmbedding_id 0, isFaceEmbedding_id 0, rfl, rfl, rfl,
        Subsingleton.elim _ _⟩
    | 0, 1, b, _, u, _, h => ⟨0, b, id, fun _ => endPt b, u, isFaceEmbedding_id 0,
        isFaceEmbedding_endPt b, rfl, rfl, rfl, h⟩
    | 1, 0, _, b, _, v, h => ⟨0, b, fun _ => endPt b, id, v, isFaceEmbedding_endPt b,
        isFaceEmbedding_id 0, rfl, rfl, h.symm, rfl⟩
    | 1, 1, c, _, u, _, h => ⟨1, c, id, id, u, isFaceEmbedding_id 1, isFaceEmbedding_id 1, rfl, rfl,
        rfl, h⟩
    | _ + 2, _, c, _, _, _, _ => c.elim
    | _, _ + 2, _, d, _, _, _ => d.elim
  lengthMetric x y := by
    refine le_antisymm (le_csInf ?_ ?_) (csInf_le ⟨0, ?_⟩ ?_)
    · exact ⟨_, 1, ![x, y], fun _ => 1, fun _ => (), fun _ => x, fun _ => y, rfl, rfl,
        fun i => by obtain rfl := Subsingleton.elim i 0; exact ⟨rfl, rfl⟩, rfl⟩
    · rintro _ ⟨r, p, k, c, a, b, rfl, rfl, h, rfl⟩
      refine (dist_le_sum p).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← (h i).1, ← (h i).2]
      exact dist_chart_le _ _ _ _
    · rintro _ ⟨r, p, k, c, a, b, -, -, -, rfl⟩
      exact Finset.sum_nonneg fun _ _ => dist_nonneg
    · exact ⟨1, ![x, y], fun _ => 1, fun _ => (), fun _ => x, fun _ => y, rfl, rfl,
        fun i => by obtain rfl := Subsingleton.elim i 0; exact ⟨rfl, rfl⟩, by simp⟩

/-- The face atlas of the segment: the edge is the only cube at each end. -/
private noncomputable def atlas : FaceAtlas segment where
  face _ s := (s.2 : Bool)
  faceImage _ s := by
    change Set.range (fun _ : Cube 0 => endPt s.2) = (fun u : Cube 1 => u) '' sideFace 1 s
    rw [Set.image_id']
    ext v
    constructor
    · rintro ⟨-, rfl⟩
      rfl
    · intro hv
      refine ⟨⟨WithLp.toLp 2 fun _ => 0, fun i => i.elim0⟩, cube_one_ext ?_⟩
      have h : v.1 s.1 = if s.2 then 1 else 0 := hv
      rw [Subsingleton.elim s.1 0] at h
      exact h.symm
  degree _ := 1
  degree_pos _ := one_pos
  neighbor _ _ := ()
  neighbor_injective _ _ _ _ := Subsingleton.elim _ _
  neighbor_complete _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ v _ => ⟨v, rfl⟩⟩
  identify _ _ _ := IsometryEquiv.refl _
  identify_face _ _ _ _ _ := rfl
  identify_self _ _ _ _ := rfl

example : LocallyFinite fun c : Σ k, segment.Cell k => Set.range (segment.chart c.1 c.2) := by
  have : Finite (Σ k, segment.Cell k) := by
    refine Finite.of_surjective (β := Σ k, segment.Cell k)
      (fun o : Option Bool => o.elim ⟨1, ()⟩ fun b => ⟨0, b⟩) ?_
    rintro ⟨_ | _ | k, c⟩
    · exact ⟨some c, rfl⟩
    · exact ⟨none, rfl⟩
    · exact c.elim
  exact locallyFinite_of_finite _

example : (incidenceGraph segment).Connected := by
  have h : ∀ x, (incidenceGraph segment).Reachable (Sum.inl ()) x := by
    rintro (_ | b)
    · exact .refl _
    · exact SimpleGraph.Adj.reachable (show Incident segment () b from fun v _ => ⟨v, rfl⟩)
  exact { preconnected := fun x y => (h x).symm.trans (h y), nonempty := ⟨Sum.inl ()⟩ }

example : foldCoordinate 1 = 1 := by
  rw [foldCoordinate_of_mem (j := 1) (by norm_num) (by norm_num), ite_eq_right (by decide)]
  norm_num

example : foldCoordinate (3 / 2) = 1 / 2 := by
  rw [foldCoordinate_of_mem (j := 1) (by norm_num) (by norm_num), ite_eq_right (by decide)]
  norm_num

example : foldCoordinate (-1 / 4) = 1 / 4 := by
  rw [foldCoordinate_of_mem (j := -1) (by norm_num) (by norm_num), ite_eq_right (by decide)]
  norm_num

example : reflectOnce (-1 / 4) = 1 / 4 := by norm_num [reflectOnce]

example : reflectOnce (5 / 4) = 3 / 4 := by norm_num [reflectOnce]

example : reflectOnce (1 / 2) = 1 / 2 := by norm_num [reflectOnce]

/-- A move by `-1/2` from `1/4` is reflected at the end `0` and returns to `1/4`. -/
example : walkStep segment atlas ((), pt (1 / 4) (by norm_num)) (0, -1 / 2, 0) =
    ((), pt (1 / 4) (by norm_num)) := by
  set u := pt (1 / 4) (by norm_num) with hu
  have hv : (WithLp.toLp 2 (Function.update (fun i => u.1 i) 0
      (reflectOnce (u.1 0 + -1 / 2))) : EuclideanSpace ℝ (Fin 1)) = u.1 := by
    ext i
    obtain rfl := Subsingleton.elim i 0
    refine (Function.update_self (0 : Fin 1) _ fun i => u.1 i).trans ?_
    change reflectOnce (1 / 4 + -1 / 2) = 1 / 4
    norm_num [reflectOnce]
  have hmem : ∀ i, (WithLp.toLp 2 (Function.update (fun i => u.1 i) 0
      (reflectOnce (u.1 0 + -1 / 2))) : EuclideanSpace ℝ (Fin 1)) i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => by rw [hv]; exact u.2 i
  unfold walkStep
  refine (dite_eq_left hmem).trans ?_
  refine (ite_eq_left (Or.inl (show (1 / 4 : ℝ) + -1 / 2 < 0 by norm_num))).trans ?_
  exact Prod.ext rfl (Subtype.ext hv)

end DomainsTest.Biology.CubicalRandomWalk
