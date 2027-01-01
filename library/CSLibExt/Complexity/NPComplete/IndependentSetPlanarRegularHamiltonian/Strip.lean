/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Ports
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.CloseTriangle
import MathlibExt.GraphTheory.PlanarQueueNumber.GenericDrawing
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous insertion along edges of a plane drawing

At width zero, the new vertices project to the interiors of their supporting edges. Edges
on distinct supports with no common vertex are already disjoint then. Edges on one support
use the line tests of the integer template at every positive width.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

open SimpleGraph Set Filter Topology
open SimpleGraph.PlanarGrid (Point mix ray segment_iff mix_inj)
open MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted (cross)
open PlanarQueueNumber.Geometry (Separated generic_drawing_near closed_segment_contact)
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung (segment_comm segment_sep ori')

noncomputable section

variable {d : Bool} {n c m : ℕ}

private theorem segment_eq {V : Type} (p : V → Point) {a b u v : V}
    (h : ({a, b} : Set V) = {u, v}) : Segment (p a) (p b) = Segment (p u) (p v) := by
  rcases pair_eq_pair_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_comm _ _

private theorem planar_motion {H : SimpleGraph (Fin m)} (p : ℝ → Fin m → Point)
    (hc : ∀ v, Continuous fun t ↦ p t v)
    (hs : ∀ a b u v, H.Adj a b → H.Adj u v → a ≠ u → a ≠ v → b ≠ u → b ≠ v →
      (∀ ⦃z⦄, z ∈ Segment (p 0 a) (p 0 b) → z ∉ Segment (p 0 u) (p 0 v)) ∨
      (∀ t : ℝ, 0 < t → ∀ ⦃z⦄, z ∈ Segment (p t a) (p t b) → z ∉ Segment (p t u) (p t v))) :
    H.IsPlanar := by
  suffices ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Separated H (p t) by
    obtain ⟨t, ht⟩ := ev.exists
    obtain ⟨f, _, hi, hf, _⟩ := generic_drawing_near ht (U := Set.univ) univ_mem
    exact .inr ⟨f, hi, fun _ _ he ↦ hi.ne he.ne, hf⟩
  unfold Separated
  refine eventually_all.mpr fun a ↦ eventually_all.mpr fun b ↦ eventually_all.mpr fun u ↦
    eventually_all.mpr fun v ↦ eventually_all.mpr fun ab ↦ eventually_all.mpr fun uv ↦
    eventually_all.mpr fun au ↦ eventually_all.mpr fun av ↦ eventually_all.mpr fun bu ↦
    eventually_all.mpr fun bv ↦ ?_
  rcases hs a b u v ab uv au av bu bv with h | h
  · have closed := closed_segment_contact (hc a) (hc b) (hc u) (hc v)
    exact nhdsWithin_le_nhds (closed.isOpen_compl.mem_nhds (x := 0)
      (fun ⟨_, hz, hw⟩ ↦ h hz hw))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun ⟨_, hz, hw⟩ ↦ h t ht hz hw

private def place (D : ℝ) (a b : Point) (t : ℝ) (x : ℤ × ℤ) : Point :=
  (a.1 + x.1 / D * (b.1 - a.1) - t * x.2 * (b.2 - a.2),
   a.2 + x.1 / D * (b.2 - a.2) + t * x.2 * (b.1 - a.1))

private theorem turn_place (D : ℝ) (a b : Point) (t : ℝ) (x y z : ℤ × ℤ) :
    ori' (place D a b t x) (place D a b t y) (place D a b t z) =
      (t / D * ((b.1 - a.1)^2 + (b.2 - a.2)^2)) * (cross x y z : ℝ) := by
  simp only [ori', place, cross, Int.cast_sub, Int.cast_mul]
  ring

private theorem sep_pair {D : ℝ} (hD : 0 < D) {a b : Point} (hab : a ≠ b)
    {t : ℝ} (ht : 0 < t) (x y u v : ℤ × ℤ) (h : 0 < cross x y u * cross x y v) :
    ∀ ⦃z⦄, z ∈ Segment (place D a b t x) (place D a b t y) →
      z ∉ Segment (place D a b t u) (place D a b t v) := by
  have hnorm : 0 < (b.1 - a.1)^2 + (b.2 - a.2)^2 := by
    by_cases hx : b.1 = a.1
    · have hy : b.2 ≠ a.2 := fun e ↦ hab (Prod.ext hx e).symm
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)
  have hf := mul_pos (div_pos ht hD) hnorm
  intro z hz he
  apply segment_sep _ _ _ _ _ ⟨hz, he⟩
  rw [turn_place, turn_place, mul_mul_mul_comm]
  exact mul_pos (mul_pos hf hf) (by exact_mod_cast h)

private theorem sep_template (B : Piece d) {a b : Point} (hab : a ≠ b) {t : ℝ} (ht : 0 < t)
    {e f : ℕ × ℕ} (he : e ∈ framed (width d) B.edges) (hf : f ∈ framed (width d) B.edges)
    (ac : e.1 ≠ f.1) (ad : e.1 ≠ f.2) (bc : e.2 ≠ f.1) (bd : e.2 ≠ f.2) :
    let q := place B.scale a b t ∘ B.point
    ∀ ⦃z⦄, z ∈ Segment (q e.1) (q e.2) → z ∉ Segment (q f.1) (q f.2) := by
  have h := B.separate e he f hf
  simp only [apart, decide_eq_true_eq, ac, ad, bc, bd, false_or] at h
  have hd : (0 : ℝ) < B.scale := by exact_mod_cast B.pos
  intro q z hz hw
  rcases h with h | h
  · exact sep_pair hd hab ht _ _ _ _ h hz hw
  exact sep_pair hd hab ht _ _ _ _ h hw hz

-- A collapsed endpoint cannot be an old vertex unless it is that very vertex.
private def Foot (p : Fin n → Point) (q : Fin m → Point) (old : Fin n → Fin m)
    (i j : Fin n) (x : Fin m) : Prop :=
  ∃ s ∈ Icc (0 : ℝ) 1, q x = mix (p i) (p j) s ∧
    (s = 0 → x = old i) ∧ (s = 1 → x = old j)

private def Trace (p : Fin n → Point) (q : Fin m → Point) (old : Fin n → Fin m)
    (i j : Fin n) (x y : Fin m) : Prop :=
  ∀ ⦃z⦄, z ∈ Segment (q x) (q y) → z ∈ Segment (p i) (p j) ∧
    ∀ w ∈ ({i, j} : Set _), z = p w → old w ∈ ({x, y} : Set _)

private theorem trace_of_feet {p : Fin n → Point} {q : Fin m → Point} {old : Fin n → Fin m}
    {i j : Fin n} {x y : Fin m} (ne : p i ≠ p j)
    (hx : Foot p q old i j x) (hy : Foot p q old i j y) : Trace p q old i j x y := by
  obtain ⟨s, ⟨hs, hs'⟩, ex, x₀, x₁⟩ := hx
  obtain ⟨t, ⟨ht, ht'⟩, ey, y₀, y₁⟩ := hy
  intro z hz
  obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := segment_iff.mp hz
  let v := (1 - u) * s + u * t
  have e : mix (q x) (q y) u = mix (p i) (p j) v := by
    rw [ex, ey]
    ext <;> simp [mix, ray, v] <;> ring
  rw [e]
  have hu₀ : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  have lo : 0 ≤ v := add_nonneg (mul_nonneg hu₀ hs) (mul_nonneg hu ht)
  have hi : v ≤ 1 := by
    unfold v
    nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hs'), mul_nonneg hu (sub_nonneg.mpr ht')]
  refine ⟨segment_iff.mpr ⟨v, ⟨lo, hi⟩, rfl⟩, ?_⟩
  intro w hw he
  simp only [mem_insert_iff, mem_singleton_iff] at hw ⊢
  rcases hw with rfl | rfl
  · have h0 : v = 0 := mix_inj ne (by simpa [mix, ray] using he)
    by_cases h : s = 0
    · exact .inl (x₀ h).symm
    by_cases k : t = 0
    · exact .inr (y₀ k).symm
    have := mul_pos (sub_pos.mpr (show u < 1 from hu'.lt_of_ne (by
      rintro rfl
      simp [v, k] at h0))) (hs.lt_of_ne (Ne.symm h))
    exact False.elim ((add_pos_of_pos_of_nonneg this (mul_nonneg hu ht)).ne' h0)
  · have h1 : v = 1 := mix_inj ne (by simpa [mix, ray] using he)
    by_cases h : s = 1
    · exact .inl (x₁ h).symm
    by_cases k : t = 1
    · exact .inr (y₁ k).symm
    have hu1 : u < 1 := hu'.lt_of_ne (by rintro rfl; simp [v, k] at h1)
    unfold v at h1
    nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr (hs'.lt_of_ne h)),
      mul_nonneg hu (sub_nonneg.mpr ht')]

variable (B : Piece d) (E : (Fin n ⊕ Fin c × Fin (width d)) ≃ Fin m)
  (L R : Fin c → Fin n)

/-- The vertex at local index `k` in copy `r`. Index `width d` denotes the left old vertex,
and all larger indices denote the right old vertex. -/
@[expose] public def site (E : (Fin n ⊕ Fin c × Fin (width d)) ≃ Fin m)
    (L R : Fin c → Fin n) (r : Fin c) (k : ℕ) : Fin m :=
  if h : k < width d then E (.inr (r, ⟨k, h⟩))
  else if k = width d then E (.inl (L r)) else E (.inl (R r))

/-- A pair of vertices comes from one of the edges of the indicated framed copy,
with either orientation. -/
@[expose] public def InCopy (B : Piece d) (E : (Fin n ⊕ Fin c × Fin (width d)) ≃ Fin m)
    (L R : Fin c → Fin n) (r : Fin c) (x y : Fin m) : Prop :=
  ∃ e ∈ framed (width d) B.edges,
    ({x, y} : Set _) = {site E L R r e.1, site E L R r e.2}

private def motion (p : Fin n → Point) (t : ℝ) (x : Fin m) : Point :=
  Sum.elim p (fun z ↦ place B.scale (p (L z.1)) (p (R z.1)) t (B.point z.2.val)) (E.symm x)

private theorem motion_site (p : Fin n → Point) (t : ℝ) (r : Fin c) (k : ℕ)
    (hk : k ≤ width d + 1) : motion B E L R p t (site E L R r k) =
      place B.scale (p (L r)) (p (R r)) t (B.point k) := by
  by_cases h : k < width d
  · simp [motion, site, h]
  have hD : (B.scale : ℝ) ≠ 0 := (show (0 : ℝ) < B.scale by exact_mod_cast B.pos).ne'
  rcases show k = width d ∨ k = width d + 1 by omega with rfl | rfl
  · simp [motion, site, B.start, place]
  simp [motion, site, B.finish, place, hD]

private theorem foot_site (p : Fin n → Point) (r : Fin c) (k : ℕ) :
    Foot p (motion B E L R p 0) (fun i ↦ E (.inl i)) (L r) (R r) (site E L R r k) := by
  by_cases h : k < width d
  · have hd : (0 : ℝ) < B.scale := by exact_mod_cast B.pos
    have hp : (0 : ℝ) < (B.point k).1 := by exact_mod_cast (B.inside k h).1
    have hx : ((B.point k).1 : ℝ) < B.scale := by exact_mod_cast (B.inside k h).2
    have lo := div_pos hp hd
    have hi := (div_lt_one hd).mpr hx
    refine ⟨_, ⟨lo.le, hi.le⟩, ?_, fun he ↦ (lo.ne' he).elim, fun he ↦ (hi.ne he).elim⟩
    rw [motion_site B E L R p 0 r k (by omega)]
    ext <;> simp [place, mix, ray]
  unfold site
  rw [dite_eq_right h]
  split
  · exact ⟨0, by simp, by simp [motion, mix, ray], fun _ ↦ rfl, by simp⟩
  exact ⟨1, by simp, by simp [motion, mix, ray], by simp, fun _ ↦ rfl⟩

private theorem frame_bounds {e : ℕ × ℕ} (he : e ∈ framed (width d) B.edges) :
    e.1 ≤ width d + 1 ∧ e.2 ≤ width d + 1 := by
  simp only [framed, List.mem_cons] at he
  rcases he with rfl | rfl | rfl | h
  · simp
  · simp
  · simp only; omega
  have := B.bounds e h
  omega

private theorem same_copy (p : Fin n → Point) {r : Fin c} (hne : p (L r) ≠ p (R r))
    {x y u v : Fin m} (hxy : InCopy B E L R r x y) (huv : InCopy B E L R r u v)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) (t : ℝ) (ht : 0 < t) :
    let q := motion B E L R p t
    ∀ ⦃z⦄, z ∈ Segment (q x) (q y) → z ∉ Segment (q u) (q v) := by
  obtain ⟨e, he, h₁⟩ := hxy
  obtain ⟨f, hf, h₂⟩ := huv
  have dis : Disjoint ({x, y} : Set _) {u, v} := by
    simp [Ne.symm xu, Ne.symm xv, Ne.symm yu, Ne.symm yv]
  rw [h₁, h₂] at dis
  have neq (a b : ℕ) (ha : a = e.1 ∨ a = e.2) (hb : b = f.1 ∨ b = f.2) : a ≠ b := by
    rintro rfl
    refine Set.disjoint_left.mp dis (show site E L R r a ∈ _ from ?_) ?_
    · rcases ha with rfl | rfl <;> simp
    · rcases hb with rfl | rfl <;> simp
  intro q z h k
  rw [segment_eq q h₁] at h
  rw [segment_eq q h₂] at k
  unfold q at h k
  rw [motion_site B E L R p t r _ (frame_bounds B he).1,
    motion_site B E L R p t r _ (frame_bounds B he).2] at h
  rw [motion_site B E L R p t r _ (frame_bounds B hf).1,
    motion_site B E L R p t r _ (frame_bounds B hf).2] at k
  exact sep_template B hne ht he hf (neq _ _ (.inl rfl) (.inl rfl))
    (neq _ _ (.inl rfl) (.inr rfl)) (neq _ _ (.inr rfl) (.inl rfl))
    (neq _ _ (.inr rfl) (.inr rfl)) h k

/-- Insert framed copies on distinct unoriented edges of a finite planar graph. Every edge
of `H` must be an old edge or belong to one of the copies. The numbering `E` includes all
vertices. This uses `PlanarQueueNumber.Geometry.closed_segment_contact` and
`PlanarQueueNumber.Geometry.generic_drawing_near` for the two perturbations. -/
public theorem planar_insertion {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (hp : G.IsPlanar) (edge : ∀ r, G.Adj (L r) (R r))
    (unique : ∀ r s, ({L r, R r} : Set _) = {L s, R s} → r = s)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i j, G.Adj i j ∧ x = E (.inl i) ∧ y = E (.inl j)) ∨ ∃ r, InCopy B E L R r x y) :
    H.IsPlanar := by
  obtain ⟨p, hi, clear, _⟩ := PlanarQueueNumber.Geometry.generic_drawing hp
  let old (i) := E (.inl i)
  let q := motion B E L R p
  have orig (i t) : q t (old i) = p i := by simp [q, motion, old]
  have describe {x y} (h : H.Adj x y) : ∃ i j, G.Adj i j ∧ Trace p (q 0) old i j x y ∧
      (x = old i ∧ y = old j ∨ ∃ r, i = L r ∧ j = R r) ∧
      ∀ r, ({i, j} : Set _) = {L r, R r} → InCopy B E L R r x y := by
    rcases cover h with ⟨i, j, he, rfl, rfl⟩ | ⟨r, hr⟩
    · refine ⟨i, j, he, ?_, .inl ⟨rfl, rfl⟩, ?_⟩
      · change Trace p (q 0) old i j (old i) (old j)
        intro z hz
        rw [orig, orig] at hz
        refine ⟨hz, ?_⟩
        intro w hw _
        rcases (show w = i ∨ w = j by simpa using hw) with rfl | rfl <;> simp
      · intro r hr
        refine ⟨(width d, width d + 1), by simp [framed], ?_⟩
        rcases pair_eq_pair_iff.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [site, pair_comm]
    · refine ⟨L r, R r, edge r, ?_, .inr ⟨r, rfl, rfl⟩, ?_⟩
      · obtain ⟨e, _, hxy⟩ := hr
        rcases pair_eq_pair_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact trace_of_feet (hi.ne (edge r).ne) (foot_site B E L R p r _)
            (foot_site B E L R p r _)
      · intro s hs
        exact unique r s hs ▸ hr
  apply planar_motion q
  · intro v
    unfold q motion
    cases E.symm v with
    | inl i => exact continuous_const
    | inr a => simp only [Sum.elim_inr, place]; fun_prop
  intro x y u v hxy huv xu xv yu yv
  obtain ⟨i, j, hij, h₁, src, lift₁⟩ := describe hxy
  obtain ⟨a, b, hab, h₂, dst, lift₂⟩ := describe huv
  by_cases h : ({i, j} : Set _) = {a, b}
  · right
    obtain ⟨r, er⟩ : ∃ r, ({i, j} : Set _) = {L r, R r} := by
      rcases src with ⟨rfl, rfl⟩ | ⟨r, rfl, rfl⟩
      · rcases dst with ⟨rfl, rfl⟩ | ⟨r, rfl, rfl⟩
        · rcases pair_eq_pair_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
        · exact ⟨r, h⟩
      · exact ⟨r, rfl⟩
    exact same_copy B E L R p (hi.ne (edge r).ne) (lift₁ r er) (lift₂ r (h.symm.trans er))
      xu xv yu yv
  left
  intro z hz hw
  obtain ⟨hz', p₁⟩ := h₁ hz
  obtain ⟨hw', p₂⟩ := h₂ hw
  obtain ⟨ha, hb⟩ := clear hij hab h ⟨hz', hw'⟩
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  obtain ⟨w, hwi, hwz⟩ : ∃ w ∈ ({i, j} : Set _), z = p w :=
    ha.elim (fun e ↦ ⟨i, by simp, e⟩) (fun e ↦ ⟨j, by simp, e⟩)
  have hwa : w ∈ ({a, b} : Set _) := by simpa [hwz, hi.eq_iff] using hb
  have hx := p₁ w hwi hwz
  have hy := p₂ w hwa hwz
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy
  grind

end

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
