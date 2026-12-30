/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.PortDrawing
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Completing a drawing by bridges and separate components
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness

open Set Filter Metric Topology
open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

private noncomputable def toC (p : GridPoint) := Complex.equivRealProdLm.symm (realPt p)

private theorem certified {T : Type} {R : SimpleGraph T} (f : T → GridPoint)
    (E : T → T → Bool) (he : ∀ i j, R.Adj i j → E i j)
    (hinj : Function.Injective f)
    (hp : ∀ i j k, E i j → k ≠ i → k ≠ j → apart (f i) (f j) (f k) (f k))
    (hc : ∀ i j k l, E i j → E k l → ¬(i = k ∧ j = l ∨ i = l ∧ j = k) →
      apart (f i) (f j) (f k) (f l)) : Clean R (toC ∘ f) := by
  let e := Complex.equivRealProdLm
  have hseg (p q : GridPoint) (z : ℂ) (h : z ∈ segment ℝ (toC p) (toC q)) :
      e z ∈ SimpleGraph.Segment (realPt p) (realPt q) := by
    have hh := Set.mem_image_of_mem e.toLinearMap.toAffineMap h
    rw [image_segment] at hh
    change e z ∈ segment ℝ (e (e.symm (realPt p))) (e (e.symm (realPt q))) at hh
    simpa only [segment_eq_segment, LinearEquiv.apply_symm_apply] using hh
  have hi : Function.Injective (toC ∘ f) := by
    intro x y h
    have hh := e.symm.injective h
    apply hinj
    exact Prod.ext (Int.cast_inj (α := ℝ) |>.mp (congrArg Prod.fst hh))
      (Int.cast_inj (α := ℝ) |>.mp (congrArg Prod.snd hh))
  have test {i j k l : T} {z : ℂ} (ht : apart (f i) (f j) (f k) (f l))
      (h1 : z ∈ segment ℝ (toC (f i)) (toC (f j)))
      (h2 : z ∈ segment ℝ (toC (f k)) (toC (f l))) :
      z = toC (f i) ∨ z = toC (f j) := by
    have h := (apart_sound ht (hseg _ _ _ h1) (hseg _ _ _ h2)).1
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, toC, ← e.eq_symm_apply] using h
  refine ⟨hi, ?_, ?_⟩
  · intro i j k h h1
    by_contra! hn
    exact (test (hp i j k (he _ _ h) hn.1 hn.2) h1 (left_mem_segment ..)).elim
      (hi.ne hn.1) (hi.ne hn.2)
  · intro i j k l h h' hn _ h1 h2
    exact test (hc _ _ _ _ (he _ _ h) (he _ _ h') (mt Set.pair_eq_pair_iff.mpr hn)) h1 h2

private def capPattern : Option (Fin 5) → GridPoint
  | none => (0, 0)
  | some i => match i.val with
    | 0 => (1, 0)
    | 1 => (3, -3)
    | 2 => (3, 3)
    | 3 => (7, 0)
    | _ => (4, 0)

private def fourPattern : Option (Fin 4) → GridPoint
  | none => (0, 0)
  | some i => match i.val with
    | 0 => (1, 0)
    | 1 => (3, -3)
    | 2 => (3, 3)
    | _ => (2, 0)

private def rooted {T : Type} (H : SimpleGraph T) (root : Option T) : SimpleGraph (Option T) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | none, some j => root = some j
    | some i, some j => H.Adj i j
    | _, _ => False

private def capCode : Option (Fin 5) → Option (Fin 5) → Bool
  | none, none => false
  | some i, none | none, some i => i == 0
  | some i, some j => i != j && ((i == 0 && (j == 1 || j == 2)) ||
      (j == 0 && (i == 1 || i == 2)) || (i != 0 && j != 0 && (3 ≤ i.val || 3 ≤ j.val)))

private theorem cap_clean : Clean (rooted cap (some 0)) (toC ∘ capPattern) := by
  apply certified capPattern capCode
  · rintro (_ | i) (_ | j) h <;> simp [rooted, cap, SimpleGraph.fromRel_adj, capCode] at h ⊢ <;>
      grind
  all_goals decide +kernel

private theorem four_clean : Clean (rooted (⊤ : SimpleGraph (Fin 4)) none) (toC ∘ fourPattern) := by
  let E (u v : Option (Fin 4)) := u.isSome && v.isSome && u != v
  apply certified fourPattern E
  · rintro (_ | i) (_ | j) h <;> simp [rooted, SimpleGraph.fromRel_adj, E] at h ⊢
    grind
  all_goals (try simp only [E]); decide +kernel

private def Wedge (x : ℂ) := 0 ≤ x.re ∧ -x.re ≤ x.im ∧ x.im ≤ x.re

private theorem wedge_segment {x y z : ℂ} (hx : Wedge x) (hy : Wedge y)
    (hz : z ∈ segment ℝ x y) : Wedge z := by
  obtain ⟨s, t, hs, ht, he, rfl⟩ := hz
  simp only [Wedge, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at hx hy ⊢
  refine ⟨add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1), ?_,
    add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hs) (mul_le_mul_of_nonneg_left hy.2.2 ht)⟩
  linarith only [mul_le_mul_of_nonneg_left hx.2.1 hs, mul_le_mul_of_nonneg_left hy.2.1 ht]

private noncomputable def place (o : ℂ) (k t : ℝ) (z : ℂ) : ℂ :=
  o + t • (⟨z.re, k * z.re + z.im⟩ : ℂ)

private theorem place_inj (o : ℂ) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    Function.Injective (place o k t) := by
  intro u v h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [place, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
    smul_eq_mul, add_right_inj, mul_right_inj' ht.ne'] at h1 h2
  rw [h1] at h2
  exact Complex.ext h1 (add_left_cancel h2)

private theorem place_segment {o u v z : ℂ} {k t : ℝ}
    (hz : z ∈ segment ℝ (place o k t u) (place o k t v)) :
    ∃ w ∈ segment ℝ u v, place o k t w = z := by
  obtain ⟨s, r, hs, hr, he, rfl⟩ := hz
  refine ⟨_, ⟨s, r, hs, hr, he, rfl⟩, ?_⟩
  have h : r = 1 - s := by linarith
  apply Complex.ext <;> simp only [place, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, h] <;> ring

private noncomputable def slope (z : ℂ) := z.im / z.re

private theorem wedge_slope (o : ℂ) (k : ℝ) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : Wedge z)
    (hne : place o k t z ≠ o) :
    k - 1 ≤ slope (place o k t z - o) ∧ slope (place o k t z - o) ≤ k + 1 := by
  have hp : 0 < z.re := hz.1.lt_of_ne fun h => by
    have he : z = 0 := Complex.ext h.symm (by simp; linarith [hz.2.1, hz.2.2])
    exact hne (by rw [he]; simp [place, Complex.ext_iff])
  simp only [slope, place, add_sub_cancel_left, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [le_div_iff₀ (mul_pos ht hp), div_le_iff₀ (mul_pos ht hp)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hz.2.1 ht.le]
  · linarith only [mul_le_mul_of_nonneg_left hz.2.2 ht.le]

variable {V T : Type} {G : SimpleGraph V} {H : SimpleGraph T} {n : ℕ}

-- Pasting clean drawings needs only separation between different pieces. Include
-- degenerate segments so the same argument also covers vertex coincidences.
private theorem paste {I : Type} {A : I → Type} (P : ∀ i, SimpleGraph (A i))
    (j : ∀ i, A i → V) (f : V → ℂ) (good : ∀ i, Clean (P i) (f ∘ j i))
    (covers : ∀ v, ∃ i x, j i x = v)
    (edges : ∀ u v, G.Adj u v → ∃ i x y, j i x = u ∧ j i y = v ∧ (P i).Adj x y)
    (separate : ∀ i k, i ≠ k → ∀ x y u v, (x = y ∨ (P i).Adj x y) →
      (u = v ∨ (P k).Adj u v) → ∀ z ∈ segment ℝ (f (j i x)) (f (j i y)),
        z ∈ segment ℝ (f (j k u)) (f (j k v)) →
          ∃ w, (w = j i x ∨ w = j i y) ∧ (w = j k u ∨ w = j k v) ∧ f w = z) :
    Clean G f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨i, x, rfl⟩ := covers x
    obtain ⟨k, y, rfl⟩ := covers y
    by_cases he : i = k
    · subst k; exact congrArg (j i) ((good i).inj h)
    obtain ⟨w, hw, hw', _⟩ := separate i k he x x y y (.inl rfl) (.inl rfl) _
      (left_mem_segment ..) (by rw [h]; exact left_mem_segment ..)
    exact (hw.elim id id).symm.trans (hw'.elim id id)
  · intro u v w hu hw
    obtain ⟨i, x, y, rfl, rfl, he⟩ := edges _ _ hu
    obtain ⟨k, a, rfl⟩ := covers w
    by_cases hn : i = k
    · subst k; exact ((good i).avoid (z := a) he hw).imp (congrArg _) (congrArg _)
    obtain ⟨_, h1, h2, _⟩ := separate i k hn x y a a (.inr he) (.inl rfl) _ hw
      (left_mem_segment ..)
    exact (h2.elim id id) ▸ h1
  · intro u v w x hu hw hn z h1 h2
    obtain ⟨i, a, b, rfl, rfl, he⟩ := edges _ _ hu
    obtain ⟨k, c, d, rfl, rfl, hg⟩ := edges _ _ hw
    by_cases h : i = k
    · subst k
      refine (good i).meet he hg ?_ h1 h2
      intro hxy
      apply hn
      simpa only [Set.image_pair] using congrArg (Set.image (j i)) hxy
    obtain ⟨w, ht, _, rfl⟩ := separate i k h a b c d (.inr he) (.inr hg) z h1 h2
    exact ht.imp (congrArg _) (congrArg _)

private theorem placed_clean {g : T → ℂ} (h : Clean H g) (o : ℂ) (k : ℝ) {t : ℝ}
    (ht : 0 < t) : Clean H (place o k t ∘ g) := by
  have hi := place_inj o k ht
  refine ⟨hi.comp h.inj, ?_, ?_⟩
  · intro x y u hxy hu
    obtain ⟨w, hw, he⟩ := place_segment hu
    rw [hi he] at hw
    exact h.avoid hxy hw
  · intro x y u v hxy huv hn z hz hz'
    obtain ⟨w, hw, rfl⟩ := place_segment hz
    obtain ⟨w', hw', he⟩ := place_segment hz'
    rw [hi he] at hw'
    exact (h.meet hxy huv hn hw hw').imp (congrArg _) (congrArg _)

private theorem on_old {o x z : ℂ} (hz : z ∈ segment ℝ o x) (hn : z ≠ o) :
    slope (z - o) = slope (x - o) := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have ht' : t ≠ 0 := fun h => hn (by simp [h])
  rw [add_sub_cancel_left]
  simp only [slope, Complex.smul_im, Complex.smul_re, smul_eq_mul, mul_div_mul_left _ _ ht']

private def Around (o : ℂ) (r k : ℝ) (z : ℂ) :=
  dist z o < r ∧ (z ≠ o → k - 1 ≤ slope (z - o) ∧ slope (z - o) ≤ k + 1)

private theorem place_small [Finite T] {g : T → ℂ} (hg : ∀ v, Wedge (g v))
    (o : ℂ) (k : ℝ) {r : ℝ} (hr : 0 < r) : ∃ t : ℝ, 0 < t ∧
      ∀ x y, ∀ z ∈ segment ℝ (place o k t (g x)) (place o k t (g y)), Around o r k z := by
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, place o k t (g x) ∈ ball o r := by
    refine eventually_all.mpr fun x => ?_
    have hc : Continuous fun t => place o k t (g x) := by unfold place; fun_prop
    have hh := (hc.tendsto 0).eventually (isOpen_ball.eventually_mem
      (show place o k 0 (g x) ∈ ball o r by simp [place, hr]))
    exact hh.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hh⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin) h).exists
  refine ⟨t, ht, fun x y z hz => ⟨(convex_ball o r).segment_subset (hh _) (hh _) hz, ?_⟩⟩
  obtain ⟨w, hw, rfl⟩ := place_segment hz
  exact wedge_slope o k ht (wedge_segment (hg x) (hg y) hw)

private theorem avoids_old {f : V → ℂ} {r K : ℝ} (hr : 0 < r)
    (hs : ∀ v w, v ≠ w → 4 * r < dist (f v) (f w))
    (ha : ∀ x y u, G.Adj x y → u ≠ x → u ≠ y →
        ∀ z ∈ segment ℝ (f x) (f y), 2 * r < dist z (f u))
    (hK : ∀ x y, slope (f x - f y) ≤ K) {u x y : V} {k : ℝ} (hk : K + 1 < k) {z : ℂ}
    (h : Around (f u) r k z) (he : x = y ∨ G.Adj x y) (hz : z ∈ segment ℝ (f x) (f y)) :
    z = f u := by
  by_contra hn
  have ht := (h.2 hn).1
  by_cases hx : u = x
  · subst x; rw [on_old hz hn] at ht; linarith [hK y u]
  by_cases hy : u = y
  · subst y; rw [segment_symm] at hz; rw [on_old hz hn] at ht; linarith [hK x u]
  rcases he with rfl | he
  · rw [segment_same, Set.mem_singleton_iff] at hz
    rw [hz] at h
    linarith [h.1, hs x u (Ne.symm hx)]
  linarith [h.1, ha _ _ _ he hx hy z hz]

private def joined (G : SimpleGraph V) (R : SimpleGraph (Option T)) (k : Fin n → V) :
    SimpleGraph (V ⊕ (Fin n × T)) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr (i, y) => x = k i ∧ R.Adj none (some y)
    | .inr (i, x), .inr (j, y) => i = j ∧ R.Adj (some x) (some y)
    | _, _ => False

private def slot (k : Fin n → V) (i : Fin n) : Option T → V ⊕ (Fin n × T)
  | none => .inl (k i)
  | some x => .inr (i, x)

private theorem glue [Finite V] [Finite T] (k : Fin n → V) (h : Drawn G)
    {R : SimpleGraph (Option T)} {g : Option T → ℂ} (hg : Clean R g) (hz : g none = 0)
    (hw : ∀ x, Wedge (g x)) : Drawn (joined G R k) := by
  classical
  obtain ⟨f, hf⟩ := drawn_iff_clean.mp h
  obtain ⟨r, hr, hs, ha⟩ := hf.clearance
  obtain ⟨K, hK⟩ := (Set.finite_range fun p : V × V => slope (f p.1 - f p.2)).bddAbove
  let angle (i : Fin n) := K + 2 + 3 * i.val
  choose t ht small using fun i : Fin n => place_small hw (f (k i)) (angle i) hr
  let branch (i : Fin n) := place (f (k i)) (angle i) (t i) ∘ g
  let F : V ⊕ (Fin n × T) → ℂ := Sum.elim f (fun p => branch p.1 (some p.2))
  have zero (i : Fin n) : branch i none = f (k i) := by
    simp [branch, hz, place, Complex.ext_iff]
  have eq (i : Fin n) : F ∘ slot k i = branch i := by
    funext x; cases x with
    | none => exact (zero i).symm
    | some => rfl
  have clean (i : Fin n) : Clean R (branch i) := placed_clean hg _ _ (ht i)
  have atRoot (i : Fin n) (u v : Option T) (he : u = v ∨ R.Adj u v)
      (hz : f (k i) ∈ segment ℝ (branch i u) (branch i v)) :
      Sum.inl (k i) = slot k i u ∨ Sum.inl (k i) = slot k i v := by
    rw [← zero i] at hz
    have hr' : none = u ∨ none = v := by
      rcases he with rfl | he
      · rw [segment_same, Set.mem_singleton_iff] at hz
        exact .inl ((clean i).inj hz)
      exact (clean i).avoid he hz
    exact hr'.imp (congrArg (slot k i)) (congrArg (slot k i))
  have old (i : Fin n) (x y : V) (u v : Option T) (hx : x = y ∨ G.Adj x y)
      (hu : u = v ∨ R.Adj u v) (z : ℂ) (h1 : z ∈ segment ℝ (f x) (f y))
      (h2 : z ∈ segment ℝ (branch i u) (branch i v)) :
      (k i = x ∨ k i = y) ∧ (Sum.inl (k i) = slot k i u ∨ Sum.inl (k i) = slot k i v) ∧
        f (k i) = z := by
    have hK' (x y : V) : slope (f x - f y) ≤ K := hK ⟨(x, y), rfl⟩
    have hk : K + 1 < angle i := by unfold angle; linarith [Nat.cast_nonneg (α := ℝ) i.val]
    have h0 := avoids_old hr hs ha hK' hk (small i u v z h2) hx h1
    subst z
    refine ⟨?_, atRoot i u v hu h2, rfl⟩
    rcases hx with rfl | hx
    · rw [segment_same, Set.mem_singleton_iff] at h1; exact .inl (hf.inj h1)
    exact hf.avoid hx h1
  let A : Option (Fin n) → Type := fun a => match a with
    | none => V
    | some _ => Option T
  let P : ∀ i, SimpleGraph (A i) := fun a => match a with
    | none => G
    | some _ => R
  let j : ∀ i, A i → V ⊕ (Fin n × T) := fun a => match a with
    | none => Sum.inl
    | some i => slot k i
  refine drawn_iff_clean.mpr ⟨F, paste P j F ?_ ?_ ?_ ?_⟩
  · rintro (_ | i)
    · exact hf
    · change Clean R (F ∘ slot k i)
      rw [eq]; exact clean i
  · rintro (x | ⟨i, u⟩)
    · exact ⟨none, x, rfl⟩
    · exact ⟨some i, some u, rfl⟩
  · rintro (x | ⟨i, u⟩) (y | ⟨l, v⟩) he <;>
      simp only [joined, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq, reduceCtorEq,
        not_false_eq_true, or_false, true_and, false_or, Sum.inr.injEq, Prod.mk.injEq,
        not_and] at he
    · exact ⟨none, x, y, rfl, rfl, he.2.elim id SimpleGraph.Adj.symm⟩
    · obtain ⟨rfl, h⟩ := he; exact ⟨some l, none, some v, rfl, rfl, h⟩
    · obtain ⟨rfl, h⟩ := he; exact ⟨some i, some u, none, rfl, rfl, h.symm⟩
    · rcases he.2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact ⟨some i, some u, some v, rfl, rfl, h⟩
      · exact ⟨some l, some u, some v, rfl, rfl, h.symm⟩
  · rintro (_ | i) (_ | l) hn x y u v he he' z h1 h2
    · exact (hn rfl).elim
    · change z ∈ segment ℝ ((F ∘ slot k l) u) ((F ∘ slot k l) v) at h2
      rw [eq] at h2
      obtain ⟨ha, hb, hc⟩ := old l x y u v he he' z h1 h2
      exact ⟨.inl (k l), ha.imp (congrArg _) (congrArg _), hb, hc⟩
    · change z ∈ segment ℝ ((F ∘ slot k i) x) ((F ∘ slot k i) y) at h1
      rw [eq] at h1
      obtain ⟨ha, hb, hc⟩ := old i u v x y he' he z h2 h1
      exact ⟨.inl (k i), hb, ha.imp (congrArg _) (congrArg _), hc⟩
    · change z ∈ segment ℝ ((F ∘ slot k i) x) ((F ∘ slot k i) y) at h1
      change z ∈ segment ℝ ((F ∘ slot k l) u) ((F ∘ slot k l) v) at h2
      rw [eq] at h1 h2
      have hi := small i x y z h1
      have hl := small l u v z h2
      have hk : k i = k l := by
        by_contra hne
        linarith [hs _ _ hne, hi.1, hl.1, dist_triangle (f (k i)) z (f (k l)),
          dist_comm z (f (k i))]
      have h0 : z = f (k i) := by
        by_contra hne
        have hne' : z ≠ f (k l) := by rwa [← hk]
        have h3 := hi.2 hne
        have h4 := hl.2 hne'
        rw [← hk] at h4
        unfold angle at h3 h4
        rcases lt_or_gt_of_ne (show i.val ≠ l.val from fun h => hn (congrArg some (Fin.ext h))) with
          h | h
        · have : (i.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
          linarith
        · have : (l.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
          linarith
      subst z
      refine ⟨.inl (k i), atRoot i x y he h1, ?_, rfl⟩
      rw [hk] at h2 ⊢
      exact atRoot l u v he' h2

private theorem planar_drawn {U : Type} {A : SimpleGraph U} (h : Drawn A) : A.IsPlanar := by
  obtain ⟨f, hi, -, he⟩ := h
  exact .inr ⟨f, hi, fun _ _ h => hi.ne h.ne, he⟩

private theorem wedge_integer {p : GridPoint} (h : 0 ≤ p.1 ∧ -p.1 ≤ p.2 ∧ p.2 ≤ p.1) :
    Wedge (toC p) := by
  change 0 ≤ (p.1 : ℝ) ∧ -(p.1 : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ p.1
  exact_mod_cast h

/-- Attaching the caps of a wiring to a drawn nonempty finite core and adjoining
any finite number of extra four-cliques yields a planar graph. -/
theorem planar_full {V : Type} [Finite V] [Nonempty V] {G : SimpleGraph V} {c b : ℕ}
    (a : Wiring G c b) (d : ℕ) (h : Drawn (core a)) : (full a d).IsPlanar := by
  let anchor (i : Fin b) : Core V c := .inr (a.owner i)
  have hcap := glue anchor h cap_clean (by simp [capPattern, toC, realPt]) (by
    intro x; apply wedge_integer
    revert x; decide +kernel)
  obtain ⟨v⟩ := ‹Nonempty V›
  let extra (_ : Fin d) : Core V c ⊕ (Fin b × Fin 5) := .inl (.inl (v, 0))
  have hfour := glue extra hcap four_clean (by simp [fourPattern, toC, realPt]) (by
    intro x; apply wedge_integer
    revert x; decide +kernel)
  let e := (Equiv.sumAssoc (Core V c) (Fin b × Fin 5) (Fin d × Fin 4)).symm
  apply MetaMathlibExt.FiveColor.planar_of_injective_hom (planar_drawn hfour)
    (⟨e, ?_⟩ : SimpleGraph.Hom (full a d) _) e.injective
  rintro ((p | j) | (⟨i, u⟩ | ⟨i, u⟩)) ((q | l) | (⟨k, w⟩ | ⟨k, w⟩)) hh <;>
    simp [full, SimpleGraph.fromRel_adj, e, joined, rooted, anchor, extra] at hh ⊢ <;> grind

/-- A complete graph on four vertices, encoded with budget one. -/
def yes : PartitionIntoCliquesInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 1)

/-- The one-block instance on the complete graph of order four is valid and feasible. -/
theorem yes_spec : WellFormed yes ∧ PartitionIntoCliquesFeasible yes := by
  classical
  have he (i j : Fin yes.1) : (Graph yes).Adj i j ↔ i ≠ j := by
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert i j; decide +kernel
  refine ⟨⟨?_, ?_, ?_⟩, 1, le_rfl, fun _ => 0, ?_⟩
  · unfold PartitionIntoCliques.WellFormed yes; decide
  · have h := planar_drawn (drawn_iff_clean.mpr ⟨_, four_clean⟩)
    apply MetaMathlibExt.FiveColor.planar_of_injective_hom h
      (⟨fun i => some i, ?_⟩ : SimpleGraph.Hom (Graph yes) _) (fun _ _ e => Option.some.inj e)
    intro i j hij
    have hn := (he _ _).mp hij
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    exact ⟨fun hh => hn (Option.some.inj hh), .inl hn⟩
  · intro v
    have hv : (Graph yes).neighborFinset v = Finset.univ.erase v := by
      ext w; rw [SimpleGraph.mem_neighborFinset]; simp [he, ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hv,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  · intro _ i _ j _ h; exact (he _ _).mpr h

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
