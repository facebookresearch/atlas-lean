/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.EmptyConvexPolygon
import MathlibExt.Combinatorics.InfiniteRamsey
import Mathlib.Combinatorics.Compactness
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-!
# Empty convex polygons with at most six vertices (Erdős Problem 216)

For each `3 ≤ k ≤ 6`, every sufficiently large finite set of points of `ℝ²` with no three collinear
contains an empty convex `k`-gon: `k` of its points, none in the convex hull of the others, with no
point of the set in the interior of their convex hull. This settles the existence question of Erdős
Problem 216 for `k ≤ 6`; no bound on the number of points needed is formalized. The definitions, and
the proof that the same statement fails for every `k ≥ 7`, are in
`MathlibExt.Geometry.EmptyConvexPolygon`.

Source: T. F. Bloom, Erdős Problems, Problem #216, https://www.erdosproblems.com/216 (status
DISPROVED) (not read; unverified). UnsolvedMath record UM-30006771 (`EP-216`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216Wanted

/-- Erdős Problem 216, `k ≤ 6`: `g(k)` exists for `3 ≤ k ≤ 6`. -/
def emptyConvexPolygonNumberExistsUpToSix : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 6 → EmptyConvexPolygonNumberExists k

end MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216Wanted

end

namespace MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216Wanted

open Finset EuclideanGeometry

/-- The Euclidean plane. -/
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The points of `p` are in convex position. -/
private abbrev InPosition (p : Finset Plane) := ConvexIndependent ℝ ((↑) : p → Plane)

/-- `p ⊆ s` is in convex position and its convex hull contains no other point of `s`. -/
private def Clean (s p : Finset Plane) : Prop :=
  p ⊆ s ∧ InPosition p ∧ ∀ x ∈ s, x ∈ convexHull ℝ (p : Set Plane) → x ∈ p

open Classical in
/-- The points of `s` in the convex hull of `p`. -/
private noncomputable def inside (s p : Finset Plane) : Finset Plane :=
  s.filter (fun x => x ∈ convexHull ℝ (p : Set Plane))

/-- Twice the signed area of the triangle `a, b, c`, positive when `a, b, c` turn left. -/
private noncomputable def turn (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private theorem turn_rotate (a b c : Plane) : turn a b c = turn b c a := by
  unfold turn
  ring

private theorem turn_swap (a b c : Plane) : turn a b c = -turn b a c := by
  unfold turn
  ring

private theorem turn_affine (a b x y : Plane) {r t : ℝ} (h : r + t = 1) :
    turn a b (r • x + t • y) = r * turn a b x + t * turn a b y := by
  simp only [turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (a 1 * b 0 - a 0 * b 1) * h

private theorem turn_ne_zero {a b c : Plane} (hab : a ≠ b) (h : ¬ Collinear ℝ {a, b, c}) :
    turn a b c ≠ 0 := by
  intro hz
  unfold turn at hz
  apply h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  by_cases hx : b 0 - a 0 = 0
  · have hy : b 1 - a 1 ≠ 0 := by
      intro hy
      apply hab
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp hx).symm
      · exact (sub_eq_zero.mp hy).symm
    refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    fin_cases i
    · change p 0 = _ * (b 0 - a 0) + a 0
      rw [hx, mul_zero, zero_add]
      rw [hx, zero_mul, zero_sub, neg_eq_zero] at hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hy)
    · change p 1 = _ * (b 1 - a 1) + a 1
      rw [div_mul_cancel₀ _ hy, sub_add_cancel]
  · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    fin_cases i
    · change p 0 = _ * (b 0 - a 0) + a 0
      rw [div_mul_cancel₀ _ hx, sub_add_cancel]
    · change p 1 = _ * (b 1 - a 1) + a 1
      field_simp
      linear_combination hz

private theorem supported_not_mem {a b x y : Plane} {r : ℝ} {t : Set Plane}
    (hx : turn a b x = 0) (hy : turn a b y = 0) (hne : x ≠ y)
    (ht : ∀ z ∈ t, z ≠ y → 0 < r * turn a b z) : x ∉ convexHull ℝ t := by
  let U := {z : Plane | z = y ∨ 0 < r * turn a b z}
  have hU : Convex ℝ U := by
    rw [convex_iff_forall_pos]
    intro u hu v hv c d hc hd hcd
    have he : r * turn a b (c • u + d • v) = c * (r * turn a b u) + d * (r * turn a b v) := by
      rw [turn_affine _ _ _ _ hcd]
      ring
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · left
      rw [← add_smul, hcd, one_smul]
    · right
      rw [he, hy, mul_zero, mul_zero, zero_add]
      exact mul_pos hd hv
    · right
      rw [he, hy, mul_zero, mul_zero, add_zero]
      exact mul_pos hc hu
    · right
      rw [he]
      exact add_pos (mul_pos hc hu) (mul_pos hd hv)
  have htu : t ⊆ U := fun z hz => or_iff_not_imp_left.mpr (ht z hz)
  intro h
  have hv := (convexHull_min htu hU h).resolve_left hne
  simp [hx] at hv

private theorem convex_of_uniform {n : ℕ} (hn : 3 ≤ n) {p : Fin n → Plane}
    (hip : Function.Injective p) {r : ℝ}
    (h : ∀ i j k, i < j → j < k → 0 < r * turn (p i) (p j) (p k)) :
    ConvexIndependent ℝ p := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i t
  obtain ⟨j, hij, hed⟩ : ∃ j : Fin n, i ≠ j ∧
      ∀ k, k ≠ i → k ≠ j → 0 < r * turn (p i) (p j) (p k) := by
    by_cases hi : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hi⟩
      have hij : i < j := by simp [j, Fin.lt_def]
      refine ⟨j, hij.ne, ?_⟩
      intro k hki hkj
      rcases lt_or_gt_of_ne hki with hk | hk
      · rw [← turn_rotate]
        exact h _ _ _ hk hij
      · have hj : j.val = i.val + 1 := rfl
        exact h _ _ _ hij (by omega)
    · let j : Fin n := ⟨0, by omega⟩
      have hj : j.val = 0 := rfl
      refine ⟨j, by omega, ?_⟩
      intro k hki hkj
      rw [turn_rotate]
      exact h _ _ _ (by omega) (by omega)
  apply supported_not_mem (a := p i) (b := p j) (y := p j) (r := r)
    (by simp [turn]) (by simp [turn]; ring) (hip.ne hij)
  rintro _ ⟨k, hk, rfl⟩ hne
  exact hed k hk.2 (fun e => hne (congrArg p e))

private theorem large_convex (n : ℕ) (hn : 3 ≤ n) :
    ∃ N : ℕ, ∀ s : Finset Plane, N ≤ s.card → NonTrilinear (s : Set Plane) →
      ∃ p ⊆ s, p.card = n ∧ InPosition p := by
  classical
  by_contra! h
  choose s hsize hgp hbad using h
  have emb (N : ℕ) : ∃ f : Fin N ↪ Plane, Set.range f ⊆ s N :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hsize N)
  choose f hf using emb
  let point (N i : ℕ) := if hi : i < N then f N ⟨i, hi⟩ else 0
  let bound (T : Finset (Fin 3 → ℕ)) := T.sup (fun a => a 0) + 1
  let color (T : Finset (Fin 3 → ℕ)) (a : Fin 3 → ℕ) :=
    decide (0 < turn (point (bound T) (a 0)) (point (bound T) (a 1)) (point (bound T) (a 2)))
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (β := fun _ => Bool) color
  obtain ⟨g, hg, _, hhom⟩ := Set.infinite_univ.exists_strictMono_homogeneous
    (ι := Unit) (α := fun _ => Bool) (fun _ => 3) (fun _ => χ)
  obtain ⟨b, hb⟩ := hhom ()
  let F (a : Fin 3 → Fin n) := g ∘ Fin.val ∘ a
  obtain ⟨T, hT, hagree⟩ := hχ (univ.image F)
  have hlt (i : Fin n) : g i < bound T := by
    exact Nat.lt_succ_of_le (le_sup (f := fun a : Fin 3 → ℕ => a 0)
      (hT (mem_image_of_mem F (mem_univ (fun _ => i)))))
  let p (i : Fin n) := point (bound T) (g i)
  have hp (i : Fin n) : p i = f (bound T) ⟨g i, hlt i⟩ := dite_eq_left (hlt i)
  have hip : Function.Injective p := by
    intro i j hij
    rw [hp, hp] at hij
    exact Fin.ext (hg.injective (congrArg Fin.val ((f _).injective hij)))
  have hps (i : Fin n) : p i ∈ s (bound T) := hf _ ⟨_, (hp i).symm⟩
  have hcp : ConvexIndependent ℝ p := by
    apply convex_of_uniform hn hip (r := if b then 1 else -1)
    intro i j k hij hjk
    let a : Fin 3 → Fin n := ![i, j, k]
    have ha : StrictMono a := by
      rw [Fin.strictMono_iff_lt_succ]
      intro l
      fin_cases l
      · exact hij
      · exact hjk
    have hc : decide (0 < turn (p i) (p j) (p k)) = b :=
      (hagree (F a) (mem_image_of_mem _ (mem_univ a))).symm.trans
        (hb (Fin.val ∘ a) (Fin.val_strictMono.comp ha))
    have hz := turn_ne_zero (hip.ne hij.ne) (hgp _ (hps i) (hps j) (hps k)
      (hip.ne hij.ne) (hip.ne hjk.ne) (hip.ne (hij.trans hjk).ne))
    cases b
    · have hle : turn (p i) (p j) (p k) ≤ 0 := by simpa using hc
      simpa using lt_of_le_of_ne hle hz
    · simpa using hc
  apply hbad (bound T) (univ.image p) (by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact hps i) (by rw [card_image_of_injective _ hip, card_univ, Fintype.card_fin])
  exact hcp.range.mono (by simp [Set.image_univ])

private theorem hull_vertices (u : Finset Plane) :
    convexHull ℝ ((convexHull ℝ (u : Set Plane)).extremePoints ℝ) =
      convexHull ℝ (u : Set Plane) := by
  have hfin := u.finite_toSet.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  have h := closure_convexHull_extremePoints (u.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _)
  rwa [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at h

private theorem InPosition.extreme {p : Finset Plane} (hp : InPosition p) :
    (p : Set Plane) ⊆ (convexHull ℝ (p : Set Plane)).extremePoints ℝ := by
  intro x hx
  refine convexIndependent_set_iff_inter_convexHull_subset.mp hp _
    extremePoints_convexHull_subset ⟨hx, ?_⟩
  rw [hull_vertices]
  exact subset_convexHull ℝ _ hx

private theorem InPosition.forced {p t : Finset Plane} (hp : InPosition p)
    (ht : (t : Set Plane) ⊆ convexHull ℝ (p : Set Plane)) {x : Plane} (hx : x ∈ p)
    (hm : x ∈ convexHull ℝ (t : Set Plane)) : x ∈ t := by
  by_contra hn
  have hc := (convex_convexHull ℝ (p : Set Plane)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff
    |>.mp (hp.extreme hx)
  exact hc.2 (convexHull_mono (Set.subset_sdiff_singleton ht hn) hm)

open Classical in
private theorem inside_sub {s p : Finset Plane} :
    (inside s p : Set Plane) ⊆ convexHull ℝ (p : Set Plane) := fun _ hx =>
  (mem_filter.mp hx).2

private theorem minimal_convex {s : Finset Plane} {n : ℕ}
    (h : ∃ p ⊆ s, p.card = n ∧ InPosition p) :
    ∃ p ⊆ s, p.card = n ∧ InPosition p ∧
      ∀ t ⊆ inside s p, InPosition t → n ≤ t.card → p ⊆ t := by
  classical
  let candidates := (s.powersetCard n).filter InPosition
  have hne : candidates.Nonempty := by
    obtain ⟨p, hp, hn, hc⟩ := h
    exact ⟨p, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hp, hn⟩, hc⟩⟩
  obtain ⟨p, hp, hmin⟩ := candidates.exists_min_image (fun p => (inside s p).card) hne
  obtain ⟨hpn, hc⟩ := mem_filter.mp hp
  obtain ⟨hps, hn⟩ := mem_powersetCard.mp hpn
  refine ⟨p, hps, hn, hc, ?_⟩
  intro t ht hct hnt
  obtain ⟨u, hut, hnu⟩ := exists_subset_card_eq hnt
  have hus : u ⊆ s := hut.trans (ht.trans (filter_subset _ _))
  have hu : u ∈ candidates := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨hus, hnu⟩, hct.mono (coe_subset.mpr hut)⟩
  have hup : (u : Set Plane) ⊆ convexHull ℝ (p : Set Plane) :=
    (coe_subset.mpr (hut.trans ht)).trans inside_sub
  have hi : inside s u ⊆ inside s p := by
    intro x hx
    obtain ⟨hxs, hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxs, convexHull_min hup (convex_convexHull ℝ _) hx⟩
  have heq := eq_of_subset_of_card_le hi (hmin u hu)
  intro x hx
  have hxu : x ∈ inside s u := heq.symm ▸ (show x ∈ inside s p from
    mem_filter.mpr ⟨hps hx, subset_convexHull ℝ _ hx⟩)
  exact hut (InPosition.forced hc hup hx (mem_filter.mp hxu).2)

private theorem triangle_mem {t : Set Plane} {a b c z : Plane} (ha : a ∈ t) (hb : b ∈ t)
    (hc : c ∈ t) (hu : 0 < turn z b c) (hv : 0 < turn z c a) (hw : 0 < turn z a b) :
    z ∈ convexHull ℝ t := by
  let d := turn z b c + turn z c a + turn z a b
  have hd : 0 < d := by unfold d; positivity
  let w : Fin 3 → ℝ := ![turn z b c / d, turn z c a / d, turn z a b / d]
  let p : Fin 3 → Plane := ![a, b, c]
  have he : ∑ i, w i • p i = z := by
    rw [Fin.sum_univ_three]
    ext i
    simp only [p, w, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp <;> field_simp <;> unfold d turn <;> ring
  rw [← he]
  refine (convex_convexHull ℝ t).sum_mem ?_ ?_ ?_
  · intro i _
    fin_cases i
    · exact (div_pos hu hd).le
    · exact (div_pos hv hd).le
    · exact (div_pos hw hd).le
  · simp [w, Fin.sum_univ_three, ← add_div, d, hd.ne']
  · intro i _
    apply subset_convexHull ℝ _
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

private theorem turn_ends {t : Finset Plane} {z : Plane}
    (hnt : NonTrilinear (↑(insert z t) : Set Plane)) (hne : t.Nonempty)
    (hz : z ∉ convexHull ℝ (t : Set Plane)) :
    (∃ b ∈ t, ∀ a ∈ t, a ≠ b → 0 < turn z a b) ∧
      (∃ a ∈ t, ∀ b ∈ t, b ≠ a → 0 < turn z a b) := by
  classical
  have hzt (a : Plane) (ha : a ∈ t) : z ≠ a := fun he => hz (he ▸ subset_convexHull ℝ _ ha)
  have hnn {a b : Plane} (ha : a ∈ t) (hb : b ∈ t) (hne : a ≠ b) : turn z a b ≠ 0 :=
    turn_ne_zero (hzt _ ha) (hnt (mem_insert_self _ _) (mem_insert_of_mem ha)
      (mem_insert_of_mem hb) (hzt _ ha) hne (hzt _ hb))
  let prev (a : Plane) := t.filter fun b => 0 < turn z b a
  have hlt {a b : Plane} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b)
      (h : turn z a b ≤ 0) : (prev b).card < (prev a).card := by
    have hba : 0 < turn z b a := by
      rw [turn_rotate, turn_swap, ← turn_rotate]
      exact neg_pos.mpr (lt_of_le_of_ne h (hnn ha hb hab))
    apply card_lt_card
    constructor
    · intro x hx
      obtain ⟨hxt, hxb⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hxt, ?_⟩
      have hxa : x ≠ a := by
        rintro rfl
        exact h.not_gt hxb
      apply lt_of_not_ge
      intro hax
      have hax' : 0 < turn z a x := by
        rw [turn_rotate, turn_swap, ← turn_rotate]
        exact neg_pos.mpr (lt_of_le_of_ne hax (hnn hxt ha hxa))
      exact hz (triangle_mem hxt hb ha hba hax' hxb)
    · intro he
      have hbb : b ∈ prev b := he (mem_filter.mpr ⟨hb, hba⟩)
      have hzero : turn z b b = 0 := by unfold turn; ring
      exact (mem_filter.mp hbb).2.ne hzero.symm
  obtain ⟨b, hb, hmax⟩ := t.exists_max_image (fun a => (prev a).card) hne
  obtain ⟨a, ha, hmin⟩ := t.exists_min_image (fun a => (prev a).card) hne
  exact ⟨⟨b, hb, fun x hx hxb => lt_of_not_ge fun h => (hlt hx hb hxb h).not_ge (hmax x hx)⟩,
    ⟨a, ha, fun x hx hxa => lt_of_not_ge fun h => (hlt ha hx hxa.symm h).not_ge (hmin x hx)⟩⟩

private theorem Clean.six {s p : Finset Plane} (h : Clean s p) (hn : 6 ≤ p.card) :
    ∃ u : Finset Plane, u.card = 6 ∧ Clean s u := by
  obtain ⟨u, hu, hc⟩ := exists_subset_card_eq hn
  have hup := coe_subset.mpr hu
  refine ⟨u, hc, hu.trans h.1, h.2.1.mono hup, ?_⟩
  intro x hx hm
  exact convexIndependent_set_iff_inter_convexHull_subset.mp h.2.1 _ hup
    ⟨h.2.2 x hx (convexHull_mono hup hm), hm⟩

private theorem turn_nonneg {a b : Plane} {t : Set Plane} {x : Plane}
    (h : ∀ y ∈ t, 0 ≤ turn a b y) (hx : x ∈ convexHull ℝ t) : 0 ≤ turn a b x := by
  have hc : Convex ℝ {y | 0 ≤ turn a b y} := by
    intro u hu v hv r d hr hd hrd
    rw [Set.mem_ofPred_eq]
    rw [turn_affine _ _ _ _ hrd]
    exact add_nonneg (mul_nonneg hr hu) (mul_nonneg hd hv)
  exact convexHull_min (fun y hy => h y hy) hc hx

private theorem turn_pos {a b : Plane} {t : Set Plane} {x : Plane}
    (h : ∀ y ∈ t, 0 < turn a b y) (hx : x ∈ convexHull ℝ t) : 0 < turn a b x := by
  have hc : Convex ℝ {y | 0 < turn a b y} := by
    rw [convex_iff_forall_pos]
    intro u hu v hv r d hr hd hrd
    rw [Set.mem_ofPred_eq]
    rw [turn_affine _ _ _ _ hrd]
    exact add_pos (mul_pos hr hu) (mul_pos hd hv)
  exact convexHull_min (fun y hy => h y hy) hc hx

/-- `a, b` are consecutive in `q`: all its other points are strictly on the right of `a b`. -/
private def Edge (q : Finset Plane) (a b : Plane) : Prop :=
  a ∈ q ∧ b ∈ q ∧ a ≠ b ∧ ∀ y ∈ q, y ≠ a → y ≠ b → turn a b y < 0

/-- The points of `p` strictly on the left of `a b`. -/
private noncomputable def cap (p : Finset Plane) (a b : Plane) :=
  p.filter fun x => 0 < turn a b x

private theorem Edge.clean {s p : Finset Plane} {a b : Plane} (hp : p ⊆ s)
    (hc : InPosition p) (he : Edge (inside s p \ p) a b) :
    Clean s (insert a (insert b (cap p a b))) := by
  classical
  obtain ⟨ha, hb, hab, hside⟩ := he
  let u := insert a (insert b (cap p a b))
  have hleft : turn a b a = 0 := by simp [turn]
  have hright : turn a b b = 0 := by unfold turn; ring
  have hu : u ⊆ inside s p := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact (mem_sdiff.mp ha).1
    rcases mem_insert.mp hy with rfl | hy
    · exact (mem_sdiff.mp hb).1
    have hyp := (mem_filter.mp hy).1
    exact mem_filter.mpr ⟨hp hyp, subset_convexHull ℝ _ hyp⟩
  have hub : (u : Set Plane) ⊆ convexHull ℝ (p : Set Plane) :=
    (coe_subset.mpr hu).trans inside_sub
  have hpositive (y : Plane) (hy : y ∈ u) (hya : y ≠ a) (hyb : y ≠ b) : 0 < turn a b y :=
    (mem_filter.mp ((mem_insert.mp ((mem_insert.mp hy).resolve_left hya)).resolve_left hyb)).2
  refine ⟨hu.trans (filter_subset _ _),
    convexIndependent_set_iff_notMem_convexHull_sdiff.mpr ?_, ?_⟩
  · intro x hx
    by_cases hxa : x = a
    · subst x
      exact supported_not_mem (r := 1) hleft hright hab (fun y hy hyb =>
        by simpa only [one_mul] using hpositive y hy.1 hy.2 hyb)
    by_cases hxb : x = b
    · subst x
      exact supported_not_mem (r := 1) hright hleft hab.symm (fun y hy hya =>
        by simpa only [one_mul] using hpositive y hy.1 hya hy.2)
    have hxp : x ∈ p := (mem_filter.mp ((mem_insert.mp
      ((mem_insert.mp hx).resolve_left hxa)).resolve_left hxb)).1
    rw [← coe_erase]
    intro hm
    exact notMem_erase _ _ (hc.forced ((coe_subset.mpr (erase_subset _ u)).trans hub) hxp hm)
  · intro x hx hm
    by_cases hxp : x ∈ p
    · exact hc.forced hub hxp hm
    have hxi : x ∈ inside s p \ p := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hx, convexHull_min hub (convex_convexHull ℝ _) hm⟩, hxp⟩
    by_contra hxu
    have hn := hside x hxi (fun e => hxu (e ▸ mem_insert_self _ _))
      (fun e => hxu (e ▸ mem_insert_of_mem (mem_insert_self _ _)))
    refine hn.not_ge (turn_nonneg ?_ hm)
    intro y hy
    by_cases hya : y = a
    · rw [hya, hleft]
    by_cases hyb : y = b
    · rw [hyb, hright]
    exact (hpositive y hy hya hyb).le

private theorem layer_exists (r : Finset Plane) :
    ∃ q ⊆ r, InPosition q ∧ (r : Set Plane) ⊆ convexHull ℝ (q : Set Plane) := by
  classical
  have hfin := r.finite_toSet.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  refine ⟨hfin.toFinset, coe_subset.mp ?_, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact extremePoints_convexHull_subset
  · exact (convex_convexHull ℝ (r : Set Plane)).convexIndependent_extremePoints.mono
      (by rw [Set.Finite.coe_toFinset])
  · rw [Set.Finite.coe_toFinset, hull_vertices]
    exact subset_convexHull ℝ _

private theorem exists_edge {s q : Finset Plane} (hs : NonTrilinear (s : Set Plane))
    (hq : q ⊆ s) (hc : InPosition q) (hn : 1 < q.card) {b : Plane} (hb : b ∈ q) :
    ∃ a, Edge q a b := by
  have hnt : NonTrilinear (↑(insert b (q.erase b)) : Set Plane) := by
    rw [insert_erase hb]
    exact NonTrilinear.subset (coe_subset.mpr hq) hs
  have hne : (q.erase b).Nonempty := card_pos.mp (by rw [card_erase_of_mem hb]; omega)
  have hb' : b ∉ convexHull ℝ (↑(q.erase b) : Set Plane) := by
    rw [coe_erase]
    exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc _ hb
  obtain ⟨a, ha, hat⟩ := (turn_ends hnt hne hb').2
  obtain ⟨hab, haq⟩ := mem_erase.mp ha
  refine ⟨a, haq, hb, hab, ?_⟩
  intro y hy hya hyb
  rw [turn_swap, neg_lt_zero]
  exact hat _ (mem_erase.mpr ⟨hyb, hy⟩) hya

private theorem Edge.lift {s q r : Finset Plane} (hs : NonTrilinear (s : Set Plane))
    (hr : r ⊆ s) (hq : q ⊆ r) (hcover : (r : Set Plane) ⊆ convexHull ℝ (q : Set Plane))
    {a b : Plane} (he : Edge q a b) : Edge r a b := by
  obtain ⟨ha, hb, hab, hside⟩ := he
  refine ⟨hq ha, hq hb, hab, ?_⟩
  intro y hy hya hyb
  have hnonzero := turn_ne_zero hab (hs (hr (hq ha)) (hr (hq hb)) (hr hy) hab hyb.symm hya.symm)
  apply lt_of_le_of_ne _ hnonzero
  rw [turn_swap, neg_nonpos]
  refine turn_nonneg ?_ (hcover hy)
  intro z hz
  rw [turn_swap, neg_nonneg]
  by_cases hza : z = a
  · simp [hza, turn]
  by_cases hzb : z = b
  · rw [hzb]
    exact le_of_eq (by unfold turn; ring)
  exact (hside z hz hza hzb).le

private theorem cap_bound {s p q : Finset Plane} (hs : NonTrilinear (s : Set Plane))
    (hp : p ⊆ s) (hc : InPosition p) (hq : q ⊆ inside s p \ p) (hqc : InPosition q)
    (hcover : (↑(inside s p \ p) : Set Plane) ⊆ convexHull ℝ (q : Set Plane)) (hn : 1 < q.card)
    (hno : ¬ ∃ u : Finset Plane, u.card = 6 ∧ Clean s u) : p.card ≤ 3 * q.card := by
  classical
  have hr : inside s p \ p ⊆ s := sdiff_subset.trans (filter_subset _ _)
  have hqs := hq.trans hr
  have hpc : (q : Set Plane) ⊆ convexHull ℝ (p : Set Plane) :=
    (coe_subset.mpr (hq.trans sdiff_subset)).trans inside_sub
  have he (b : Plane) (hb : b ∈ q) := exists_edge hs hqs hqc hn hb
  choose! a ha using he
  let C (b : Plane) := cap p (a b) b
  have hcov : p ⊆ q.biUnion C := by
    intro x hx
    have hnq : x ∉ convexHull ℝ (q : Set Plane) := by
      intro hm
      exact (mem_sdiff.mp (hq (hc.forced hpc hx hm))).2 hx
    have hnt := NonTrilinear.subset (coe_subset.mpr (insert_subset (hp hx) hqs)) hs
    obtain ⟨b, hb, hbt⟩ := (turn_ends hnt (card_pos.mp (by omega)) hnq).1
    refine mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hx, ?_⟩⟩
    rw [← turn_rotate]
    exact hbt _ (ha b hb).1 (ha b hb).2.2.1
  rw [mul_comm]
  refine (card_le_card hcov).trans (card_biUnion_le_card_mul q C 3 ?_)
  intro b hb
  have hedge := (ha b hb).lift hs hr hq hcover
  have hclean := hedge.clean hp hc
  have hbs : b ∉ C b := fun h => (mem_sdiff.mp hedge.2.1).2 (mem_filter.mp h).1
  have has : a b ∉ insert b (C b) := fun h =>
    (mem_sdiff.mp hedge.1).2 (mem_filter.mp ((mem_insert.mp h).resolve_left hedge.2.2.1)).1
  by_contra! hcount
  apply hno
  apply hclean.six
  change 6 ≤ (insert (a b) (insert b (C b))).card
  rw [card_insert_of_notMem has, card_insert_of_notMem hbs]
  omega

private theorem six_of_small {s p q : Finset Plane} (hs : NonTrilinear (s : Set Plane))
    (hp : p ⊆ s) (hn : 34 ≤ p.card) (hc : InPosition p) (hq : q ⊆ inside s p \ p)
    (hcover : (↑(inside s p \ p) : Set Plane) ⊆ convexHull ℝ (q : Set Plane)) (hnq : q.card ≤ 1) :
    ∃ u : Finset Plane, u.card = 6 ∧ Clean s u := by
  classical
  rcases Nat.eq_zero_or_pos q.card with h0 | hpos
  · have hclean : Clean s p := by
      refine ⟨hp, hc, ?_⟩
      intro x hx hm
      by_contra hxp
      have he := hcover (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx, hm⟩, hxp⟩)
      simp [card_eq_zero.mp h0] at he
    exact hclean.six (by omega)
  obtain ⟨a, rfl⟩ := card_eq_one.mp (show q.card = 1 by omega)
  have ha := mem_sdiff.mp (hq (mem_singleton_self a))
  have has := (mem_filter.mp ha.1).1
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < p.card by omega)
  have hab : a ≠ b := fun e => ha.2 (e.symm ▸ hb)
  have hz (x : Plane) (hx : x ∈ p.erase b) : turn a b x ≠ 0 := by
    obtain ⟨hxb, hxp⟩ := mem_erase.mp hx
    exact turn_ne_zero hab (hs has (hp hb) (hp hxp) hab hxb.symm (fun e => ha.2 (e ▸ hxp)))
  have hsix (u : Finset Plane) (hu : u ⊆ p) (hu6 : 6 ≤ u.card)
      (h : a ∉ convexHull ℝ (u : Set Plane)) : ∃ w : Finset Plane, w.card = 6 ∧ Clean s w := by
    have hup := coe_subset.mpr hu
    apply Clean.six (p := u) _ hu6
    refine ⟨hu.trans hp, hc.mono hup, ?_⟩
    intro x hx hm
    by_cases hxp : x ∈ p
    · exact convexIndependent_set_iff_inter_convexHull_subset.mp hc _ hup ⟨hxp, hm⟩
    have he := hcover (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hx, convexHull_mono hup hm⟩, hxp⟩)
    simp only [coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at he
    exact (h (he ▸ hm)).elim
  let pos (x : Plane) := 0 < turn a b x
  have hsum := card_filter_add_card_filter_not (s := p.erase b) pos
  rw [card_erase_of_mem hb] at hsum
  by_cases hu : 6 ≤ ((p.erase b).filter pos).card
  · apply hsix _ ((filter_subset _ _).trans (erase_subset _ p)) hu
    intro hm
    have hv := turn_pos (a := a) (b := b) (fun x hx => (mem_filter.mp hx).2) hm
    simp [turn] at hv
  · apply hsix ((p.erase b).filter fun x => ¬pos x)
      ((filter_subset _ _).trans (erase_subset _ p)) (by omega)
    intro hm
    have hv : 0 < turn b a a := by
      refine turn_pos ?_ hm
      intro x hx
      rw [turn_swap, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp (mem_filter.mp hx).2) (hz x (mem_filter.mp hx).1)
    have he : turn b a a = 0 := by unfold turn; ring
    exact hv.ne he.symm

private theorem turn_flip (x y z : Plane) : turn x y z = -turn x z y := by
  rw [turn_rotate, turn_swap, ← turn_rotate]

private theorem gp_turn {s : Finset Plane} (hs : NonTrilinear (s : Set Plane))
    {x y z : Plane} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : turn x y z ≠ 0 :=
  turn_ne_zero hxy (hs hx hy hz hxy hyz hxz)

/-- `x` is on the left of `a b`, in the sector between `a` and `b` seen from `z`. -/
private def Wedge (a b z x : Plane) : Prop :=
  0 < turn a b x ∧ 0 < turn z b x ∧ 0 < turn z x a

private theorem radial_sector {s p q : Finset Plane} (hs : NonTrilinear (s : Set Plane))
    (hp : p ⊆ s) (hc : InPosition p) (hq : q ⊆ inside s p \ p)
    (hcover : (↑(inside s p \ p) : Set Plane) ⊆ convexHull ℝ (q : Set Plane))
    {z : Plane} (hz : z ∈ inside s p \ p) (hzq : z ∉ q)
    {f : Plane → Plane} (hf : ∀ b ∈ q, Edge q (f b) b)
    {x : Plane} (hx : x ∈ p) : ∃ b ∈ q, Wedge (f b) b z x := by
  classical
  have hrs : inside s p \ p ⊆ s := sdiff_subset.trans (filter_subset _ _)
  have hqs := hq.trans hrs
  have hzs := hrs hz
  have hzx : z ≠ x := fun e => (mem_sdiff.mp hz).2 (e ▸ hx)
  have hzj {j} (hj : j ∈ q) : z ≠ j := fun e => hzq (e ▸ hj)
  have hxj {j} (hj : j ∈ q) : x ≠ j := fun e => (mem_sdiff.mp (hq hj)).2 (e ▸ hx)
  let t := q.filter fun y => 0 < turn z y x
  have hne : t.Nonempty := by
    by_contra hempty
    have hpos : 0 < turn z x z := by
      refine turn_pos ?_ (hcover hz)
      intro y hy
      have hnon := gp_turn hs hzs (hqs hy) (hp hx) (hzj hy) hzx (hxj hy).symm
      rw [turn_flip, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp (fun h => hempty ⟨y, mem_filter.mpr ⟨hy, h⟩⟩)) hnon
    simp [turn] at hpos
  have hzt : z ∉ convexHull ℝ (t : Set Plane) := by
    intro hm
    have hneg : 0 < turn x z z := by
      refine turn_pos ?_ hm
      intro y hy
      rw [turn_rotate]
      exact (mem_filter.mp hy).2
    exact hneg.ne (by unfold turn; ring)
  have hnt := NonTrilinear.subset (coe_subset.mpr
    (insert_subset hzs (show t ⊆ s from (filter_subset _ _).trans hqs))) hs
  obtain ⟨b, hb, hlast⟩ := (turn_ends hnt hne hzt).1
  obtain ⟨hbq, hbx⟩ := mem_filter.mp hb
  let a := f b
  have he : Edge q a b := hf b hbq
  have haz : turn a b z < 0 := (he.lift hs hrs hq hcover).2.2.2 z hz (hzj he.1) (hzj hbq)
  have hxa : 0 < turn z x a := by
    by_contra! h
    have ht : a ∈ t := by
      refine mem_filter.mpr ⟨he.1, ?_⟩
      rw [turn_flip, neg_pos]
      exact lt_of_le_of_ne h (gp_turn hs hzs (hp hx) (hqs he.1) hzx (hzj he.1) (hxj he.1))
    rw [← turn_rotate] at haz
    exact haz.not_ge (hlast _ ht he.2.2.1).le
  refine ⟨b, hbq, ?_, hbx, hxa⟩
  by_contra! h
  have hba : 0 < turn x b a := by
    rw [turn_rotate, turn_swap, neg_pos]
    exact lt_of_le_of_ne h (gp_turn hs (hqs he.1) (hqs hbq) (hp hx)
      he.2.2.1 (hxj he.1).symm (hxj hbq).symm)
  have hxb : 0 < turn x z b := by rwa [turn_rotate]
  have hax : 0 < turn x a z := by rwa [← turn_rotate]
  let r := inside s p \ p
  have hmem : x ∈ convexHull ℝ (r : Set Plane) :=
    triangle_mem hz (hq hbq) (hq he.1) hba hax hxb
  exact (mem_sdiff.mp (hc.forced ((coe_subset.mpr sdiff_subset).trans inside_sub) hx hmem)).2 hx

private theorem Wedge.mono {a b z x y : Plane} (h : Wedge a b z x)
    (hz : 0 < turn b a z) (hy : 0 < turn b a y)
    (hu : 0 < turn z b y) (hv : 0 < turn z y a) : Wedge a b y x := by
  obtain ⟨hx, hx₁, hx₂⟩ := h
  refine ⟨hx, pos_of_mul_pos_right ?_ hz.le, pos_of_mul_pos_right ?_ hz.le⟩
  · have he : turn b a z * turn y b x =
        turn b a y * turn z b x + turn z b y * turn a b x := by
      unfold turn
      ring
    rw [he]
    exact add_pos (mul_pos hy hx₁) (mul_pos hu hx)
  · have he : turn b a z * turn y x a =
        turn b a y * turn z x a + turn z y a * turn a b x := by
      unfold turn
      ring
    rw [he]
    exact add_pos (mul_pos hy hx₂) (mul_pos hv hx)

private theorem wedge_apex {r t : Finset Plane} {a b z : Plane} (he : Edge r a b)
    (hz : z ∈ r) (haz : z ≠ a) (hbz : z ≠ b) (ht : ∀ x ∈ t, Wedge a b z x) :
    ∃ w ∈ r, 0 < turn b a w ∧ (∀ x ∈ t, Wedge a b w x) ∧
      ∀ y ∈ r, 0 < turn b a y → 0 < turn w b y → 0 < turn w y a → False := by
  classical
  let choices := r.filter fun w => 0 < turn b a w ∧ ∀ x ∈ t, Wedge a b w x
  have hpos : 0 < turn b a z := by
    rw [turn_swap, neg_pos]
    exact he.2.2.2 z hz haz hbz
  obtain ⟨w, hw, hmin⟩ := choices.exists_min_image (turn b a) ⟨z, mem_filter.mpr ⟨hz, hpos, ht⟩⟩
  obtain ⟨hwr, hwpos, hwt⟩ := mem_filter.mp hw
  refine ⟨w, hwr, hwpos, hwt, ?_⟩
  intro y hy hpy hu hv
  have hyv : y ∈ choices := mem_filter.mpr ⟨hy, hpy,
    fun x hx => (hwt x hx).mono hwpos hpy hu hv⟩
  have heq : turn b a w = turn b a y + turn w b y + turn w y a := by
    unfold turn
    ring
  linarith only [hmin y hyv, heq, hu, hv]

private theorem clean_sector {s p t : Finset Plane} {a b z : Plane}
    (hs : NonTrilinear (s : Set Plane)) (hp : p ⊆ s) (hc : InPosition p)
    (he : Edge (inside s p \ p) a b) (hz : z ∈ inside s p \ p) (haz : z ≠ a) (hbz : z ≠ b)
    (htp : t ⊆ p) (ht : ∀ x ∈ t, Wedge a b z x) :
    ∃ w ∈ inside s p \ p, 0 < turn b a w ∧ (∀ x ∈ t, Wedge a b w x) ∧
      Clean s (insert w (insert a (insert b t))) ∧
      (insert w (insert a (insert b t))).card = t.card + 3 := by
  classical
  obtain ⟨w, hw, hwpos, hwt, hem⟩ := wedge_apex he hz haz hbz ht
  obtain ⟨ha, hb, hab, hside⟩ := he
  have hwa : w ≠ a := by
    rintro rfl
    exact hwpos.ne (by unfold turn; ring)
  have hwb : w ≠ b := by
    rintro rfl
    simp [turn] at hwpos
  have hna : a ∉ t := fun h => (mem_sdiff.mp ha).2 (htp h)
  have hnb : b ∉ t := fun h => (mem_sdiff.mp hb).2 (htp h)
  have hnw : w ∉ t := fun h => (mem_sdiff.mp hw).2 (htp h)
  refine ⟨w, hw, hwpos, hwt, ?_, ?_⟩
  case refine_2 => simp [hwa, hwb, hab, hna, hnb, hnw]
  let u := insert w (insert a (insert b t))
  have hu : u ⊆ inside s p := by
    refine insert_subset (mem_sdiff.mp hw).1 (insert_subset (mem_sdiff.mp ha).1
      (insert_subset (mem_sdiff.mp hb).1 ?_))
    exact fun x hx => mem_filter.mpr ⟨hp (htp hx), subset_convexHull ℝ _ (htp hx)⟩
  have hus : u ⊆ s := hu.trans (filter_subset _ _)
  have hup := (coe_subset.mpr hu).trans inside_sub
  have h₁ (x : Plane) (hx : x ∈ u) (hxw : x ≠ w) (hxb : x ≠ b) : 0 < turn w b x := by
    rcases mem_insert.mp ((mem_insert.mp hx).resolve_left hxw) with rfl | hx
    · rwa [turn_rotate]
    exact (hwt x ((mem_insert.mp hx).resolve_left hxb)).2.1
  have h₂ (x : Plane) (hx : x ∈ u) (hxw : x ≠ w) (hxa : x ≠ a) : 0 < turn a w x := by
    rw [turn_rotate]
    rcases mem_insert.mp ((mem_insert.mp ((mem_insert.mp hx).resolve_left hxw)).resolve_left hxa)
      with rfl | hx
    · rwa [turn_rotate]
    exact (hwt x hx).2.2
  refine ⟨hus, convexIndependent_set_iff_notMem_convexHull_sdiff.mpr ?_, ?_⟩
  · intro x hx
    by_cases hxw : x = w
    · subst x
      apply supported_not_mem (a := w) (b := b) (y := b) (r := 1)
        (by simp [turn]) (by unfold turn; ring) hwb
      intro y hy hyb
      rw [one_mul]
      exact h₁ y hy.1 hy.2 hyb
    by_cases hxa : x = a
    · subst x
      apply supported_not_mem (a := a) (b := w) (y := w) (r := 1)
        (by simp [turn]) (by unfold turn; ring) hwa.symm
      intro y hy hyw
      rw [one_mul]
      exact h₂ y hy.1 hyw hy.2
    by_cases hxb : x = b
    · subst x
      apply supported_not_mem (a := w) (b := b) (y := w) (r := 1)
        (by unfold turn; ring) (by simp [turn]) hwb.symm
      intro y hy hyw
      rw [one_mul]
      exact h₁ y hy.1 hyw hy.2
    have hxt := (mem_insert.mp ((mem_insert.mp ((mem_insert.mp hx).resolve_left hxw)).resolve_left
      hxa)).resolve_left hxb
    rw [← coe_erase]
    intro hm
    exact notMem_erase _ _ (hc.forced ((coe_subset.mpr (erase_subset _ u)).trans hup) (htp hxt) hm)
  · intro x hx hm
    by_cases hxp : x ∈ p
    · exact hc.forced hup hxp hm
    have hxr : x ∈ inside s p \ p := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hx, convexHull_min hup (convex_convexHull ℝ _) hm⟩, hxp⟩
    by_contra hxu
    have hxw : x ≠ w := fun e => hxu (e ▸ mem_insert_self _ _)
    have hxa : x ≠ a := fun e => hxu (e ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hxb : x ≠ b := fun e =>
      hxu (e ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    have hws := hus (mem_insert_self _ _)
    have has := hus (mem_insert_of_mem (mem_insert_self _ _))
    have hbs := hus (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    apply hem x hxr
    · rw [turn_swap, neg_pos]
      exact hside x hxr hxa hxb
    · apply lt_of_le_of_ne _ (gp_turn hs hws hbs hx hwb hxw.symm hxb.symm).symm
      refine turn_nonneg ?_ hm
      intro y hy
      by_cases hyw : y = w
      · simp [hyw, turn]
      by_cases hyb : y = b
      · rw [hyb]; exact le_of_eq (by unfold turn; ring)
      exact (h₁ y hy hyw hyb).le
    · rw [← turn_rotate]
      apply lt_of_le_of_ne _ (gp_turn hs has hws hx hwa.symm hxa.symm hxw.symm).symm
      refine turn_nonneg ?_ hm
      intro y hy
      by_cases hya : y = a
      · simp [hya, turn]
      by_cases hyw : y = w
      · rw [hyw]; exact le_of_eq (by unfold turn; ring)
      exact (h₂ y hy hyw hya).le

private theorem Clean.extend {s u : Finset Plane} (h : Clean s u) {x : Plane}
    (hx : x ∈ s) (hxu : x ∉ u) (hi : InPosition (insert x u)) :
    ∃ v : Finset Plane, v.card = u.card + 1 ∧ Clean s v := by
  classical
  let choices := inside s (insert x u) \ u
  have he : choices.Nonempty := ⟨x, mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨hx, subset_convexHull ℝ _ (mem_insert_self _ _)⟩, hxu⟩⟩
  obtain ⟨w, hw, hmin⟩ := choices.exists_min_image (fun z => (inside s (insert z u)).card) he
  obtain ⟨hwi, hwu⟩ := mem_sdiff.mp hw
  obtain ⟨hws, hwx⟩ := mem_filter.mp hwi
  have hsub {a b : Plane} (ha : a ∈ convexHull ℝ (↑(insert b u) : Set Plane)) :
      (↑(insert a u) : Set Plane) ⊆ convexHull ℝ (↑(insert b u) : Set Plane) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ha
    exact subset_convexHull ℝ _ (mem_insert_of_mem hy)
  have hiw : InPosition (insert w u) := by
    apply convexIndependent_set_iff_notMem_convexHull_sdiff.mpr
    intro z hz
    rw [← coe_erase]
    rcases mem_insert.mp hz with rfl | hzu
    · rw [erase_insert hwu]
      exact fun hm => hwu (h.2.2 _ hws hm)
    · intro hm
      exact notMem_erase _ _ (hi.forced
        ((coe_subset.mpr (erase_subset _ _)).trans (hsub hwx)) (mem_insert_of_mem hzu) hm)
  refine ⟨insert w u, card_insert_of_notMem hwu, insert_subset hws h.1, hiw, ?_⟩
  intro y hy hym
  by_cases hyu : y ∈ u
  · exact mem_insert_of_mem hyu
  have hyc : y ∈ choices := mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨hy, convexHull_min (hsub hwx) (convex_convexHull ℝ _) hym⟩, hyu⟩
  have hle : inside s (insert y u) ⊆ inside s (insert w u) := by
    intro z hz
    obtain ⟨hzs, hzm⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzs, convexHull_min (hsub hym) (convex_convexHull ℝ _) hzm⟩
  have heq := eq_of_subset_of_card_le hle (hmin y hyc)
  have hw' : w ∈ inside s (insert y u) := by
    rw [heq]
    exact mem_filter.mpr ⟨hws, subset_convexHull ℝ _ (mem_insert_self _ _)⟩
  have hwy := hiw.forced (hsub hym) (mem_insert_self _ _) (mem_filter.mp hw').2
  exact mem_insert.mpr (Or.inl ((mem_insert.mp hwy).resolve_right hwu).symm)

private theorem exposed_pair {a b : Plane} {u : Finset Plane} (hab : a ≠ b)
    (h : ∀ x ∈ u, x ≠ a → x ≠ b → 0 < turn a b x) {x : Plane} (hx : x = a ∨ x = b) :
    x ∉ convexHull ℝ ((u : Set Plane) \ {x}) := by
  rcases hx with rfl | rfl
  · apply supported_not_mem (a := x) (b := b) (y := b) (r := 1)
      (by simp [turn]) (by unfold turn; ring) hab
    intro y hy hyb
    rw [one_mul]
    exact h y hy.1 hy.2 hyb
  · apply supported_not_mem (a := a) (b := x) (y := a) (r := 1)
      (by unfold turn; ring) (by simp [turn]) hab.symm
    intro y hy hya
    rw [one_mul]
    exact h y hy.1 hya hy.2

/-- `expose c d`: in an explicit finite set, all points but `c, d` are left of `c d`,
as the hypotheses in context say. -/
local macro "expose " c:term:max d:term:max : tactic => `(tactic| (
  refine ⟨$c, $d, by simp, by first | assumption | exact Ne.symm ‹_›, ?_⟩
  intro y hy h₁ h₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  (repeat' refine Or.elim hy (fun hy => ?_) (fun hy => ?_)) <;> subst hy <;>
    first
    | exact absurd rfl h₁
    | exact absurd rfl h₂
    | assumption))

section

/-- Signed orientation: `L σ a b c` says that `a, b, c` turn left if `σ = 1`, right if `σ = -1`.
Then `c` is called beyond `a b`. -/
private def L (σ : ℝ) (a b c : Plane) : Prop := 0 < σ * turn a b c

variable {σ : ℝ} {a b c d e t : Plane}

private theorem L.rot (h : L σ a b c) : L σ b c a := by
  unfold L at *
  rwa [← turn_rotate]

private theorem L.rot' (h : L σ a b c) : L σ c a b := h.rot.rot

private theorem L.neg : L (-σ) a b c ↔ L σ b a c := by
  unfold L
  rw [turn_swap a b c, neg_mul_neg]

private theorem L.asymm (h : L σ a b c) (h' : L σ b a c) : False := by
  unfold L at *
  rw [turn_swap b a c, mul_neg] at h'
  linarith

private theorem L.ne₁ (h : L σ a b c) : a ≠ b := by
  rintro rfl
  exact h.asymm h

/-- If `t` lies inside the angles seen from `a, b, c` then `a, b, c` turn left. -/
private theorem L.tri (h₁ : L σ t b c) (h₂ : L σ a t c) (h₃ : L σ a b t) : L σ a b c := by
  unfold L at *
  have : turn a b c = turn t b c + turn a t c + turn a b t := by unfold turn; ring
  rw [this, mul_add, mul_add]
  positivity

private theorem gp_id (a b c d e : Plane) :
    turn a b d * turn a c e = turn a b c * turn a d e + turn a b e * turn a c d := by
  unfold turn
  ring

private theorem gp_aux {x y z w u v : ℝ} (he : u * v = x * y + z * w)
    (h₁ : 0 < σ * x * (σ * y)) (h₂ : 0 < σ * z * (σ * w)) (h₃ : 0 < σ * v) : 0 < σ * u := by
  have : 0 < σ * u * (σ * v) := by
    have : σ * u * (σ * v) = σ * x * (σ * y) + σ * z * (σ * w) := by linear_combination σ ^ 2 * he
    rw [this]
    exact add_pos h₁ h₂
  exact pos_of_mul_pos_left this h₃.le

private theorem gp₁ (h₁ : L σ a b c) (h₂ : L σ a d e) (h₃ : L σ a b e) (h₄ : L σ a c d)
    (h₅ : L σ a c e) :
    L σ a b d :=
  gp_aux (gp_id a b c d e) (mul_pos h₁ h₂) (mul_pos h₃ h₄) h₅

private theorem gp₂ (h₁ : L σ a c b) (h₂ : L σ a e d) (h₃ : L σ a b e) (h₄ : L σ a c d)
    (h₅ : L σ a c e) :
    L σ a b d := by
  refine gp_aux (gp_id a b c d e) ?_ (mul_pos h₃ h₄) h₅
  rw [turn_flip a b c, turn_flip a d e]
  simpa using mul_pos h₁ h₂

private theorem gp₃ (h₁ : L σ a b c) (h₂ : L σ a d e) (h₃ : L σ a e b) (h₄ : L σ a d c)
    (h₅ : L σ a c e) :
    L σ a b d := by
  refine gp_aux (gp_id a b c d e) (mul_pos h₁ h₂) ?_ h₅
  rw [turn_flip a b e, turn_flip a c d]
  simpa using mul_pos h₃ h₄

private theorem gp₄ (h₁ : L σ a c b) (h₂ : L σ a e d) (h₃ : L σ a e b) (h₄ : L σ a d c)
    (h₅ : L σ a c e) :
    L σ a b d := by
  refine gp_aux (gp_id a b c d e) ?_ ?_ h₅
  · rw [turn_flip a b c, turn_flip a d e]
    simpa using mul_pos h₁ h₂
  · rw [turn_flip a b e, turn_flip a c d]
    simpa using mul_pos h₃ h₄

private theorem L.total {s : Finset Plane} (hs : NonTrilinear (s : Set Plane)) (hσ : σ = 1 ∨ σ = -1)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    L σ a b c ∨ L σ b a c := by
  have h := gp_turn hs ha hb hc hab hac hbc
  unfold L
  rw [turn_swap b a c]
  rcases hσ with rfl | rfl <;> rcases lt_or_gt_of_ne h with h | h
  · right; linarith
  · left; linarith
  · left; linarith
  · right; linarith

end

section

/-- `a, b` are consecutive in `t`, all other points of `t` being on the right (for `σ = 1`). -/
private def E (σ : ℝ) (t : Finset Plane) (a b : Plane) : Prop :=
  a ∈ t ∧ b ∈ t ∧ a ≠ b ∧ ∀ y ∈ t, y ≠ a → y ≠ b → L σ b a y

private theorem E.neg {σ : ℝ} {t : Finset Plane} {a b : Plane} (h : E σ t a b) : E (-σ) t b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun y hy hb ha => L.neg.mpr (h.2.2.2 y hy ha hb)⟩

private theorem edge_iff {t : Finset Plane} {a b : Plane} : E 1 t a b ↔ Edge t a b := by
  unfold E Edge L
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun y _ => forall₂_congr fun _ _ => ?_
  rw [one_mul, turn_swap a b y, neg_lt_zero]

/-- Points of `s` inside the hull of `p`, other than `p`. -/
private noncomputable def low (s p : Finset Plane) : Finset Plane := by
  classical exact inside s p \ p

private theorem low_s {s p : Finset Plane} {x : Plane} (hx : x ∈ low s p) : x ∈ s := by
  classical
  unfold low at hx
  exact (mem_filter.mp (mem_sdiff.mp hx).1).1

private theorem low_p {s p : Finset Plane} {x : Plane} (hx : x ∈ low s p) : x ∉ p := by
  classical
  unfold low at hx
  exact (mem_sdiff.mp hx).2

private theorem low_in {s p : Finset Plane} {x : Plane} (hx : x ∈ low s p) : x ∈ inside s p := by
  classical
  unfold low at hx
  exact (mem_sdiff.mp hx).1

private theorem ne_p {s p : Finset Plane} {x y : Plane} (hx : x ∈ low s p) (hy : y ∈ p) : x ≠ y
    := by
  rintro rfl
  exact low_p hx hy

/-- A minimal convex polygon `p` in `s`, the next two hull layers `q` and `j` inside it, each with
at least five points, and no empty hexagon. The sign `σ` is `1` or `-1`: both values describe the
same configuration, and exchanging them turns a statement into its mirror image. The points of
`low s p` not in `q` are called deep. -/
private structure Nest (σ : ℝ) (s p q j : Finset Plane) : Prop where
  sgn : σ = 1 ∨ σ = -1
  gp : NonTrilinear (s : Set Plane)
  ps : p ⊆ s
  pc : InPosition p
  opt : ∀ t ⊆ inside s p, InPosition t → p.card ≤ t.card → p ⊆ t
  no : ¬ ∃ u : Finset Plane, u.card = 6 ∧ Clean s u
  qr : q ⊆ low s p
  qc : InPosition q
  qcov : (low s p : Set Plane) ⊆ convexHull ℝ (q : Set Plane)
  jr : ∀ z ∈ j, z ∈ low s p ∧ z ∉ q
  jc : InPosition j
  jcov : ∀ z ∈ low s p, z ∉ q → z ∈ convexHull ℝ (j : Set Plane)
  q5 : 5 ≤ q.card
  j5 : 5 ≤ j.card

namespace Nest
variable {σ : ℝ} {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

private theorem mirror : Nest (-σ) s p q j :=
  ⟨by rcases N.sgn with h | h <;> simp [h], N.gp, N.ps, N.pc, N.opt, N.no, N.qr, N.qc, N.qcov, N.jr,
    N.jc, N.jcov, N.q5, N.j5⟩

private theorem qs {x : Plane} (hx : x ∈ q) : x ∈ s := low_s (N.qr hx)

private theorem tot {a b c : Plane} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : L σ a b c ∨ L σ b a c := L.total N.gp N.sgn ha hb hc hab hac hbc

private theorem edge_low {i k y : Plane} (h : E σ q i k) (hy : y ∈ low s p) (hi : y ≠ i)
    (hk : y ≠ k) :
    L σ k i y := by
  classical
  have hr : low s p ⊆ s := fun x hx => low_s hx
  rcases N.sgn with rfl | rfl
  · exact (edge_iff.mpr ((edge_iff.mp h).lift N.gp hr N.qr N.qcov)).2.2.2 y hy hi hk
  · have h' := h.neg
    rw [neg_neg] at h'
    have := (edge_iff.mpr ((edge_iff.mp h').lift N.gp hr N.qr N.qcov)).2.2.2 y hy hk hi
    exact L.neg.mpr this

private theorem edge_deep {a b y : Plane} (h : E σ j a b) (hy : y ∈ low s p) (hq : y ∉ q)
    (ha : y ≠ a) (hb : y ≠ b) : L σ b a y := by
  classical
  let r := (low s p).filter (· ∉ q)
  have hr : r ⊆ s := fun x hx => low_s (mem_filter.mp hx).1
  have hj : j ⊆ r := fun x hx => mem_filter.mpr (N.jr x hx)
  have hc : (r : Set Plane) ⊆ convexHull ℝ (j : Set Plane) := fun x hx =>
    N.jcov x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hyr : y ∈ r := mem_filter.mpr ⟨hy, hq⟩
  rcases N.sgn with rfl | rfl
  · exact (edge_iff.mpr ((edge_iff.mp h).lift N.gp hr hj hc)).2.2.2 y hyr ha hb
  · have h' := h.neg
    rw [neg_neg] at h'
    have := (edge_iff.mpr ((edge_iff.mp h').lift N.gp hr hj hc)).2.2.2 y hyr hb ha
    exact L.neg.mpr this

/-- Convex position for a set in the hull of `p`: only its points not in `p` need a supporting
line. -/
private theorem position {u : Finset Plane} (hu : u ⊆ inside s p)
    (h : ∀ c ∈ u, c ∉ p → ∃ a b, (c = a ∨ c = b) ∧ a ≠ b ∧ ∀ y ∈ u, y ≠ a → y ≠ b → L σ a b y) :
    InPosition u := by
  classical
  apply convexIndependent_set_iff_notMem_convexHull_sdiff.mpr
  intro c hc
  by_cases hcp : c ∈ p
  · rw [← coe_erase]
    intro hm
    exact notMem_erase _ _ (N.pc.forced ((coe_subset.mpr ((erase_subset _ u).trans hu)).trans
      inside_sub) hcp hm)
  obtain ⟨a, b, hcab, hab, hy⟩ := h c hc hcp
  rcases N.sgn with rfl | rfl
  · refine exposed_pair hab (fun y h₁ h₂ h₃ => ?_) hcab
    simpa [L] using hy y h₁ h₂ h₃
  · refine exposed_pair hab.symm (fun y h₁ h₂ h₃ => ?_) hcab.symm
    have := hy y h₁ h₃ h₂
    rw [L.neg, L, one_mul] at this
    exact this

/-- A clean pentagon cannot be extended. -/
private theorem no_extend {u : Finset Plane} (hu : Clean s u) (h5 : u.card = 5) {x : Plane}
    (hx : x ∈ s) (hxu : x ∉ u) : ¬ InPosition (insert x u) := by
  intro hi
  obtain ⟨v, hv, hc⟩ := hu.extend hx hxu hi
  exact N.no ⟨v, by omega, hc⟩

private theorem no_six {u : Finset Plane} (hu : Clean s u) : u.card ≤ 5 := by
  by_contra! h
  exact N.no (hu.six h)

end Nest

end

section

private theorem next_edge {s q : Finset Plane} (hs : NonTrilinear (s : Set Plane))
    (hq : q ⊆ s) (hc : InPosition q) (hn : 1 < q.card) {a : Plane} (ha : a ∈ q) :
    ∃ b, Edge q a b := by
  have hnt : NonTrilinear (↑(insert a (q.erase a)) : Set Plane) := by
    rw [insert_erase ha]
    exact NonTrilinear.subset (coe_subset.mpr hq) hs
  have hne : (q.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have ha' : a ∉ convexHull ℝ (↑(q.erase a) : Set Plane) := by
    rw [coe_erase]
    exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc _ ha
  obtain ⟨b, hb, hbt⟩ := (turn_ends hnt hne ha').1
  obtain ⟨hba, hbq⟩ := mem_erase.mp hb
  refine ⟨b, ha, hbq, hba.symm, fun y hy hya hyb => ?_⟩
  rw [turn_flip, neg_lt_zero]
  exact hbt _ (mem_erase.mpr ⟨hya, hy⟩) hyb

private theorem E.exists_next {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s q : Finset Plane}
    (hs : NonTrilinear (s : Set Plane)) (hq : q ⊆ s) (hc : InPosition q) (hn : 1 < q.card)
    {a : Plane} (ha : a ∈ q) : ∃ b, E σ q a b := by
  rcases hσ with rfl | rfl
  · exact (next_edge hs hq hc hn ha).imp fun b hb => edge_iff.mpr hb
  · exact (exists_edge hs hq hc hn ha).imp fun b hb => (edge_iff.mpr hb).neg

private theorem E.exists_prev {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s q : Finset Plane}
    (hs : NonTrilinear (s : Set Plane)) (hq : q ⊆ s) (hc : InPosition q) (hn : 1 < q.card)
    {a : Plane} (ha : a ∈ q) : ∃ b, E σ q b a := by
  obtain ⟨b, hb⟩ := E.exists_next (σ := -σ) (by rcases hσ with h | h <;> simp [h]) hs hq hc hn ha
  have := hb.neg
  rw [neg_neg] at this
  exact ⟨b, this⟩

private theorem E.next_unique {σ : ℝ} {q : Finset Plane} {a b c : Plane} (h : E σ q a b)
    (h' : E σ q a c) :
    b = c := by
  by_contra hne
  have h₁ := h.2.2.2 c h'.2.1 h'.2.2.1.symm (Ne.symm hne)
  have h₂ := h'.2.2.2 b h.2.1 h.2.2.1.symm hne
  exact h₁.rot.asymm h₂

private theorem E.prev_unique {σ : ℝ} {q : Finset Plane} {a b c : Plane} (h : E σ q b a)
    (h' : E σ q c a) :
    b = c := h.neg.next_unique h'.neg

open Classical in
/-- The points of `p` beyond the line from `a` to `b`. -/
private noncomputable def V (σ : ℝ) (p : Finset Plane) (a b : Plane) : Finset Plane := p.filter
    (L σ a b)

private theorem mem_V {σ : ℝ} {p : Finset Plane} {a b x : Plane} : x ∈ V σ p a b ↔ x ∈ p ∧ L σ a b x
    := by
  classical
  simp [V]

namespace Nest
variable {σ : ℝ} {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

/-- Exchange: a convex chain inside `p` is shorter than the part of `p` which it cuts off. -/
private theorem exchange {C D : Finset Plane} (hC : C ⊆ low s p) (hne : C.Nonempty) (hD : D ⊆ p)
    (h : ∀ c ∈ C, ∃ a b, (c = a ∨ c = b) ∧ a ∈ C ∧ b ∈ C ∧ a ≠ b ∧
      (∀ y ∈ C, y ≠ a → y ≠ b → L σ b a y) ∧ ∀ x ∈ p, L σ a b x → x ∈ D) :
    C.card + 1 ≤ D.card := by
  classical
  have hdisj : Disjoint C (p \ D) := disjoint_left.mpr fun x hx hx' =>
    low_p (hC hx) (mem_sdiff.mp hx').1
  let T := C ∪ (p \ D)
  have hT : T ⊆ inside s p := by
    refine union_subset (fun x hx => low_in (hC hx)) fun x hx => ?_
    have := (mem_sdiff.mp hx).1
    exact mem_filter.mpr ⟨N.ps this, subset_convexHull ℝ _ this⟩
  have hpos : InPosition T := by
    refine N.position hT fun c hc hcp => ?_
    have hcC : c ∈ C := (mem_union.mp hc).resolve_right fun h' => hcp (mem_sdiff.mp h').1
    obtain ⟨a, b, hcab, ha, hb, hab, hy, hx⟩ := h c hcC
    refine ⟨b, a, hcab.symm, hab.symm, fun y hyT hyb hya => ?_⟩
    rcases mem_union.mp hyT with hyC | hyp
    · exact hy y hyC hya hyb
    obtain ⟨hyp, hyD⟩ := mem_sdiff.mp hyp
    exact (N.tot (low_s (hC ha)) (low_s (hC hb)) (N.ps hyp) hab hya.symm hyb.symm).resolve_left
      fun h' => hyD (hx y hyp h')
  have hlt : T.card < p.card := by
    by_contra! hge
    have hpT := N.opt T hT hpos hge
    obtain ⟨c, hc⟩ := hne
    have hcT : c ∈ T := mem_union_left _ hc
    have hcp := low_p (hC hc)
    refine convexIndependent_set_iff_notMem_convexHull_sdiff.mp hpos c hcT ?_
    refine convexHull_mono (fun x hx => ?_) (inside_sub (low_in (hC hc)))
    exact ⟨hpT hx, fun e => hcp (e ▸ hx)⟩
  have hcard : T.card = C.card + (p.card - D.card) := by
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hD]
  have := card_le_card hD
  omega

private theorem next_q {a : Plane} (ha : a ∈ q) : ∃ b, E σ q a b :=
  E.exists_next N.sgn N.gp (fun _ => N.qs) N.qc (by have := N.q5; omega) ha

private theorem prev_q {a : Plane} (ha : a ∈ q) : ∃ b, E σ q b a :=
  E.exists_prev N.sgn N.gp (fun _ => N.qs) N.qc (by have := N.q5; omega) ha

private theorem next_j {a : Plane} (ha : a ∈ j) : ∃ b, E σ j a b :=
  E.exists_next N.sgn N.gp (fun _ h => low_s (N.jr _ h).1) N.jc (by have := N.j5; omega) ha

private theorem prev_j {a : Plane} (ha : a ∈ j) : ∃ b, E σ j b a :=
  E.exists_prev N.sgn N.gp (fun _ h => low_s (N.jr _ h).1) N.jc (by have := N.j5; omega) ha

/-- At most two points of `p` lie in the sector of an edge of `q` seen from a deep point. -/
private theorem sector {i k z : Plane} (h : E σ q i k) (hz : z ∈ low s p) (hzq : z ∉ q)
    {t : Finset Plane}
    (ht : t ⊆ p) (hw : ∀ x ∈ t, L σ i k x ∧ L σ i z x ∧ L σ z k x) : t.card ≤ 2 := by
  classical
  have hr : low s p ⊆ s := fun x hx => low_s hx
  have hzi : z ≠ i := fun e => hzq (e ▸ h.1)
  have hzk : z ≠ k := fun e => hzq (e ▸ h.2.1)
  have key {a b : Plane} (he : Edge q a b) (haz : z ≠ a) (hbz : z ≠ b)
      (hw : ∀ x ∈ t, Wedge a b z x) : t.card ≤ 2 := by
    obtain ⟨w, _, _, _, hc, hn⟩ := clean_sector N.gp N.ps N.pc
      (he.lift N.gp hr N.qr N.qcov) hz haz hbz ht hw
    have := N.no_six hc
    omega
  rcases N.sgn with rfl | rfl
  · refine key (edge_iff.mp h) hzi hzk fun x hx => ?_
    obtain ⟨h₁, h₂, h₃⟩ := hw x hx
    have h₂ := h₂.rot
    unfold L at h₁ h₂ h₃
    exact ⟨by linarith, by linarith, by linarith⟩
  · have h' := h.neg
    rw [neg_neg] at h'
    refine key (edge_iff.mp h') hzk hzi fun x hx => ?_
    obtain ⟨h₁, h₂, h₃⟩ := hw x hx
    have h₁ := L.neg.mp h₁
    have h₂ := L.neg.mp h₂
    have h₃ := (L.neg.mp h₃).rot
    unfold L at h₁ h₂ h₃
    refine ⟨by linarith, by linarith, ?_⟩
    linarith

private theorem radial {z x : Plane} (hz : z ∈ low s p) (hzq : z ∉ q) (hx : x ∈ p) :
    ∃ i k, E σ q i k ∧ L σ i k x ∧ L σ i z x ∧ L σ z k x := by
  classical
  rcases N.sgn with rfl | rfl
  · choose! f hf using fun b hb => N.prev_q (a := b) hb
    obtain ⟨b, hb, h₁, h₂, h₃⟩ := radial_sector N.gp N.ps N.pc N.qr N.qcov hz hzq
      (fun b hb => edge_iff.mp (hf b hb)) hx
    refine ⟨f b, b, hf b hb, ?_, ?_, ?_⟩
    · simpa [L] using h₁
    · apply L.rot'
      simpa [L] using h₃
    · simpa [L] using h₂
  · choose! f hf using fun b hb => N.next_q (a := b) hb
    have hf' : ∀ b ∈ q, Edge q (f b) b := fun b hb => by
      have := (hf b hb).neg
      rw [neg_neg] at this
      exact edge_iff.mp this
    obtain ⟨b, hb, h₁, h₂, h₃⟩ := radial_sector N.gp N.ps N.pc N.qr N.qcov hz hzq hf' hx
    refine ⟨b, f b, hf b hb, ?_, ?_, ?_⟩
    · apply L.neg.mpr
      simpa [L] using h₁
    · apply L.neg.mpr
      simpa [L] using h₂
    · apply L.neg.mpr
      apply L.rot'
      simpa [L] using h₃

end Nest

end

section

variable {σ : ℝ}

private theorem mem_tri (hσ : σ = 1 ∨ σ = -1) {t : Set Plane} {a b c z : Plane} (ha : a ∈ t)
    (hb : b ∈ t)
    (hc : c ∈ t) (hu : L σ z b c) (hv : L σ z c a) (hw : L σ z a b) : z ∈ convexHull ℝ t := by
  rcases hσ with rfl | rfl
  · simp only [L, one_mul] at hu hv hw
    exact triangle_mem ha hb hc hu hv hw
  · have hu := L.neg.mp hu
    have hv := L.neg.mp hv
    have hw := L.neg.mp hw
    refine triangle_mem hb ha hc ?_ ?_ ?_
    · simpa [L] using hv.rot
    · simpa [L] using hu.rot
    · simpa [L] using hw.rot

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

/-- No point of `q` lies in a triangle spanned by other points inside `p`. -/
private theorem q_tri {a b c y : Plane} (hy : y ∈ q) (ha : a ∈ low s p) (hb : b ∈ low s p)
    (hc : c ∈ low s p) (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (hu : L σ y b c) (hv : L σ y c a) (hw : L σ y a b) : False := by
  classical
  let t : Finset Plane := {a, b, c}
  have ht : (t : Set Plane) ⊆ convexHull ℝ (q : Set Plane) := by
    intro x hx
    simp only [t, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> apply N.qcov <;> assumption
  have := N.qc.forced ht hy (mem_tri N.sgn (t := (t : Set Plane)) (by simp [t]) (by simp [t])
    (by simp [t]) hu hv hw)
  simp only [t, mem_insert, mem_singleton] at this
  tauto

/-- No point of `q` lies strictly between consecutive points seen from a deep point. -/
private theorem no_between {i k z y : Plane} (h : E σ q i k) (hz : z ∈ low s p) (hzq : z ∉ q)
    (hy : y ∈ q) (h₁ : L σ i z y) (h₂ : L σ z k y) : False := by
  have hyi : y ≠ i := by rintro rfl; exact h₁.rot'.ne₁ rfl
  have hyk : y ≠ k := by rintro rfl; exact h₂.rot.ne₁ rfl
  exact N.q_tri hy (N.qr h.1) hz (N.qr h.2.1) hyi (fun e => hzq (e ▸ hy)) hyk h₂.rot'
    (h.2.2.2 y hy hyi hyk).rot' h₁.rot'

private theorem prev_of_left {h i k z x : Plane} (e₁ : E σ q h i) (e₂ : E σ q i k)
    (hz : z ∈ low s p)
    (hzq : z ∉ q) (hhk : h ≠ k) (hx : L σ i k x) (hl : L σ z i x) : L σ h i x := by
  have hz1 := N.edge_low e₁ hz (fun e => hzq (e ▸ e₁.1)) (fun e => hzq (e ▸ e₁.2.1))
  have hz2 := N.edge_low e₂ hz (fun e => hzq (e ▸ e₂.1)) (fun e => hzq (e ▸ e₂.2.1))
  have hk := e₂.2.2.2 h e₁.1 e₁.2.2.1 hhk
  exact (gp₃ hl.rot hk.rot hx hz1 hz2.rot).rot'

private theorem next_of_right {h i k z x : Plane} (e₁ : E σ q h i) (e₂ : E σ q i k)
    (hz : z ∈ low s p)
    (hzq : z ∉ q) (hhk : h ≠ k) (hx : L σ h i x) (hr : L σ i z x) : L σ i k x := by
  have hz1 := N.edge_low e₁ hz (fun e => hzq (e ▸ e₁.1)) (fun e => hzq (e ▸ e₁.2.1))
  have hz2 := N.edge_low e₂ hz (fun e => hzq (e ▸ e₂.1)) (fun e => hzq (e ▸ e₂.2.1))
  have hk := e₂.2.2.2 h e₁.1 e₁.2.2.1 hhk
  exact gp₄ hk.rot hr hz2.rot hx.rot hz1

/-- If `i` is beyond `a b`, the points beyond `i k` on the left of the ray `b i` are on the left of
the ray `a i`. -/
private theorem left_mono {i k a b x : Plane} (e : E σ q i k) (ha : a ∈ low s p) (haq : a ∉ q)
    (hb : b ∈ low s p) (hbq : b ∉ q) (hi : L σ a b i) (hx : L σ i k x) (hl : L σ b i x) :
    L σ a i x := by
  have ha2 := N.edge_low e ha (fun e' => haq (e' ▸ e.1)) (fun e' => haq (e' ▸ e.2.1))
  have hb2 := N.edge_low e hb (fun e' => hbq (e' ▸ e.1)) (fun e' => hbq (e' ▸ e.2.1))
  exact (gp₃ hl.rot ha2.rot hx hi.rot' hb2.rot).rot'

private theorem left_mono' {h i a b x : Plane} (e : E σ q h i) (ha : a ∈ low s p) (haq : a ∉ q)
    (hb : b ∈ low s p) (hbq : b ∉ q) (hi : L σ a b i) (hx : L σ h i x) (hl : L σ b i x) :
    L σ a i x := by
  have ha1 := N.edge_low e ha (fun e' => haq (e' ▸ e.1)) (fun e' => haq (e' ▸ e.2.1))
  have hb1 := N.edge_low e hb (fun e' => hbq (e' ▸ e.1)) (fun e' => hbq (e' ▸ e.2.1))
  exact (gp₁ hx.rot hi.rot' hl.rot ha1 hb1).rot'

private theorem card_V {i k : Plane} (e : E σ q i k) : (V σ p i k).card = 3 := by
  classical
  apply le_antisymm
  · have key {a b : Plane} (he : Edge q a b) : (cap p a b).card ≤ 3 := by
      have hc := Edge.clean N.ps N.pc (he.lift N.gp (fun x hx => low_s hx) N.qr N.qcov)
      have h5 := N.no_six hc
      have hb : b ∉ cap p a b := fun h => low_p (N.qr he.2.1) (mem_filter.mp h).1
      have ha : a ∉ insert b (cap p a b) := fun h => low_p (N.qr he.1)
        (mem_filter.mp ((mem_insert.mp h).resolve_left he.2.2.1)).1
      rw [card_insert_of_notMem ha, card_insert_of_notMem hb] at h5
      omega
    rcases N.sgn with rfl | rfl
    · refine (card_le_card fun x hx => ?_).trans (key (edge_iff.mp e))
      obtain ⟨hx, h⟩ := mem_V.mp hx
      exact mem_filter.mpr ⟨hx, by simpa [L] using h⟩
    · have e' := e.neg
      rw [neg_neg] at e'
      refine (card_le_card fun x hx => ?_).trans (key (edge_iff.mp e'))
      obtain ⟨hx, h⟩ := mem_V.mp hx
      exact mem_filter.mpr ⟨hx, by simpa [L] using L.neg.mp h⟩
  · have := N.exchange (C := {i, k}) (D := V σ p i k) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact N.qr e.1
      · rw [mem_singleton.mp hx]; exact N.qr e.2.1) ⟨i, by simp⟩ (filter_subset _ _) (by
      intro c hc
      refine ⟨i, k, by simpa using hc, by simp, by simp, e.2.2.1, ?_,
        fun x hx h => mem_V.mpr ⟨hx, h⟩⟩
      intro y hy h₁ h₂
      simp only [mem_insert, mem_singleton] at hy
      tauto)
    rw [card_pair e.2.2.1] at this
    exact this

private theorem card_VV {h i k : Plane} (e₁ : E σ q h i) (e₂ : E σ q i k) (hhk : h ≠ k) :
    4 ≤ (V σ p h i ∪ V σ p i k).card := by
  classical
  have := N.exchange (C := {h, i, k}) (D := V σ p h i ∪ V σ p i k) (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact N.qr e₁.1
      · exact N.qr e₂.1
      · exact N.qr e₂.2.1) ⟨i, by simp⟩ (union_subset (filter_subset _ _) (filter_subset _ _)) (by
      intro c hc
      simp only [mem_insert, mem_singleton] at hc
      have key₁ : ∃ a b, (c = a ∨ c = b) ∧ a ∈ ({h, i, k} : Finset Plane) ∧
          b ∈ ({h, i, k} : Finset Plane) ∧ a ≠ b ∧ (∀ y ∈ ({h, i, k} : Finset Plane), y ≠ a →
          y ≠ b → L σ b a y) ∧ ∀ x ∈ p, L σ a b x → x ∈ V σ p h i ∪ V σ p i k := by
        by_cases hck : c = k
        · refine ⟨i, k, Or.inr hck, by simp, by simp, e₂.2.2.1, ?_, fun x hx h =>
            mem_union_right _ (mem_V.mpr ⟨hx, h⟩)⟩
          intro y hy h₁ h₂
          simp only [mem_insert, mem_singleton] at hy
          obtain rfl : y = h := by tauto
          exact e₂.2.2.2 _ e₁.1 e₁.2.2.1 hhk
        · refine ⟨h, i, by tauto, by simp, by simp, e₁.2.2.1, ?_, fun x hx h =>
            mem_union_left _ (mem_V.mpr ⟨hx, h⟩)⟩
          intro y hy h₁ h₂
          simp only [mem_insert, mem_singleton] at hy
          obtain rfl : y = k := by tauto
          exact e₁.2.2.2 _ e₂.2.1 hhk.symm e₂.2.2.1.symm
      exact key₁)
  rwa [card_insert_of_notMem (by simp [e₁.2.2.1, hhk]), card_pair e₂.2.2.1] at this

end Nest

end

section

variable {σ : ℝ}

private theorem Clean.sub {s u v : Finset Plane} (h : Clean s u) (hv : v ⊆ u) : Clean s v := by
  have hvu := coe_subset.mpr hv
  refine ⟨hv.trans h.1, h.2.1.mono hvu, fun x hx hm => ?_⟩
  exact convexIndependent_set_iff_inter_convexHull_subset.mp h.2.1 _ hvu
    ⟨h.2.2 x hx (convexHull_mono hvu hm), hm⟩

private theorem not_mem_hull (hσ : σ = 1 ∨ σ = -1) {u : Finset Plane} {c d y : Plane}
    (h : ∀ v ∈ u, v = c ∨ v = d ∨ L σ c d v) (hy : L σ d c y) :
    y ∉ convexHull ℝ (u : Set Plane) := by
  have key {c d : Plane} (h : ∀ v ∈ u, v = c ∨ v = d ∨ 0 < turn c d v) (hy : turn c d y < 0) :
      y ∉ convexHull ℝ (u : Set Plane) := by
    intro hm
    refine hy.not_ge (turn_nonneg (fun v hv => ?_) hm)
    rcases h v hv with rfl | rfl | h
    · simp [turn]
    · exact le_of_eq (by unfold turn; ring)
    · exact h.le
  rcases hσ with rfl | rfl
  · refine key (c := c) (d := d) (fun v hv => by simpa [L] using h v hv) ?_
    rw [turn_swap, neg_lt_zero]
    simpa [L] using hy
  · refine key (c := d) (d := c) (fun v hv => ?_) ?_
    · rcases h v hv with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (by simpa [L] using L.neg.mp h))
    · rw [turn_swap, neg_lt_zero]
      simpa [L] using L.neg.mp hy

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

private theorem jl {a : Plane} (ha : a ∈ j) : a ∈ low s p := (N.jr a ha).1
private theorem jq {a : Plane} (ha : a ∈ j) : a ∉ q := (N.jr a ha).2

private theorem q_sub : (q : Set Plane) ⊆ convexHull ℝ (p : Set Plane) :=
  fun _ hx => inside_sub (low_in (N.qr hx))

/-- The points of `q` beyond an edge of `j` form a clean polygon with that edge. -/
private theorem vis_clean {a b : Plane} (e : E σ j a b) :
    Clean s (insert a (insert b (V σ q a b))) := by
  classical
  have deep {y : Plane} : y ∈ inside s q \ q ↔ y ∈ low s p ∧ y ∉ q := by
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp h
      obtain ⟨hs, hc⟩ := mem_filter.mp h₁
      have hy : y ∈ inside s p :=
        mem_filter.mpr ⟨hs, convexHull_min N.q_sub (convex_convexHull ℝ _) hc⟩
      exact ⟨mem_sdiff.mpr ⟨hy, fun hyp => h₂ (N.pc.forced N.q_sub hyp hc)⟩, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨low_s h₁, N.qcov h₁⟩, h₂⟩
  have key {τ : ℝ} (M : Nest τ s p q j) {a b : Plane} (e : E τ j a b) :
      E τ (inside s q \ q) a b := by
    refine ⟨deep.mpr (M.jr a e.1), deep.mpr (M.jr b e.2.1), e.2.2.1, fun y hy h₁ h₂ => ?_⟩
    exact M.edge_deep e (deep.mp hy).1 (deep.mp hy).2 h₁ h₂
  have hq : q ⊆ s := fun _ => N.qs
  rcases N.sgn with rfl | rfl
  · have := Edge.clean hq N.qc (edge_iff.mp (key N e))
    refine this.sub ?_
    refine insert_subset_insert _ (insert_subset_insert _ fun x hx => ?_)
    obtain ⟨h₁, h₂⟩ := mem_V.mp hx
    exact mem_filter.mpr ⟨h₁, by simpa [L] using h₂⟩
  · have e' := e.neg
    have M := N.mirror
    rw [neg_neg] at e' M
    have := Edge.clean hq N.qc (edge_iff.mp (key M e'))
    refine this.sub ?_
    rw [insert_comm]
    refine insert_subset_insert _ (insert_subset_insert _ fun x hx => ?_)
    obtain ⟨h₁, h₂⟩ := mem_V.mp hx
    exact mem_filter.mpr ⟨h₁, by simpa [L] using L.neg.mp h₂⟩

private theorem vis_card {a b : Plane} (e : E σ j a b) : (V σ q a b).card ≤ 3 := by
  classical
  have h := N.no_six (N.vis_clean e)
  have hb : b ∉ V σ q a b := fun h => N.jq e.2.1 (mem_V.mp h).1
  have ha : a ∉ insert b (V σ q a b) := fun h => N.jq e.1
    (mem_V.mp ((mem_insert.mp h).resolve_left e.2.2.1)).1
  rw [card_insert_of_notMem ha, card_insert_of_notMem hb] at h
  omega

/-- A convex polygon with an edge of `j` whose other vertices lie beyond that edge is clean once
it contains no further point of `q`. -/
private theorem clean_above {a b : Plane} (e : E σ j a b) {S : Finset Plane}
    (hS : ∀ x ∈ S, (x ∈ q ∨ x ∈ p) ∧ L σ a b x) (hpos : InPosition (insert a (insert b S)))
    (hno : ∀ y ∈ q, y ∉ S → L σ a b y →
      y ∉ convexHull ℝ (↑(insert a (insert b S)) : Set Plane)) :
    Clean s (insert a (insert b S)) := by
  classical
  have hin : insert a (insert b S) ⊆ inside s p := by
    refine insert_subset (low_in (N.jl e.1)) (insert_subset (low_in (N.jl e.2.1)) fun x hx => ?_)
    rcases (hS x hx).1 with h | h
    · exact low_in (N.qr h)
    · exact mem_filter.mpr ⟨N.ps h, subset_convexHull ℝ _ h⟩
  have hsub := (coe_subset.mpr hin).trans inside_sub
  refine ⟨hin.trans (filter_subset _ _), hpos, fun x hx hm => ?_⟩
  by_cases hxp : x ∈ p
  · exact N.pc.forced hsub hxp hm
  have hxl : x ∈ low s p := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨hx, convexHull_min hsub (convex_convexHull ℝ _) hm⟩, hxp⟩
  by_contra hxu
  have hxa : x ≠ a := fun h => hxu (h ▸ mem_insert_self _ _)
  have hxb : x ≠ b := fun h => hxu (h ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hxS : x ∉ S := fun h => hxu (mem_insert_of_mem (mem_insert_of_mem h))
  have below : L σ b a x → False := fun h => not_mem_hull N.sgn (c := a) (d := b) (fun v hv => by
    rcases mem_insert.mp hv with h | h
    · exact Or.inl h
    rcases mem_insert.mp h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hS v h).2)) h hm
  by_cases hxq : x ∈ q
  · rcases N.tot (low_s (N.jl e.1)) (low_s (N.jl e.2.1)) hx e.2.2.1 hxa.symm hxb.symm with h | h
    · exact hno x hxq hxS h hm
    · exact below h
  · exact below (N.edge_deep e hxl hxq hxa hxb)

end Nest

end

section

variable {σ : ℝ}

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

private theorem p_in {x : Plane} (hx : x ∈ p) : x ∈ inside s p := by
  classical exact mem_filter.mpr ⟨N.ps hx, subset_convexHull ℝ _ hx⟩

/-- A point beyond `i k` and between the rays `a i` and `b k` is beyond `a b`. -/
private theorem strip_above {a b i k x : Plane} (e : E σ j a b) (e' : E σ q i k) (hi : L σ a b i)
    (hk : L σ a b k) (hx : L σ i k x) (hl : L σ i a x) (hr : L σ b k x) : L σ a b x := by
  have ne {z y : Plane} (hz : z ∈ j) (hy : y ∈ q) : z ≠ y := fun h => N.jq hz (h ▸ hy)
  have ha := N.edge_low e' (N.jl e.1) (ne e.1 e'.1) (ne e.1 e'.2.1)
  have hb := N.edge_low e' (N.jl e.2.1) (ne e.2.1 e'.1) (ne e.2.1 e'.2.1)
  have g1 : L σ k x a := gp₁ hx.rot hk.rot' hr.rot ha hb
  exact gp₁ hk hl.rot hi g1.rot' ha.rot'

/-- The clean pentagon `a, b, k, x, i`. -/
private theorem clean_strip {a b i k x : Plane} (e : E σ j a b) (e' : E σ q i k) (hi : L σ a b i)
    (hk : L σ a b k) (hxp : x ∈ p) (hx : L σ i k x) (hl : L σ i a x) (hr : L σ b k x) :
    Clean s {a, b, k, x, i} ∧ ({a, b, k, x, i} : Finset Plane).card = 5 := by
  classical
  have ne {z y : Plane} (hz : z ∈ j) (hy : y ∈ q) : z ≠ y := fun h => N.jq hz (h ▸ hy)
  have ha := N.edge_low e' (N.jl e.1) (ne e.1 e'.1) (ne e.1 e'.2.1)
  have hb := N.edge_low e' (N.jl e.2.1) (ne e.2.1 e'.1) (ne e.2.1 e'.2.1)
  have hx2 := N.strip_above e e' hi hk hx hl hr
  have hab := e.2.2.1
  have hai := ne e.1 e'.1
  have hbk := ne e.2.1 e'.2.1
  have hxa := ne_p (N.jl e.1) hxp
  have hxb := ne_p (N.jl e.2.1) hxp
  have hxi := ne_p (N.qr e'.1) hxp
  have hxk := ne_p (N.qr e'.2.1) hxp
  have hin : ({a, b, k, x, i} : Finset Plane) ⊆ inside s p := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact low_in (N.jl e.1)
    · exact low_in (N.jl e.2.1)
    · exact low_in (N.qr e'.2.1)
    · exact N.p_in hxp
    · exact low_in (N.qr e'.1)
  constructor
  · refine N.clean_above e (S := {k, x, i}) ?_ (N.position hin ?_) ?_
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨Or.inl e'.2.1, hk⟩
      · exact ⟨Or.inr hxp, hx2⟩
      · exact ⟨Or.inl e'.1, hi⟩
    · have h1 := hi.rot'
      have h2 := ha.rot
      have h3 := hk.rot
      have h4 := hb.rot'
      intro c hc hcp
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · expose c b
      · expose a c
      · expose b c
      · exact absurd hxp hcp
      · expose c a
    · intro y hyq hyS hy
      simp only [mem_insert, mem_singleton, not_or] at hyS
      obtain ⟨hyk, _, hyi⟩ := hyS
      have hya := (ne e.1 hyq).symm
      have hyb := (ne e.2.1 hyq).symm
      have hyl := N.qr hyq
      have key : L σ k b y ∨ L σ a i y := by
        rcases N.tot (low_s (N.jl e.2.1)) (N.qs e'.2.1) (N.qs hyq) hbk hyb.symm
          (Ne.symm hyk) with h | h
        · right
          have h' : L σ b i y := by
            rcases N.tot (low_s (N.jl e.2.1)) (N.qs e'.1) (N.qs hyq) (ne e.2.1 e'.1) hyb.symm
              (Ne.symm hyi) with h' | h'
            · exact h'
            · exact (N.no_between e' (N.jl e.2.1) (N.jq e.2.1) hyq h' h).elim
          rcases N.tot (low_s (N.jl e.1)) (N.qs e'.1) (N.qs hyq) hai hya.symm
            (Ne.symm hyi) with h₁ | h₁
          · exact h₁
          · exact (N.q_tri hyq (N.jl e.1) (N.jl e.2.1) (N.qr e'.1) hya hyb hyi h'.rot' h₁.rot'
              hy.rot').elim
        · exact Or.inl h
      rcases key with h | h
      · refine not_mem_hull N.sgn (c := b) (d := k) (fun v hv => ?_) h
        have h3 := hk.rot
        have h4 := hb.rot'
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> tauto
      · refine not_mem_hull N.sgn (c := i) (d := a) (fun v hv => ?_) h
        have h1 := hi.rot'
        have h2 := ha.rot
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> tauto
  · have := e'.2.2.1
    have h1 := ne e.1 e'.2.1
    have h2 := ne e.2.1 e'.1
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hxi.symm]
    all_goals simp_all [eq_comm]

/-- A deep point below `a b` in sight of `i` and `k` leaves no point of `p` in the strip. -/
private theorem strip_empty {a b i k x w : Plane} (e : E σ j a b) (e' : E σ q i k) (hi : L σ a b i)
    (hk : L σ a b k) (hw : w ∈ low s p) (hwq : w ∉ q) (h1 : L σ a w i) (h2 : L σ w b k)
    (hxp : x ∈ p) (hx : L σ i k x) (hl : L σ i a x) (hr : L σ b k x) : False := by
  classical
  obtain ⟨hc, h5⟩ := N.clean_strip e e' hi hk hxp hx hl hr
  have ne {z y : Plane} (hz : z ∈ j) (hy : y ∈ q) : z ≠ y := fun h => N.jq hz (h ▸ hy)
  have ha := N.edge_low e' (N.jl e.1) (ne e.1 e'.1) (ne e.1 e'.2.1)
  have hb := N.edge_low e' (N.jl e.2.1) (ne e.2.1 e'.1) (ne e.2.1 e'.2.1)
  have hx2 := N.strip_above e e' hi hk hx hl hr
  have hwa : w ≠ a := h1.ne₁.symm
  have hwb : w ≠ b := h2.ne₁
  have hbw := N.edge_deep e hw hwq hwa hwb
  have hab := e.2.2.1
  have hai := ne e.1 e'.1
  have hbk := ne e.2.1 e'.2.1
  have hwi : w ≠ i := fun h => hwq (h ▸ e'.1)
  have hwk : w ≠ k := fun h => hwq (h ▸ e'.2.1)
  have hwx := ne_p hw hxp
  refine N.no_extend hc h5 (x := w) (low_s hw) ?_ (N.position ?_ ?_)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hwa, hwb, hwk, hwx, hwi⟩
  · refine insert_subset (low_in hw) fun y hy => ?_
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact low_in (N.jl e.1)
    · exact low_in (N.jl e.2.1)
    · exact low_in (N.qr e'.2.1)
    · exact N.p_in hxp
    · exact low_in (N.qr e'.1)
  · have a1 := hbw.rot
    have a2 : L σ a w k := gp₁ hbw.rot ha.rot' h1 hk hi
    have a3 : L σ a w x := gp₁ hbw.rot hl.rot h1 hx2 hi
    have b1 : L σ w b i := (gp₂ hb.rot' hbw hi.rot h2.rot hk.rot).rot'
    have b2 : L σ w b x := (gp₂ hr hbw hx2.rot h2.rot hk.rot).rot'
    have b3 := hbw.rot'
    have c1 := hi.rot'
    have c2 := ha.rot
    have c3 := h1.rot'
    have d1 := hk.rot
    have d2 := hb.rot'
    have d3 := h2.rot
    intro c hc hcp
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · expose a c
    · expose c w
    · expose w c
    · expose b c
    · exact absurd hxp hcp
    · expose c a

/-- At most one point of `p` lies in the strip. -/
private theorem strip_one {a b i k x y : Plane} (e : E σ j a b) (e' : E σ q i k) (hi : L σ a b i)
    (hk : L σ a b k) (hxp : x ∈ p) (hx : L σ i k x) (hl : L σ i a x) (hr : L σ b k x)
    (hyp : y ∈ p) (hy : L σ i k y) (hl' : L σ i a y) (hr' : L σ b k y) : x = y := by
  classical
  by_contra hxy
  obtain ⟨hc, h5⟩ := N.clean_strip e e' hi hk hxp hx hl hr
  have ne {z y : Plane} (hz : z ∈ j) (hy : y ∈ q) : z ≠ y := fun h => N.jq hz (h ▸ hy)
  have ha := N.edge_low e' (N.jl e.1) (ne e.1 e'.1) (ne e.1 e'.2.1)
  have hb := N.edge_low e' (N.jl e.2.1) (ne e.2.1 e'.1) (ne e.2.1 e'.2.1)
  have hx2 := N.strip_above e e' hi hk hx hl hr
  have hy2 := N.strip_above e e' hi hk hy hl' hr'
  have hab := e.2.2.1
  have hai := ne e.1 e'.1
  have hbk := ne e.2.1 e'.2.1
  refine N.no_extend hc h5 (x := y) (N.ps hyp) ?_ (N.position ?_ ?_)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(ne_p (N.jl e.1) hyp).symm, (ne_p (N.jl e.2.1) hyp).symm,
      (ne_p (N.qr e'.2.1) hyp).symm, Ne.symm hxy, (ne_p (N.qr e'.1) hyp).symm⟩
  · refine insert_subset (N.p_in hyp) fun y hy => ?_
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact low_in (N.jl e.1)
    · exact low_in (N.jl e.2.1)
    · exact low_in (N.qr e'.2.1)
    · exact N.p_in hxp
    · exact low_in (N.qr e'.1)
  · have c1 := hi.rot'
    have c2 := ha.rot
    have d1 := hk.rot
    have d2 := hb.rot'
    intro c hc hcp
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hyp hcp
    · expose c b
    · expose a c
    · expose b c
    · exact absurd hxp hcp
    · expose c a

end Nest

end

section

variable {σ : ℝ}

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

private theorem jne {z y : Plane} (hz : z ∈ j) (hy : y ∈ q) : z ≠ y := fun h => N.jq hz (h ▸ hy)

/-- Three consecutive points of `q` beyond an edge of `j` give a clean pentagon. -/
private theorem tri_clean {a b i k l : Plane} (e : E σ j a b) (e₁ : E σ q i k) (e₂ : E σ q k l)
    (hil : i ≠ l) (hi : L σ a b i) (hk : L σ a b k) (hl : L σ a b l) :
    Clean s {a, b, i, k, l} ∧ ({a, b, i, k, l} : Finset Plane).card = 5 := by
  classical
  constructor
  · refine (N.vis_clean e).sub ?_
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    simp only [mem_insert, mem_V]
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact Or.inr (Or.inr ⟨e₁.1, hi⟩)
    · exact Or.inr (Or.inr ⟨e₂.1, hk⟩)
    · exact Or.inr (Or.inr ⟨e₂.2.1, hl⟩)
  · have h1 := N.jne e.1 e₁.1
    have h2 := N.jne e.1 e₂.1
    have h3 := N.jne e.1 e₂.2.1
    have h4 := N.jne e.2.1 e₁.1
    have h5 := N.jne e.2.1 e₂.1
    have h6 := N.jne e.2.1 e₂.2.1
    have h7 := e.2.2.1
    have h8 := e₁.2.2.1
    have h9 := e₂.2.2.1
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair h9]
    all_goals simp [*]

private theorem tri_in {a b i k l : Plane} (e : E σ j a b) (e₁ : E σ q i k) (e₂ : E σ q k l) :
    ({a, b, i, k, l} : Finset Plane) ⊆ inside s p := by
  intro y hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact low_in (N.jl e.1)
  · exact low_in (N.jl e.2.1)
  · exact low_in (N.qr e₁.1)
  · exact low_in (N.qr e₂.1)
  · exact low_in (N.qr e₂.2.1)

/-- No deep point below `a b` sees both `i` and `l`. -/
private theorem tri_none {a b i k l w : Plane} (e : E σ j a b) (e₁ : E σ q i k) (e₂ : E σ q k l)
    (hil : i ≠ l) (hi : L σ a b i) (hk : L σ a b k) (hl : L σ a b l) (hw : w ∈ low s p)
    (hwq : w ∉ q) (h1 : L σ a w i) (h2 : L σ w b l) : False := by
  classical
  obtain ⟨hc, h5⟩ := N.tri_clean e e₁ e₂ hil hi hk hl
  have ha := N.edge_low e₁ (N.jl e.1) (N.jne e.1 e₁.1) (N.jne e.1 e₁.2.1)
  have hb := N.edge_low e₁ (N.jl e.2.1) (N.jne e.2.1 e₁.1) (N.jne e.2.1 e₁.2.1)
  have ha' := N.edge_low e₂ (N.jl e.1) (N.jne e.1 e₂.1) (N.jne e.1 e₂.2.1)
  have hb' := N.edge_low e₂ (N.jl e.2.1) (N.jne e.2.1 e₂.1) (N.jne e.2.1 e₂.2.1)
  have hli := e₂.2.2.2 i e₁.1 e₁.2.2.1 hil
  have hki := e₁.2.2.2 l e₂.2.1 hil.symm e₂.2.2.1.symm
  have hwa : w ≠ a := h1.ne₁.symm
  have hwb : w ≠ b := h2.ne₁
  have hbw := N.edge_deep e hw hwq hwa hwb
  have hab := e.2.2.1
  have hai := N.jne e.1 e₁.1
  have hbl := N.jne e.2.1 e₂.2.1
  have hkl := e₂.2.2.1
  refine N.no_extend hc h5 (x := w) (low_s hw) ?_ (N.position
    (insert_subset (low_in hw) (N.tri_in e e₁ e₂)) ?_)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hwa, hwb, fun h => hwq (h ▸ e₁.1), fun h => hwq (h ▸ e₂.1), fun h => hwq (h ▸ e₂.2.1)⟩
  · have g1 : L σ a l i := gp₂ hl ha.rot' ha'.rot' hi hk
    have a1 := hbw.rot
    have a2 : L σ a w k := gp₁ hbw.rot ha.rot' h1 hk hi
    have a3 : L σ a w l := gp₁ hbw.rot g1 h1 hl hi
    have b2 : L σ b k w := gp₂ hb'.rot' hbw hk.rot h2.rot hl.rot
    have b1 : L σ w b i := (gp₂ hb.rot' hbw hi.rot b2 hk.rot).rot'
    have b2 := b2.rot'
    have b3 := hbw.rot'
    have c1 := hi.rot'
    have c2 := ha.rot
    have c3 := g1.rot'
    have c4 := h1.rot'
    have d1 := hl.rot
    have d2 := hb'.rot'
    have d3 : L σ b l i := gp₁ hb'.rot' hi.rot hl.rot hb.rot' hk.rot
    have d4 := h2.rot
    have f1 := N.edge_low e₂ hw (fun h => hwq (h ▸ e₂.1)) (fun h => hwq (h ▸ e₂.2.1))
    intro c hc hcp
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · expose a c
    · expose c w
    · expose w c
    · expose c a
    · expose l c
    · expose b c

/-- If `i, k, l` are beyond `a b`, the points of `p` beyond `i k` but not beyond `k l` are on the
left of the ray `a i`. -/
private theorem tri_left {a b i k l x : Plane} (e : E σ j a b) (e₁ : E σ q i k) (e₂ : E σ q k l)
    (hil : i ≠ l) (hi : L σ a b i) (hk : L σ a b k) (hl : L σ a b l) (hxp : x ∈ p)
    (hx : L σ i k x) (hn : L σ l k x) : L σ a i x := by
  classical
  refine (N.tot (low_s (N.jl e.1)) (N.qs e₁.1) (N.ps hxp) (N.jne e.1 e₁.1)
    (ne_p (N.jl e.1) hxp) (ne_p (N.qr e₁.1) hxp)).resolve_right fun hr => ?_
  obtain ⟨hc, h5⟩ := N.tri_clean e e₁ e₂ hil hi hk hl
  have ha := N.edge_low e₁ (N.jl e.1) (N.jne e.1 e₁.1) (N.jne e.1 e₁.2.1)
  have hb := N.edge_low e₁ (N.jl e.2.1) (N.jne e.2.1 e₁.1) (N.jne e.2.1 e₁.2.1)
  have ha' := N.edge_low e₂ (N.jl e.1) (N.jne e.1 e₂.1) (N.jne e.1 e₂.2.1)
  have hb' := N.edge_low e₂ (N.jl e.2.1) (N.jne e.2.1 e₂.1) (N.jne e.2.1 e₂.2.1)
  have hli := e₂.2.2.2 i e₁.1 e₁.2.2.1 hil
  have hab := e.2.2.1
  have hai := N.jne e.1 e₁.1
  have hbl := N.jne e.2.1 e₂.2.1
  have hkl := e₂.2.2.1
  refine N.no_extend hc h5 (x := x) (N.ps hxp) ?_ (N.position
    (insert_subset (N.p_in hxp) (N.tri_in e e₁ e₂)) ?_)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(ne_p (N.jl e.1) hxp).symm, (ne_p (N.jl e.2.1) hxp).symm,
      (ne_p (N.qr e₁.1) hxp).symm, (ne_p (N.qr e₂.1) hxp).symm, (ne_p (N.qr e₂.2.1) hxp).symm⟩
  · have g1 : L σ k x a := gp₁ hx.rot ha'.rot hn.rot ha hli.rot
    have a1 : L σ a b x := gp₁ hk hr.rot hi g1.rot' ha.rot'
    have g2 : L σ i b x := gp₂ hi.rot' hx hb.rot hr ha.rot
    have d3 : L σ b l i := gp₁ hb'.rot' hi.rot hl.rot hb.rot' hk.rot
    have g3 : L σ k x b := gp₁ hx.rot hb'.rot hn.rot hb hli.rot
    have d5 : L σ b l x := gp₁ hb'.rot' g2.rot d3 g3.rot' hb.rot'
    have g4 : L σ a l i := gp₂ hl ha.rot' ha'.rot' hi hk
    have c1 := hi.rot'
    have c2 := ha.rot
    have c3 := g4.rot'
    have d1 := hl.rot
    have d2 := hb'.rot'
    intro c hc hcp
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hxp hcp
    · expose c b
    · expose a c
    · expose c a
    · expose l c
    · expose b c

private theorem tri_right {a b i k l x : Plane} (e : E σ j a b) (e₁ : E σ q i k) (e₂ : E σ q k l)
    (hil : i ≠ l) (hi : L σ a b i) (hk : L σ a b k) (hl : L σ a b l) (hxp : x ∈ p)
    (hx : L σ k l x) (hn : L σ k i x) : L σ l b x :=
  L.neg.mp (N.mirror.tri_left e.neg e₂.neg e₁.neg hil.symm (L.neg.mpr hl) (L.neg.mpr hk)
    (L.neg.mpr hi) hxp (L.neg.mpr hx) (L.neg.mpr hn))

end Nest

end

section

variable {σ : ℝ}

private theorem hull_side (hσ : σ = 1 ∨ σ = -1) {t : Set Plane} {c d y : Plane}
    (h : ∀ v ∈ t, L σ c d v) (hy : y ∈ convexHull ℝ t) : L σ c d y := by
  rcases hσ with rfl | rfl
  · have := turn_pos (a := c) (b := d) (fun v hv => by simpa [L] using h v hv) hy
    simpa [L] using this
  · have := turn_pos (a := d) (b := c) (fun v hv => by simpa [L] using L.neg.mp (h v hv)) hy
    exact L.neg.mpr (by simpa [L] using this)

private theorem tangent (hσ : σ = 1 ∨ σ = -1) {s t : Finset Plane}
    (hs : NonTrilinear (s : Set Plane)) (ht : t ⊆ s) (hne : t.Nonempty) {z : Plane} (hz : z ∈ s)
    (hzt : z ∉ convexHull ℝ (t : Set Plane)) : ∃ i ∈ t, ∀ y ∈ t, y ≠ i → L σ z i y := by
  classical
  have h := turn_ends (hs.subset (coe_subset.mpr (insert_subset hz ht))) hne hzt
  rcases hσ with rfl | rfl
  · obtain ⟨i, hi, h⟩ := h.2
    exact ⟨i, hi, fun y hy hyi => by simpa [L] using h y hy hyi⟩
  · obtain ⟨i, hi, h⟩ := h.1
    refine ⟨i, hi, fun y hy hyi => L.neg.mpr ?_⟩
    have := h y hy hyi
    unfold L
    rw [one_mul]
    rw [turn_rotate]
    exact this

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

private theorem j_sub : (j : Set Plane) ⊆ convexHull ℝ (q : Set Plane) := fun _ hx => N.qcov
    (N.jl hx)

private theorem tan_q {x : Plane} (hx : x ∈ p) :
    ∃ h i k, E σ q h i ∧ E σ q i k ∧ L σ i k x ∧ ¬ L σ h i x := by
  have hxq : x ∉ convexHull ℝ (q : Set Plane) := fun h =>
    low_p (N.qr (N.pc.forced N.q_sub hx h)) hx
  obtain ⟨i, hi, ht⟩ := tangent N.sgn N.gp (fun _ => N.qs) (card_pos.mp (by have := N.q5; omega))
    (N.ps hx) hxq
  obtain ⟨k, hk⟩ := N.next_q hi
  obtain ⟨h, hh⟩ := N.prev_q hi
  exact ⟨h, i, k, hh, hk, (ht k hk.2.1 hk.2.2.1.symm).rot, fun h' =>
    (ht h hh.1 hh.2.2.1).rot.asymm h'⟩

private theorem tan_j {y : Plane} (hy : y ∈ q) :
    ∃ a b c, E σ j a b ∧ E σ j b c ∧ L σ b c y ∧ ¬ L σ a b y := by
  have hyj : y ∉ convexHull ℝ (j : Set Plane) := fun h =>
    N.jq (N.qc.forced N.j_sub hy h) hy
  obtain ⟨b, hb, ht⟩ := tangent N.sgn N.gp (fun _ h => low_s (N.jl h))
    (card_pos.mp (by have := N.j5; omega)) (N.qs hy) hyj
  obtain ⟨c, hc⟩ := N.next_j hb
  obtain ⟨a, ha⟩ := N.prev_j hb
  exact ⟨a, b, c, ha, hc, (ht c hc.2.1 hc.2.2.1.symm).rot, fun h' =>
    (ht a ha.1 ha.2.2.1).rot.asymm h'⟩

private theorem vis_pos {a b : Plane} (e : E σ j a b) : ∃ i ∈ q, L σ a b i := by
  by_contra! h
  have := hull_side N.sgn (t := (q : Set Plane)) (c := b) (d := a) (fun v hv =>
    (N.tot (low_s (N.jl e.1)) (low_s (N.jl e.2.1)) (N.qs hv) e.2.2.1 (N.jne e.1 hv)
      (N.jne e.2.1 hv)).resolve_left (h v hv)) (N.j_sub e.1)
  exact this.rot.ne₁ rfl

private theorem q_other (t : Finset Plane) (ht : t.card ≤ 4) : ∃ y ∈ q, y ∉ t := by
  by_contra! h
  have := card_le_card (show q ⊆ t from h)
  have := N.q5
  omega

private theorem q_ne2 {h i k : Plane} (e₁ : E σ q h i) (e₂ : E σ q i k) : h ≠ k := by
  classical
  rintro rfl
  obtain ⟨y, hy, hn⟩ := N.q_other {h, i} (card_le_two.trans (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact (e₁.2.2.2 y hy hn.1 hn.2).asymm (e₂.2.2.2 y hy hn.2 hn.1)

private theorem q_ne3 {h i k l : Plane} (e₁ : E σ q h i) (e₂ : E σ q i k) (e₃ : E σ q k l) : h ≠ l
    := by
  classical
  rintro rfl
  obtain ⟨y, hy, hn⟩ := N.q_other {h, i, k} (card_le_three.trans (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  exact N.q_tri hy (N.qr e₁.2.1) (N.qr e₁.1) (N.qr e₂.2.1) h₂ h₁ h₃
    (e₃.2.2.2 y hy h₃ h₁).rot' (e₂.2.2.2 y hy h₂ h₃).rot' (e₁.2.2.2 y hy h₁ h₂).rot'

private theorem below {a b y : Plane} (e : E σ j a b) (hy : y ∈ q) (h : ¬ L σ a b y) : L σ b a y :=
  (N.tot (low_s (N.jl e.1)) (low_s (N.jl e.2.1)) (N.qs hy) e.2.2.1 (N.jne e.1 hy)
    (N.jne e.2.1 hy)).resolve_left h

private theorem ej {i k z : Plane} (e : E σ q i k) (hz : z ∈ j) : L σ k i z :=
  N.edge_low e (N.jl hz) (N.jne hz e.1) (N.jne hz e.2.1)

/-- The line of an edge of `j` leaves `q` through one edge only. -/
private theorem descent {a b i k I K : Plane} (e : E σ j a b) (e₁ : E σ q i k) (e₂ : E σ q I K)
    (hi : L σ a b i) (hk : ¬ L σ a b k) (hI : L σ a b I) (hK : ¬ L σ a b K) : i = I := by
  by_contra hiI
  have hkK : k ≠ K := by
    rintro rfl
    exact hiI (e₁.prev_unique e₂)
  have hiK : i ≠ K := by
    rintro rfl
    exact hK hi
  have hIk : I ≠ k := by
    rintro rfl
    exact hk hI
  have ma := low_s (N.jl e.1)
  have mi := N.qs e₁.1
  have mI := N.qs e₂.1
  have hk := N.below e e₁.2.1 hk
  have hK := N.below e e₂.2.1 hK
  have ea := N.ej e₁ e.1
  have eI := e₁.2.2.2 I e₂.1 (Ne.symm hiI) hIk
  have eK := e₁.2.2.2 K e₂.2.1 hiK.symm hkK.symm
  have fa := N.ej e₂ e.1
  have fi := e₂.2.2.2 i e₁.1 hiI hiK
  have fk := e₂.2.2.2 k e₁.2.1 hIk.symm hkK
  rcases N.tot ma mi mI (hi.rot'.ne₁.symm) (hI.rot'.ne₁.symm) hiI with k0 | k0
  · have g1 : L σ i K a := gp₁ fi.rot' ea.rot eK.rot k0.rot eI.rot
    have g2 : L σ a K i := gp₁ hK.rot k0 fa.rot' hi hI
    exact g1.asymm g2.rot
  · have g3 : L σ I k a := gp₁ eI.rot' fa.rot fk.rot k0.rot' fi.rot
    have g4 : L σ a k I := gp₁ hk.rot k0.rot ea.rot' hI hi
    exact g3.asymm g4.rot

/-- The points of `q` beyond an edge of `j` are at most three consecutive ones. -/
private theorem run {a b : Plane} (e : E σ j a b) : ∃ h i k l, E σ q h i ∧ E σ q i k ∧ E σ q k l ∧
    L σ a b k ∧ ¬ L σ a b l ∧ (L σ a b h → L σ a b i) ∧
    ∀ y ∈ q, L σ a b y → y = h ∨ y = i ∨ y = k := by
  classical
  have step {y : Plane} (hy : y ∈ q) (hv : L σ a b y) : ∃ t l, E σ q t l ∧ L σ a b t ∧
      ¬ L σ a b l ∧ (y = t ∨ E σ q y t ∨ ∃ z, E σ q y z ∧ E σ q z t) := by
    obtain ⟨y₁, e₁⟩ := N.next_q hy
    by_cases h₁ : L σ a b y₁
    swap
    · exact ⟨y, y₁, e₁, hv, h₁, Or.inl rfl⟩
    obtain ⟨y₂, e₂⟩ := N.next_q e₁.2.1
    by_cases h₂ : L σ a b y₂
    swap
    · exact ⟨y₁, y₂, e₂, h₁, h₂, Or.inr (Or.inl e₁)⟩
    obtain ⟨y₃, e₃⟩ := N.next_q e₂.2.1
    by_cases h₃ : L σ a b y₃
    swap
    · exact ⟨y₂, y₃, e₃, h₂, h₃, Or.inr (Or.inr ⟨y₁, e₁, e₂⟩)⟩
    exfalso
    have hsub : ({y, y₁, y₂, y₃} : Finset Plane) ⊆ V σ q a b := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_V.mpr ⟨hy, hv⟩
      · exact mem_V.mpr ⟨e₁.2.1, h₁⟩
      · exact mem_V.mpr ⟨e₂.2.1, h₂⟩
      · exact mem_V.mpr ⟨e₃.2.1, h₃⟩
    have h4 : ({y, y₁, y₂, y₃} : Finset Plane).card = 4 := by
      have n1 := e₁.2.2.1
      have n2 := e₂.2.2.1
      have n3 := e₃.2.2.1
      have n4 := N.q_ne2 e₁ e₂
      have n5 := N.q_ne2 e₂ e₃
      have n6 := N.q_ne3 e₁ e₂ e₃
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair n3] <;> simp [*]
    have := card_le_card hsub
    have := N.vis_card e
    omega
  obtain ⟨y, hy, hv⟩ := N.vis_pos e
  obtain ⟨k, l, e₃, hk, hl, _⟩ := step hy hv
  obtain ⟨i, e₂⟩ := N.prev_q e₃.1
  obtain ⟨h, e₁⟩ := N.prev_q e₂.1
  refine ⟨h, i, k, l, e₁, e₂, e₃, hk, hl, fun hh => ?_, fun y hy hv => ?_⟩
  · by_contra hi
    exact N.q_ne2 e₁ e₂ (N.descent e e₁ e₃ hh hi hk hl)
  · obtain ⟨t, l', e', ht, hl', h'⟩ := step hy hv
    obtain rfl := N.descent e e' e₃ ht hl' hk hl
    rcases h' with rfl | h' | ⟨z, hz, hz'⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (h'.prev_unique e₂))
    · obtain rfl := hz'.prev_unique e₂
      exact Or.inl (hz.prev_unique e₁)

end Nest

end

section

variable {σ : ℝ}

private theorem sector_on {b i k x c d : Plane} (hb' : L σ k i b) (hx : L σ i k x) (h1 : L σ i b x)
    (h2 : L σ b k x) (hb : 0 ≤ σ * turn c d b) (h : L σ c d x) : L σ c d i ∨ L σ c d k := by
  by_contra! hn
  unfold L at *
  have key : (σ * turn k i b) * (σ * turn c d x) = -((σ * turn c d b) * (σ * turn i k x)) +
      (σ * turn c d i) * (σ * turn b k x) + (σ * turn c d k) * (σ * turn i b x) := by
    unfold turn
    ring
  have p0 := mul_pos hb' h
  have p1 := mul_nonneg hb hx.le
  have p2 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn.1) h2.le
  have p3 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn.2) h1.le
  linarith

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

/-- A point of `p` beyond an edge `a b` of `j` lies, seen from `a` or from `b`, over an edge of `q`
with an end beyond `a b`. -/
private theorem beyond {a b z x : Plane} (e : E σ j a b) (hz : z = a ∨ z = b) (hxp : x ∈ p)
    (hx : L σ a b x) : ∃ i k, E σ q i k ∧ L σ i k x ∧ L σ i z x ∧ L σ z k x ∧
      (L σ a b i ∨ L σ a b k) := by
  have hzj : z ∈ j := by rcases hz with rfl | rfl; exacts [e.1, e.2.1]
  obtain ⟨i, k, e', h1, h2, h3⟩ := N.radial (N.jl hzj) (N.jq hzj) hxp
  refine ⟨i, k, e', h1, h2, h3, sector_on (N.ej e' hzj) h1 h2 h3 (le_of_eq ?_) hx⟩
  rcases hz with rfl | rfl <;> unfold turn <;> ring

private theorem p_tri {x a b c : Plane} (hx : x ∈ p) (ha : a ∈ low s p) (hb : b ∈ low s p)
    (hc : c ∈ low s p) (hu : L σ x b c) (hv : L σ x c a) (hw : L σ x a b) : False := by
  have h := mem_tri N.sgn (t := (low s p : Set Plane)) ha hb hc hu hv hw
  have hq := convexHull_min N.qcov (convex_convexHull ℝ _) h
  exact low_p (N.qr (N.pc.forced N.q_sub hx hq)) hx

/-- With three points of `q` beyond `a b`, the next points of `p` are not beyond `a b`. -/
private theorem tri_over {a b i k l m x : Plane} (e : E σ j a b) (e₁ : E σ q i k) (e₂ : E σ q k l)
    (e₃ : E σ q l m) (hi : L σ a b i) (hk : L σ a b k) (hl : L σ a b l) (hxp : x ∈ p)
    (hx : L σ l m x) (hn : L σ l k x) (xb : L σ a b x) : False := by
  classical
  have hil := N.q_ne2 e₁ e₂
  obtain ⟨hc, h5⟩ := N.tri_clean e e₁ e₂ hil hi hk hl
  have a1 := N.ej e₁ e.1
  have b1 := N.ej e₁ e.2.1
  have a2 := N.ej e₂ e.1
  have b2 := N.ej e₂ e.2.1
  have q0 := N.ej e₃ e.1
  have q0b := N.ej e₃ e.2.1
  have c1 := e₁.2.2.2 l e₂.2.1 hil.symm e₂.2.2.1.symm
  have c2 := e₂.2.2.2 i e₁.1 e₁.2.2.1 hil
  have q0p := e₃.2.2.2 k e₂.1 e₂.2.2.1 (N.q_ne2 e₂ e₃)
  have q0q := e₃.2.2.2 i e₁.1 hil (N.q_ne3 e₁ e₂ e₃)
  have hab := e.2.2.1
  have hai := N.jne e.1 e₁.1
  have hbx := ne_p (N.jl e.2.1) hxp
  have hkl := e₂.2.2.1
  have hik := e₁.2.2.1
  have hlx := ne_p (N.qr e₂.2.1) hxp
  refine N.no_extend hc h5 (x := x) (N.ps hxp) ?_ (N.position
    (insert_subset (N.p_in hxp) (N.tri_in e e₁ e₂)) ?_)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(ne_p (N.jl e.1) hxp).symm, (ne_p (N.jl e.2.1) hxp).symm,
      (ne_p (N.qr e₁.1) hxp).symm, (ne_p (N.qr e₂.1) hxp).symm, (ne_p (N.qr e₂.2.1) hxp).symm⟩
  · have g1 : L σ l b x := gp₂ b2 hx q0b.rot hn q0p.rot
    have g2 : L σ b l i := gp₁ b2.rot' hi.rot hl.rot b1.rot' hk.rot
    have g3 : L σ b x i := gp₁ g1.rot hi.rot xb.rot g2 hl.rot
    have g4 : L σ b x k := gp₁ g1.rot hk.rot xb.rot b2.rot' hl.rot
    have g5 : L σ a l i := gp₂ hl a1.rot' a2.rot' hi hk
    have g6 : L σ l a x := gp₂ a2 hx q0.rot hn q0p.rot
    have g7 : L σ a x i := gp₂ xb g5 g6.rot hi hl
    have g8 : L σ l i x := gp₂ c1.rot' hx q0q.rot hn q0p.rot
    have g9 : L σ a x k := gp₂ xb a2.rot' g6.rot hk hl
    have g10 : L σ i x k := gp₂ g7.rot' c1.rot g8.rot a1.rot g5.rot'
    have r1 := g1.rot'
    have r2 := g6.rot'
    have r3 := g8.rot'
    have r4 := hn.rot'
    have s1 := a1.rot
    have s2 := hi.rot'
    have s3 := g7.rot'
    have s4 := g5.rot'
    have s5 := g1.rot
    have s6 := g10.rot'
    have hxl := hlx.symm
    intro c hc hcp
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hxp hcp
    · expose c b
    · expose a c
    · expose c a
    · expose c i
    · expose c k

/-- A point beyond `u a` but not beyond `a b` is beyond `a i`. -/
private theorem end_left {a b u i x : Plane} (e : E σ j a b) (e' : E σ q u i) (hi : L σ a b i)
    (hu : ¬ L σ a b u) (hx : L σ u a x) (hn : L σ b a x) : L σ a i x :=
  gp₃ (N.ej e' e.1).rot' hn.rot hi hx.rot (N.below e e'.1 hu).rot

private theorem end_cone {a b u i x : Plane} (e : E σ j a b) (e' : E σ q u i) (hi : L σ a b i)
    (hu : ¬ L σ a b u) (hxp : x ∈ p) (hx : L σ u a x) (hn : ¬ L σ a b x) :
    L σ u i x ∧ L σ a i x := by
  have hn := (N.tot (low_s (N.jl e.1)) (low_s (N.jl e.2.1)) (N.ps hxp) e.2.2.1
    (ne_p (N.jl e.1) hxp) (ne_p (N.jl e.2.1) hxp)).resolve_left hn
  have h := N.end_left e e' hi hu hx hn
  refine ⟨?_, h⟩
  refine (N.tot (N.qs e'.1) (N.qs e'.2.1) (N.ps hxp) e'.2.2.1 (ne_p (N.qr e'.1) hxp)
    (ne_p (N.qr e'.2.1) hxp)).resolve_right fun h' => ?_
  exact N.p_tri hxp (N.jl e.1) (N.qr e'.2.1) (N.qr e'.1) h'.rot' hx.rot' h.rot'

private theorem end_q {a b u i y : Plane} (e : E σ j a b) (e' : E σ q u i) (hi : L σ a b i)
    (hu : ¬ L σ a b u) (hy : y ∈ q) (hyu : y ≠ u) (hn : ¬ L σ a b y) : L σ a u y := by
  refine (N.tot (low_s (N.jl e.1)) (N.qs e'.1) (N.qs hy) (N.jne e.1 e'.1) (N.jne e.1 hy)
    hyu.symm).resolve_right fun h => ?_
  exact N.no_between e' (N.jl e.1) (N.jq e.1) hy h (N.end_left e e' hi hu h (N.below e hy hn))

/-- At least five points of `p` are beyond `u a` or `b v`, where `u` and `v` are the points of `q`
next to those beyond `a b`. -/
private theorem four {a b u i k v : Plane} (e : E σ j a b) (e₁ : E σ q u i) (e₂ : E σ q k v)
    (huv : u ≠ v) (hi : L σ a b i) (hk : L σ a b k) (hu : ¬ L σ a b u) (hv : ¬ L σ a b v)
    {D : Finset Plane} (hD : D ⊆ p) (hD₁ : ∀ x ∈ p, L σ u a x → x ∈ D)
    (hD₂ : ∀ x ∈ p, L σ b v x → x ∈ D) : 5 ≤ D.card := by
  classical
  have hua := N.jne e.1 e₁.1
  have hub := N.jne e.2.1 e₁.1
  have hva := N.jne e.1 e₂.2.1
  have hvb := N.jne e.2.1 e₂.2.1
  have hab := e.2.2.1
  have fu := N.below e e₁.1 hu
  have fv := N.below e e₂.2.1 hv
  have c1 : L σ a u b := fu.rot
  have c2 : L σ a u v := N.end_q e e₁ hi hu e₂.2.1 huv.symm hv
  have c3 : L σ v b a := fv.rot'
  have c4 : L σ v b u := L.neg.mp (N.mirror.end_q e.neg e₂.neg (L.neg.mpr hk)
    (fun h => hv (L.neg.mp h)) e₁.1 huv fun h => hu (L.neg.mp h))
  have h := N.exchange (C := {u, a, b, v}) (D := D) (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [N.qr e₁.1, N.jl e.1, N.jl e.2.1, N.qr e₂.2.1]) ⟨u, by simp⟩ hD (by
      intro c hc
      simp only [mem_insert, mem_singleton] at hc
      have : (c = u ∨ c = a) ∨ (c = b ∨ c = v) := by tauto
      rcases this with h | h
      · refine ⟨u, a, h, by simp, by simp, hua.symm, ?_, hD₁⟩
        intro y hy h₁ h₂
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        exacts [absurd rfl h₁, absurd rfl h₂, c1, c2]
      · refine ⟨b, v, h, by simp, by simp, hvb, ?_, hD₂⟩
        intro y hy h₁ h₂
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        exacts [c4, c3, absurd rfl h₁, absurd rfl h₂])
  have h4 : ({u, a, b, v} : Finset Plane).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hvb] <;>
      simp [hua.symm, hub.symm, huv, hva, hab]
  omega

end Nest

end

section

variable {σ : ℝ}

open Classical in
/-- The points of `p` beyond `i k` and between the rays `y i` and `z k`. -/
private noncomputable def W (σ : ℝ) (p : Finset Plane) (y i z k : Plane) : Finset Plane :=
  p.filter fun x => L σ i k x ∧ L σ i y x ∧ L σ z k x

private theorem mem_W {p : Finset Plane} {y i z k x : Plane} :
    x ∈ W σ p y i z k ↔ x ∈ p ∧ L σ i k x ∧ L σ i y x ∧ L σ z k x := by
  classical simp [W]

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

private theorem W_two {z i k : Plane} (e : E σ q i k) (hz : z ∈ j) : (W σ p z i z k).card ≤ 2 :=
  N.sector e (N.jl hz) (N.jq hz) (fun _ hx => (mem_W.mp hx).1) fun _ hx => (mem_W.mp hx).2

private theorem W_one {a b i k : Plane} (e : E σ j a b) (e' : E σ q i k) (hi : L σ a b i)
    (hk : L σ a b k) : (W σ p a i b k).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨x0, x1, x2, x3⟩ := mem_W.mp hx
  obtain ⟨y0, y1, y2, y3⟩ := mem_W.mp hy
  exact N.strip_one e e' hi hk x0 x1 x2 x3 y0 y1 y2 y3

private theorem two_seen {a b u k v : Plane} (e : E σ j a b) (e₁ : E σ q u k) (e₂ : E σ q k v)
    (hk : L σ a b k) (hu : ¬ L σ a b u) (hv : ¬ L σ a b v)
    (only : ∀ y ∈ q, L σ a b y → y = k) : False := by
  classical
  have hin : ∀ x ∈ p, L σ a b x → x ∈ W σ p a u a k ∪ W σ p b k b v := by
    intro x hxp hx
    obtain ⟨i', k', e', x1, x2, x3, hv'⟩ := N.beyond e (Or.inl rfl) hxp hx
    have hc : i' = k ∨ k' = k := hv'.imp (only _ e'.1) (only _ e'.2.1)
    rcases hc with rfl | rfl
    swap
    · obtain rfl := e'.prev_unique e₁
      exact mem_union_left _ (mem_W.mpr ⟨hxp, x1, x2, x3⟩)
    obtain ⟨i'', k'', e'', y1, y2, y3, hv''⟩ := N.beyond e (Or.inr rfl) hxp hx
    have hc : i'' = i' ∨ k'' = i' := hv''.imp (only _ e''.1) (only _ e''.2.1)
    rcases hc with rfl | rfl
    · obtain rfl := e''.next_unique e₂
      exact mem_union_right _ (mem_W.mpr ⟨hxp, y1, y2, y3⟩)
    · have := N.left_mono' e'' (N.jl e.1) (N.jq e.1) (N.jl e.2.1) (N.jq e.2.1) hk y1 y3
      exact (this.asymm x2).elim
  have h := N.four e e₁ e₂ (N.q_ne2 e₁ e₂) hk hk hu hv (D := W σ p a u a k ∪ W σ p b k b v)
    (union_subset (fun _ hx => (mem_W.mp hx).1) fun _ hx => (mem_W.mp hx).1) (fun x hxp hx => by
      by_cases h : L σ a b x
      · exact hin x hxp h
      · obtain ⟨h1, h2⟩ := N.end_cone e e₁ hk hu hxp hx h
        exact mem_union_left _ (mem_W.mpr ⟨hxp, h1, hx, h2⟩)) (fun x hxp hx => by
      by_cases h : L σ a b x
      · exact hin x hxp h
      · obtain ⟨h1, h2⟩ := N.mirror.end_cone e.neg e₂.neg (L.neg.mpr hk)
          (fun h => hv (L.neg.mp h)) hxp (L.neg.mpr hx) (fun h' => h (L.neg.mp h'))
        exact mem_union_right _ (mem_W.mpr ⟨hxp, L.neg.mp h1, L.neg.mp h2, hx⟩))
  have h1 := N.W_two e₁ e.1
  have h2 := N.W_two e₂ e.2.1
  have := card_union_le (W σ p a u a k) (W σ p b k b v)
  omega

private theorem strip_ex {a b h i k l : Plane} (e : E σ j a b) (e₁ : E σ q h i) (e₂ : E σ q i k)
    (e₃ : E σ q k l) (hi : L σ a b i) (hk : L σ a b k) (hh : ¬ L σ a b h) (hl : ¬ L σ a b l)
    (only : ∀ y ∈ q, L σ a b y → y = i ∨ y = k) : (W σ p a i b k).Nonempty := by
  classical
  let D := W σ p a h a i ∪ W σ p b k b l ∪ W σ p a i b k
  have hhk := N.q_ne2 e₁ e₂
  have hik := e₂.2.2.1
  have hin : ∀ x ∈ p, L σ a b x → x ∈ D := by
    intro x hxp hx
    have S1 : L σ h i x ∧ L σ h a x ∧ L σ a i x → x ∈ D := fun h =>
      mem_union_left _ (mem_union_left _ (mem_W.mpr ⟨hxp, h⟩))
    have S2 : L σ i k x ∧ L σ i a x ∧ L σ b k x → x ∈ D := fun h =>
      mem_union_right _ (mem_W.mpr ⟨hxp, h⟩)
    have S3 : L σ k l x ∧ L σ k b x ∧ L σ b l x → x ∈ D := fun h =>
      mem_union_left _ (mem_union_right _ (mem_W.mpr ⟨hxp, h⟩))
    have loc {z : Plane} (hz : z = a ∨ z = b) : (L σ h i x ∧ L σ h z x ∧ L σ z i x) ∨
        (L σ i k x ∧ L σ i z x ∧ L σ z k x) ∨ (L σ k l x ∧ L σ k z x ∧ L σ z l x) := by
      obtain ⟨i', k', e', x1, x2, x3, hv⟩ := N.beyond e hz hxp hx
      rcases hv with hv | hv
      · rcases only _ e'.1 hv with rfl | rfl
        · obtain rfl := e'.next_unique e₂
          exact Or.inr (Or.inl ⟨x1, x2, x3⟩)
        · obtain rfl := e'.next_unique e₃
          exact Or.inr (Or.inr ⟨x1, x2, x3⟩)
      · rcases only _ e'.2.1 hv with rfl | rfl
        · obtain rfl := e'.prev_unique e₁
          exact Or.inl ⟨x1, x2, x3⟩
        · obtain rfl := e'.prev_unique e₂
          exact Or.inr (Or.inl ⟨x1, x2, x3⟩)
    have la := N.jl e.1
    have qa := N.jq e.1
    have lb := N.jl e.2.1
    have qb := N.jq e.2.1
    rcases loc (Or.inl rfl) with h1 | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
    · exact S1 h1
    · rcases loc (Or.inr rfl) with ⟨y1, y2, y3⟩ | ⟨y1, y2, y3⟩ | h3
      · exact ((N.left_mono' e₁ la qa lb qb hi y1 y3).asymm x2).elim
      · exact S2 ⟨x1, x2, y3⟩
      · exact S3 h3
    · rcases loc (Or.inr rfl) with ⟨y1, y2, y3⟩ | ⟨y1, y2, y3⟩ | h3
      · have g1 : L σ a x i := gp₂ hx (N.ej e₂ e.1).rot' x2.rot hi hk
        have g2 : L σ i x a := gp₁ y1.rot hi.rot' y3.rot (N.ej e₁ e.1) (N.ej e₁ e.2.1)
        exact (g1.asymm g2.rot).elim
      · exact ((N.left_mono' e₂ la qa lb qb hk y1 y3).asymm x2).elim
      · exact S3 h3
  have h5 := N.four e e₁ e₃ (N.q_ne3 e₁ e₂ e₃) hi hk hh hl (D := D)
    (union_subset (union_subset (fun _ hx => (mem_W.mp hx).1) fun _ hx => (mem_W.mp hx).1)
      fun _ hx => (mem_W.mp hx).1) (fun x hxp hx => by
      by_cases h : L σ a b x
      · exact hin x hxp h
      · obtain ⟨h1, h2⟩ := N.end_cone e e₁ hi hh hxp hx h
        exact mem_union_left _ (mem_union_left _ (mem_W.mpr ⟨hxp, h1, hx, h2⟩))) (fun x hxp hx => by
      by_cases h : L σ a b x
      · exact hin x hxp h
      · obtain ⟨h1, h2⟩ := N.mirror.end_cone e.neg e₃.neg (L.neg.mpr hk)
          (fun h => hl (L.neg.mp h)) hxp (L.neg.mpr hx) (fun h' => h (L.neg.mp h'))
        exact mem_union_left _ (mem_union_right _
          (mem_W.mpr ⟨hxp, L.neg.mp h1, L.neg.mp h2, hx⟩)))
  have h1 := N.W_two e₁ e.1
  have h2 := N.W_two e₃ e.2.1
  have h3 := card_union_le (W σ p a h a i ∪ W σ p b k b l) (W σ p a i b k)
  have h4 := card_union_le (W σ p a h a i) (W σ p b k b l)
  refine card_pos.mp ?_
  simp only [D] at h5
  omega

/-- The points of `q` beyond an edge of `j`: two or three consecutive ones. -/
private theorem seen {a b : Plane} (e : E σ j a b) : ∃ h i k l, E σ q h i ∧ E σ q i k ∧ E σ q k l ∧
    L σ a b i ∧ L σ a b k ∧ ¬ L σ a b l ∧ ∀ y ∈ q, L σ a b y → y = h ∨ y = i ∨ y = k := by
  obtain ⟨h, i, k, l, e₁, e₂, e₃, hk, hl, hh, only⟩ := N.run e
  refine ⟨h, i, k, l, e₁, e₂, e₃, ?_, hk, hl, only⟩
  by_contra hi
  refine N.two_seen e e₂ e₃ hk hi hl fun y hy hv => ?_
  rcases only y hy hv with rfl | rfl | rfl
  exacts [absurd (hh hv) hi, absurd hv hi, rfl]

/-- A deep point below `a b` never sees both the first and the last point beyond `a b`. -/
private theorem first {a b h i k l w : Plane} (e : E σ j a b) (e₁ : E σ q h i) (e₂ : E σ q i k)
    (e₃ : E σ q k l) (hi : L σ a b i) (hk : L σ a b k) (hl : ¬ L σ a b l)
    (only : ∀ y ∈ q, L σ a b y → y = h ∨ y = i ∨ y = k) (hw : w ∈ low s p) (hwq : w ∉ q)
    (h2 : L σ w b k) : (L σ a b h → ¬ L σ a w h) ∧ (¬ L σ a b h → ¬ L σ a w i) := by
  refine ⟨fun hh h1 => N.tri_none e e₁ e₂ (N.q_ne2 e₁ e₂) hh hi hk hw hwq h1 h2, fun hh h1 => ?_⟩
  obtain ⟨x, hx⟩ := N.strip_ex e e₁ e₂ e₃ hi hk hh hl fun y hy hv => by
    rcases only y hy hv with rfl | h | h
    exacts [absurd hv hh, Or.inl h, Or.inr h]
  obtain ⟨x0, x1, x2, x3⟩ := mem_W.mp hx
  exact N.strip_empty e e₂ hi hk hw hwq h1 h2 x0 x1 x2 x3

end Nest

end

section

variable {σ : ℝ}

open Classical in
/-- Points beyond `i k` and left of the ray `z i`. -/
private noncomputable def A (σ : ℝ) (p : Finset Plane) (z i k : Plane) : Finset Plane :=
  (V σ p i k).filter (L σ z i)

open Classical in
/-- Points beyond `i k` and right of the ray `z k`. -/
private noncomputable def R (σ : ℝ) (p : Finset Plane) (z i k : Plane) : Finset Plane :=
  (V σ p i k).filter (L σ k z)

open Classical in
/-- Number of points beyond `i k` but not beyond `h i`. -/
private noncomputable def nu (σ : ℝ) (p : Finset Plane) (h i k : Plane) : ℕ :=
  (V σ p i k \ V σ p h i).card

private theorem mem_A {p : Finset Plane} {z i k x : Plane} :
    x ∈ A σ p z i k ↔ x ∈ p ∧ L σ i k x ∧ L σ z i x := by
  classical simp [A, mem_V, and_assoc]

private theorem mem_R {p : Finset Plane} {z i k x : Plane} :
    x ∈ R σ p z i k ↔ x ∈ p ∧ L σ i k x ∧ L σ k z x := by
  classical simp [R, mem_V, and_assoc]

open Classical in
/-- Points beyond both edges at the middle of three points, between the outer rays. -/
private noncomputable def M (σ : ℝ) (p : Finset Plane) (a h i k b : Plane) : Finset Plane :=
  (V σ p h i ∩ V σ p i k).filter fun x => L σ h a x ∧ L σ b k x

private theorem mem_M {p : Finset Plane} {a h i k b x : Plane} :
    x ∈ M σ p a h i k b ↔ x ∈ p ∧ L σ h i x ∧ L σ i k x ∧ L σ h a x ∧ L σ b k x := by
  classical
  simp only [M, mem_filter, mem_inter, mem_V]
  tauto

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

open Classical in
private theorem nu_inter {h i k : Plane} (e : E σ q i k) :
    (V σ p i k ∩ V σ p h i).card + nu σ p h i k = 3 := by
  rw [nu, card_inter_add_card_sdiff, N.card_V e]

private theorem nu_pos {h i k : Plane} (e₁ : E σ q h i) (e₂ : E σ q i k) : 1 ≤ nu σ p h i k := by
  classical
  have h1 := N.card_VV e₁ e₂ (N.q_ne2 e₁ e₂)
  have h2 := N.card_V e₁
  have h3 := card_union_of_disjoint (disjoint_sdiff (s := V σ p h i) (t := V σ p i k))
  rw [union_sdiff_self_eq_union] at h3
  unfold nu
  omega

open Classical in
private theorem nu_left {h i k : Plane} (e₁ : E σ q h i) (e₂ : E σ q i k) :
    (V σ p h i \ V σ p i k).card = nu σ p h i k := by
  have h1 := card_inter_add_card_sdiff (V σ p h i) (V σ p i k)
  have h2 := N.nu_inter (h := h) e₂
  rw [inter_comm, N.card_V e₁] at h1
  omega

private theorem split {i k z z' : Plane} (e : E σ q i k) (hz : z ∈ j) (hz' : z' ∈ j) :
    3 ≤ (A σ p z i k).card + (W σ p z i z' k).card + (R σ p z' i k).card := by
  classical
  rw [← N.card_V e]
  refine (card_le_card (t := A σ p z i k ∪ W σ p z i z' k ∪ R σ p z' i k) fun x hx => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  obtain ⟨hxp, hx⟩ := mem_V.mp hx
  simp only [mem_union, mem_A, mem_W, mem_R]
  rcases N.tot (low_s (N.jl hz)) (N.qs e.1) (N.ps hxp) (N.jne hz e.1) (ne_p (N.jl hz) hxp)
    (ne_p (N.qr e.1) hxp) with h | h
  · tauto
  rcases N.tot (low_s (N.jl hz')) (N.qs e.2.1) (N.ps hxp) (N.jne hz' e.2.1)
    (ne_p (N.jl hz') hxp) (ne_p (N.qr e.2.1) hxp) with h' | h' <;> tauto

private theorem comp {i k l z : Plane} (e₁ : E σ q i k) (e₂ : E σ q k l) (hz : z ∈ j) :
    (A σ p z k l).card + (R σ p z i k).card + nu σ p i k l ≤ 3 := by
  classical
  rw [← N.nu_inter (h := i) e₂]
  have hd : Disjoint (A σ p z k l) (R σ p z i k) := disjoint_left.mpr fun x h1 h2 =>
    (mem_A.mp h1).2.2.asymm (mem_R.mp h2).2.2
  rw [← card_union_of_disjoint hd]
  refine Nat.add_le_add_right (card_le_card fun x hx => ?_) _
  rw [mem_inter, mem_V, mem_V]
  have hn := N.q_ne2 e₁ e₂
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨x0, x1, x2⟩ := mem_A.mp hx
    exact ⟨⟨x0, x1⟩, x0, N.prev_of_left e₁ e₂ (N.jl hz) (N.jq hz) hn x1 x2⟩
  · obtain ⟨x0, x1, x2⟩ := mem_R.mp hx
    exact ⟨⟨x0, N.next_of_right e₁ e₂ (N.jl hz) (N.jq hz) hn x1 x2⟩, x0, x1⟩

private theorem A_mono {b c i k : Plane} (g : E σ j b c) (e : E σ q i k) (hi : L σ b c i) :
    (A σ p c i k).card ≤ (A σ p b i k).card := by
  refine card_le_card fun x hx => ?_
  obtain ⟨x0, x1, x2⟩ := mem_A.mp hx
  exact mem_A.mpr ⟨x0, x1, N.left_mono e (N.jl g.1) (N.jq g.1) (N.jl g.2.1) (N.jq g.2.1) hi x1 x2⟩

/-- The counting step when `b c` has one new point `k` of `q` beyond it. -/
private theorem step_one {b c i k l : Plane} (g : E σ j b c) (e₁ : E σ q i k) (e₂ : E σ q k l)
    (hi : L σ b c i) (hk : L σ b c k) :
    nu σ p i k l + (A σ p c k l).card ≤ 1 + (A σ p b i k).card := by
  have h1 := N.split e₁ g.1 g.2.1
  have h2 := N.W_one g e₁ hi hk
  have h3 := N.comp e₁ e₂ g.2.1
  omega

private theorem tri_A {a b i k l : Plane} (e : E σ j a b) (e₁ : E σ q i k) (e₂ : E σ q k l)
    (hi : L σ a b i) (hk : L σ a b k) (hl : L σ a b l) {x : Plane} (hx : x ∈ V σ p i k)
    (hn : x ∉ V σ p k l) : L σ a i x := by
  obtain ⟨x0, x1⟩ := mem_V.mp hx
  refine N.tri_left e e₁ e₂ (N.q_ne2 e₁ e₂) hi hk hl x0 x1 ?_
  exact (N.tot (N.qs e₂.1) (N.qs e₂.2.1) (N.ps x0) e₂.2.2.1 (ne_p (N.qr e₂.1) x0)
    (ne_p (N.qr e₂.2.1) x0)).resolve_left fun h => hn (mem_V.mpr ⟨x0, h⟩)

private theorem tri_R {a b i k l : Plane} (e : E σ j a b) (e₁ : E σ q i k) (e₂ : E σ q k l)
    (hi : L σ a b i) (hk : L σ a b k) (hl : L σ a b l) {x : Plane} (hx : x ∈ V σ p k l)
    (hn : x ∉ V σ p i k) : L σ l b x := by
  obtain ⟨x0, x1⟩ := mem_V.mp hx
  refine N.tri_right e e₁ e₂ (N.q_ne2 e₁ e₂) hi hk hl x0 x1 ?_
  exact (N.tot (N.qs e₁.1) (N.qs e₁.2.1) (N.ps x0) e₁.2.2.1 (ne_p (N.qr e₁.1) x0)
    (ne_p (N.qr e₁.2.1) x0)).resolve_left fun h => hn (mem_V.mpr ⟨x0, h⟩)

/-- The counting step when `b c` has two new points `k, l` of `q` beyond it. -/
private theorem step_two {b c i k l m : Plane} (g : E σ j b c) (e₁ : E σ q i k) (e₂ : E σ q k l)
    (e₃ : E σ q l m) (hi : L σ b c i) (hk : L σ b c k) (hl : L σ b c l) :
    nu σ p i k l + nu σ p k l m + (A σ p c l m).card ≤ 2 + (A σ p b i k).card := by
  classical
  have h1 : nu σ p i k l ≤ (A σ p b i k).card := by
    rw [← N.nu_left e₁ e₂]
    refine card_le_card fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    exact mem_A.mpr ⟨(mem_V.mp h1).1, (mem_V.mp h1).2, N.tri_A g e₁ e₂ hi hk hl h1 h2⟩
  have h2 : nu σ p i k l ≤ (R σ p c k l).card := by
    refine card_le_card fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    exact mem_R.mpr ⟨(mem_V.mp h1).1, (mem_V.mp h1).2, N.tri_R g e₁ e₂ hi hk hl h1 h2⟩
  have h3 := N.comp e₂ e₃ g.2.1
  have h4 := N.nu_pos e₁ e₂
  omega

private theorem M_two {a h i k b : Plane} (e₁ : E σ q h i) (e₂ : E σ q i k) :
    (M σ p a h i k b).card ≤ 2 := by
  classical
  have h1 := N.nu_inter (h := h) e₂
  have h2 := N.nu_pos e₁ e₂
  have h3 : (M σ p a h i k b).card ≤ (V σ p h i ∩ V σ p i k).card := card_filter_le _ _
  rw [inter_comm] at h3
  omega

end Nest

end

section

variable {σ : ℝ} {a b c v w P Q T x i : Plane}

/-- `P` in `q` is beyond `a b` but not beyond any other line from `a` to a deep point. -/
private def Lo (σ : ℝ) (s p q : Finset Plane) (a b P : Plane) : Prop :=
  P ∈ q ∧ L σ a b P ∧ ∀ w ∈ low s p, w ∉ q → w ≠ a → w ≠ b → L σ w a P

private theorem turn3 {j : Finset Plane} (f : E σ j a b) (g : E σ j b c) (hac : a ≠ c)
    : L σ b a c :=
  f.2.2.2 c g.2.1 hac.symm g.2.2.1.symm

private theorem far_outer (jc : L σ b a c) (pv : L σ a b P) (pc : L σ c a P) (qv : L σ b c Q)
    (qa : L σ c a Q) : L σ a P Q := by
  have g1 : L σ a Q b := L.tri qv.rot jc.rot qa.rot
  exact gp₃ pc.rot g1 pv qa.rot jc.rot

private theorem far_av (jc : L σ b a c) (qv : L σ b c Q) (qa : L σ c a Q) (v1 : L σ a c v)
    (v2 : L σ b a v) : L σ v a Q := by
  have g1 : L σ a Q b := L.tri qv.rot jc.rot qa.rot
  exact (gp₁ qa.rot v2.rot g1 v1 jc.rot).rot'

private theorem mid_b (v1 : L σ a c v) (v2 : L σ b a v) (v3 : L σ c b v) (c1 : L σ v a w)
    (c2 : L σ c w v) : L σ v w b :=
  gp₄ c1 v3.rot' c2.rot' v2.rot' v1.rot'

private theorem far_vw (pv : L σ a b P) (pvv : L σ v a P) (v1 : L σ a c v) (v2 : L σ b a v)
    (v3 : L σ c b v) (c1 : L σ v a w) (c2 : L σ c w v) : L σ w v P := by
  have g1 : L σ b P v := L.tri pvv.rot v2 pv.rot
  exact (gp₄ g1.rot' c1 pvv (mid_b v1 v2 v3 c1 c2) v2.rot').rot'

private theorem ref_av (pv : L σ a b P) (x2 : L σ P b x) (x4 : L σ a P x) (v2 : L σ b a v)
    (pvv : L σ v a P) : ¬ L σ a v x := by
  intro x5
  have g1 : L σ a x b := gp₄ x4 v2.rot x5 pv pvv.rot
  have g2 : L σ a b x := L.tri x2 x4 pv
  exact g1.asymm g2.rot'

private theorem ref_vc (jc : L σ b a c) (pv : L σ a b P) (pc : L σ c a P) (x1 : L σ P T x)
    (x2 : L σ P b x) (x4 : L σ a P x) (ea : L σ T P a) (ec : L σ T P c) (v1 : L σ a c v)
    (v3 : L σ c b v) : ¬ L σ v c x := by
  intro x5
  have g1 : L σ a b x := L.tri x2 x4 pv
  have g2 : L σ a x c := gp₄ g1 pc.rot x4 jc.rot pv
  have g3 : L σ P x c := gp₃ x4.rot ec.rot x1 pc.rot' ea.rot
  have g4 : L σ b P c := L.tri pc.rot jc pv.rot
  have g5 : L σ b x c := L.tri g3 g4 x2.rot
  have g6 : L σ c a b := gp₃ g2.rot' v3 v1.rot g5.rot' x5.rot
  exact g6.asymm jc.rot

private theorem ref_outer (jc : L σ b a c) (pv : L σ a b P) (pc : L σ c a P) (x1 : L σ P T x)
    (x2 : L σ P b x) (x4 : L σ a P x) (ea : L σ T P a) (ec : L σ T P c) (qv : L σ b c Q)
    (qa : L σ c a Q) : ¬ L σ c Q x := by
  intro x5
  have g1 : L σ P x c := gp₃ x4.rot ec.rot x1 pc.rot' ea.rot
  have g2 : L σ b P c := L.tri pc.rot jc pv.rot
  have g3 : L σ b x c := L.tri g1 g2 x2.rot
  have g4 : L σ a b x := L.tri x2 x4 pv
  have g5 : L σ a x c := gp₄ g4 pc.rot x4 jc.rot pv
  have g6 : L σ c a b := gp₁ qa g3.rot' g5.rot' qv.rot x5
  exact g6.asymm jc.rot

private theorem ref_vw (pv : L σ a b P) (x1 : L σ P T x) (x2 : L σ P b x) (x4 : L σ a P x)
    (ea : L σ T P a) (ev : L σ T P v) (pvv : L σ v a P) (v1 : L σ a c v) (v2 : L σ b a v)
    (v3 : L σ c b v) (c1 : L σ v a w) (c2 : L σ c w v) : ¬ L σ v w x := by
  intro x5
  have g1 : L σ P x v := gp₃ x4.rot ev.rot x1 pvv.rot' ea.rot
  have g2 : L σ b P v := L.tri pvv.rot v2 pv.rot
  have g3 : L σ b x v := L.tri g1 g2 x2.rot
  have g4 : L σ a b x := L.tri x2 x4 pv
  have g5 : L σ a x v := gp₄ g4 pvv.rot x4 v2.rot pv
  have g7 : L σ v a b := gp₁ c1 g3.rot' g5.rot' (mid_b v1 v2 v3 c1 c2) x5
  exact g7.asymm v2.rot

private theorem W_neg {p : Finset Plane} {y i z k : Plane} : W (-σ) p y i z k = W σ p z k y i := by
  ext x
  simp only [mem_W, L.neg]
  tauto

/-- One side of the chain below the vertex `b`: `P` is the end of the chain, `G` consists of the
points of `q` beyond `a b` up to `P`, and `D` contains the points of `p` cut off on this side. -/
private structure Arm (σ : ℝ) (s p q : Finset Plane) (a b k l P : Plane) (G D : Finset Plane)
    : Prop where
  lo : Lo σ s p q a b P
  mem : P ∈ G
  low : ∀ g ∈ G, Lo σ s p q a b g ∧ (g = P ∨ L σ a P g)
  loc : ∀ x ∈ p, ∀ i' k', E σ q i' k' → L σ i' k' x → L σ i' b x → L σ b k' x →
    (L σ a b i' ∧ i' ∉ G ∨ L σ a b k' ∧ k' ∉ G) → x ∈ D ∨ x ∈ W σ p b k b l ∨
      ∃ T, E σ q P T ∧ L σ P T x ∧ L σ P b x ∧ L σ a P x

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

/-- Suppose that `b` is beyond `y z`, but the points of `G` and `G'`, the points of `p` in the
sectors next to `P` and `Q`, and the points of `q` beyond neither `a b` nor `b c` are not. Then
every point of `p` beyond `y z` is in `D`, in `D'` or in the sector over `k l` seen from `b`. -/
private theorem cut {k l y z : Plane} {G G' D D' : Finset Plane} (f : E σ j a b)
    (m : Arm σ s p q a b k l P G D) (m' : Arm (-σ) s p q c b l k Q G' D')
    (yb : L σ y z b) (vis : ∀ i ∈ q, L σ y z i → L σ a b i ∨ L σ b c i)
    (lG : ∀ g ∈ G, ¬ L σ y z g) (rG : ∀ g ∈ G', ¬ L σ y z g)
    (lx : ∀ x ∈ p, ∀ T, E σ q P T → L σ P T x → L σ P b x → L σ a P x → ¬ L σ y z x)
    (rx : ∀ x ∈ p, ∀ T, E (-σ) q Q T → L (-σ) Q T x → L (-σ) Q b x → L (-σ) c Q x →
      ¬ L σ y z x) {x : Plane} (hxp : x ∈ p) (hx : L σ y z x) :
    x ∈ D ∨ x ∈ W σ p b k b l ∨ x ∈ D' := by
  obtain ⟨i', k', e', x1, x2, x3⟩ := N.radial (N.jl f.2.1) (N.jq f.2.1) hxp
  have hL : (L σ a b i' ∧ i' ∉ G ∨ L σ a b k' ∧ k' ∉ G) →
      x ∈ D ∨ x ∈ W σ p b k b l ∨ x ∈ D' := fun h => by
    rcases m.loc x hxp i' k' e' x1 x2 x3 h with h | h | ⟨T, h1, h2, h3, h4⟩
    exacts [Or.inl h, Or.inr (Or.inl h), (lx x hxp T h1 h2 h3 h4 hx).elim]
  have hR : (L σ b c i' ∧ i' ∉ G' ∨ L σ b c k' ∧ k' ∉ G') →
      x ∈ D ∨ x ∈ W σ p b k b l ∨ x ∈ D' := fun h => by
    rcases m'.loc x hxp k' i' e'.neg (L.neg.mpr x1) (L.neg.mpr x3) (L.neg.mpr x2)
      (h.symm.imp (fun h => ⟨L.neg.mpr h.1, h.2⟩) fun h => ⟨L.neg.mpr h.1, h.2⟩) with
      h | h | ⟨T, h1, h2, h3, h4⟩
    · exact Or.inr (Or.inr h)
    · rw [W_neg] at h
      exact Or.inr (Or.inl h)
    · exact (rx x hxp T h1 h2 h3 h4 hx).elim
  rcases sector_on (N.ej e' f.2.1) x1 x2 x3 (le_of_lt yb) hx with h | h
  · rcases vis i' e'.1 h with h' | h'
    · exact hL (Or.inl ⟨h', fun hg => lG _ hg h⟩)
    · exact hR (Or.inl ⟨h', fun hg => rG _ hg h⟩)
  · rcases vis k' e'.2.1 h with h' | h'
    · exact hL (Or.inr ⟨h', fun hg => lG _ hg h⟩)
    · exact hR (Or.inr ⟨h', fun hg => rG _ hg h⟩)

private theorem vis_of {y z : Plane} (f : E σ j a b) (g : E σ j b c)
    (h : ∀ i ∈ q, L σ y z i → L σ b a i → L σ c b i → L σ a c i) (i : Plane) (hi : i ∈ q)
    (hyz : L σ y z i) : L σ a b i ∨ L σ b c i := by
  by_contra! hn
  have h1 := N.below f hi hn.1
  have h2 := N.below g hi hn.2
  exact N.q_tri hi (N.jl f.1) (N.jl g.2.1) (N.jl f.2.1) (N.jne f.1 hi).symm (N.jne g.2.1 hi).symm
    (N.jne f.2.1 hi).symm h2.rot' h1.rot' (h i hi hyz h1 h2).rot'

private theorem cut_outer {k l : Plane} {G G' D D' : Finset Plane} (f : E σ j a b) (g : E σ j b c)
    (hac : a ≠ c) (m : Arm σ s p q a b k l P G D) (m' : Arm (-σ) s p q c b l k Q G' D')
    {x : Plane} (hxp : x ∈ p) (hx : L σ P a x) : x ∈ D ∨ x ∈ W σ p b k b l ∨ x ∈ D' := by
  have jc := turn3 f g hac
  have hcb := g.2.2.1.symm
  have pv := m.lo.2.1
  have pc := m.lo.2.2 c (N.jl g.2.1) (N.jq g.2.1) hac.symm hcb
  refine N.cut f m m' pv.rot' (N.vis_of f g fun i hi h1 h2 h3 => ?_) (fun g hg h => ?_)
    (fun g hg h => ?_) (fun x _ T _ _ _ h h' => h.asymm h') (fun x hx' T e x1 x2 x4 h => ?_) hxp hx
  · exact gp₃ jc.rot h1.rot pc.rot h2.rot pv
  · rcases (m.low g hg).2 with rfl | h'
    · exact h.rot'.ne₁ rfl
    · exact h.asymm h'
  · have hg := (m'.low g hg).1
    have := far_outer jc pv pc (L.neg.mp hg.2.1)
      (L.neg.mp (hg.2.2 a (N.jl f.1) (N.jq f.1) hac f.2.2.1))
    exact h.asymm this
  · have hQ := m'.lo
    refine ref_outer (σ := -σ) (a := c) (c := a) (b := b) (Q := P) (L.neg.mpr jc.rot')
      hQ.2.1 (hQ.2.2 a (N.jl f.1) (N.jq f.1) hac f.2.2.1) x1 x2 x4 (N.mirror.ej e g.2.1)
      (N.mirror.ej e f.1) (L.neg.mpr pv) (L.neg.mpr pc) (L.neg.mpr h)

private theorem cut_av {k l : Plane} {G G' D D' : Finset Plane} (f : E σ j a b) (g : E σ j b c)
    (hac : a ≠ c) (m : Arm σ s p q a b k l P G D) (m' : Arm (-σ) s p q c b l k Q G' D')
    (hv : v ∈ low s p) (hvq : v ∉ q) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (v1 : L σ a c v) {x : Plane} (hxp : x ∈ p) (hx : L σ a v x) :
    x ∈ D ∨ x ∈ W σ p b k b l ∨ x ∈ D' := by
  have jc := turn3 f g hac
  have hcb := g.2.2.1.symm
  have v2 := N.edge_deep f hv hvq hva hvb
  have v3 := N.edge_deep g hv hvq hvb hvc
  have pv := m.lo.2.1
  have pc := m.lo.2.2 c (N.jl g.2.1) (N.jq g.2.1) hac.symm hcb
  have pvv := m.lo.2.2 v hv hvq hva hvb
  refine N.cut f m m' v2.rot (N.vis_of f g fun i hi h1 h2 h3 => ?_) (fun g hg h => ?_)
    (fun g hg h => ?_) (fun x _ T _ _ x2 x4 h => ref_av pv x2 x4 v2 pvv h)
    (fun x hx' T e x1 x2 x4 h => ?_) hxp hx
  · exact gp₁ v1 h2.rot jc.rot h1 v2.rot
  · exact h.asymm ((m.low g hg).1.2.2 v hv hvq hva hvb)
  · have hg := (m'.low g hg).1
    exact h.asymm (far_av jc (L.neg.mp hg.2.1)
      (L.neg.mp (hg.2.2 a (N.jl f.1) (N.jq f.1) hac f.2.2.1)) v1 v2)
  · have hQ := m'.lo
    exact ref_vc (σ := -σ) (a := c) (c := a) (b := b) (L.neg.mpr jc.rot')
      hQ.2.1 (hQ.2.2 a (N.jl f.1) (N.jq f.1) hac f.2.2.1) x1 x2 x4 (N.mirror.ej e g.2.1)
      (N.mirror.ej e f.1) (L.neg.mpr v1) (L.neg.mpr v2) (L.neg.mpr h)

private theorem cut_vw {k l : Plane} {G G' D D' : Finset Plane} (f : E σ j a b) (g : E σ j b c)
    (hac : a ≠ c) (m : Arm σ s p q a b k l P G D) (m' : Arm (-σ) s p q c b l k Q G' D')
    (hv : v ∈ low s p) (hvq : v ∉ q) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hw : w ∈ low s p) (hwq : w ∉ q) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c)
    (v1 : L σ a c v) (w1 : L σ a c w) (c1 : L σ v a w) (c2 : L σ c w v)
    {x : Plane} (hxp : x ∈ p) (hx : L σ v w x) : x ∈ D ∨ x ∈ W σ p b k b l ∨ x ∈ D' := by
  have jc := turn3 f g hac
  have v2 := N.edge_deep f hv hvq hva hvb
  have v3 := N.edge_deep g hv hvq hvb hvc
  have w2 := N.edge_deep f hw hwq hwa hwb
  have w3 := N.edge_deep g hw hwq hwb hwc
  have pv := m.lo.2.1
  have pvv := m.lo.2.2 v hv hvq hva hvb
  refine N.cut f m m' (mid_b v1 v2 v3 c1 c2) (N.vis_of f g fun i hi h1 h2 h3 => ?_)
    (fun g hg h => ?_) (fun g hg h => ?_)
    (fun x hx' T e x1 x2 x4 h => ?_) (fun x hx' T e x1 x2 x4 h => ?_) hxp hx
  · rcases N.tot (low_s (N.jl f.1)) (low_s (N.jl g.2.1)) (N.qs hi) hac (N.jne f.1 hi)
      (N.jne g.2.1 hi) with k0 | k0
    · exact k0
    · have g1 : L σ a i v := gp₁ k0.rot v2.rot h2.rot v1 jc.rot
      have g2 : L σ c v i := gp₂ v3 k0 v1.rot h3 jc.rot'
      have g3 : L σ v c a := gp₃ c2.rot' g1.rot' g2.rot c1 h1
      exact (g3.asymm v1.rot).elim
  · have hg := (m.low g hg).1
    exact h.asymm (far_vw hg.2.1 (hg.2.2 v hv hvq hva hvb) v1 v2 v3 c1 c2)
  · have hg := (m'.low g hg).1
    have := far_vw (σ := -σ) (a := c) (b := b) (c := a) (v := w) (w := v) hg.2.1
      (hg.2.2 w hw hwq hwc hwb) (L.neg.mpr w1) (L.neg.mpr w3) (L.neg.mpr w2)
      (L.neg.mpr c2) (L.neg.mpr c1)
    exact h.asymm (L.neg.mp this)
  · exact ref_vw pv x1 x2 x4 (N.ej e f.1) (N.edge_low e hv (fun h => hvq (h ▸ e.1))
      fun h => hvq (h ▸ e.2.1)) pvv v1 v2 v3 c1 c2 h
  · have hQ := m'.lo
    exact ref_vw (σ := -σ) (a := c) (b := b) (c := a) (v := w) (w := v) hQ.2.1 x1 x2 x4
      (N.mirror.ej e g.2.1) (N.mirror.edge_low e hw (fun h => hwq (h ▸ e.1))
      fun h => hwq (h ▸ e.2.1)) (hQ.2.2 w hw hwq hwc hwb) (L.neg.mpr w1) (L.neg.mpr w3)
      (L.neg.mpr w2) (L.neg.mpr c2) (L.neg.mpr c1) (L.neg.mpr h)

omit N in
private theorem chain_card {X : Finset Plane} (hP : P ∈ q) (hQ : Q ∈ q) (aP : a ≠ P) (aQ : a ≠ Q)
    (cP : c ≠ P) (cQ : c ≠ Q) (hac : a ≠ c) (hPQ : P ≠ Q) (hX : ∀ v ∈ X, v ∉ q ∧ v ≠ a ∧ v ≠ c) :
    (insert P (insert Q (insert a (insert c X)))).card = X.card + 4 := by
  have h1 : c ∉ X := fun h => (hX c h).2.2 rfl
  have h2 : a ∉ insert c X := by
    rw [mem_insert, not_or]
    exact ⟨hac, fun h => (hX a h).2.1 rfl⟩
  have hq {y : Plane} (hy : y ∈ q) (h : y ≠ a) (h' : y ≠ c) : y ∉ insert a (insert c X) := by
    rw [mem_insert, mem_insert, not_or, not_or]
    exact ⟨h, h', fun h => (hX y h).1 hy⟩
  have h4 : P ∉ insert Q (insert a (insert c X)) := by
    rw [mem_insert, not_or]
    exact ⟨hPQ, hq hP aP.symm cP.symm⟩
  rw [card_insert_of_notMem h4, card_insert_of_notMem (hq hQ aQ.symm cQ.symm),
    card_insert_of_notMem h2, card_insert_of_notMem h1]

/-- The chain `P, a, X, c, Q` cuts off more points than it has. -/
private theorem chain {k l : Plane} {G G' D D' X : Finset Plane} (f : E σ j a b) (g : E σ j b c)
    (hac : a ≠ c) (m : Arm σ s p q a b k l P G D) (m' : Arm (-σ) s p q c b l k Q G' D')
    (hPQ : P ≠ Q) (hX : ∀ v ∈ X, v ∈ low s p ∧ v ∉ q ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c)
    (hE : ∀ v ∈ X, ∃ y z, (v = y ∨ v = z) ∧ y ∈ insert a X ∧ z ∈ insert a X ∧ y ≠ z ∧
      (∀ u ∈ insert a (insert c X), u ≠ y → u ≠ z → L σ z y u) ∧ L σ z y P ∧ L σ z y Q ∧
      ∀ x ∈ p, L σ y z x → x ∈ D ∨ x ∈ W σ p b k b l ∨ x ∈ D') :
    X.card + 5 ≤ D.card + (W σ p b k b l).card + D'.card := by
  classical
  have jc := turn3 f g hac
  have hcb := g.2.2.1.symm
  have pl := m.lo
  have ql := m'.lo
  have pv := pl.2.1
  have pc := pl.2.2 c (N.jl g.2.1) (N.jq g.2.1) hac.symm hcb
  have qv := L.neg.mp ql.2.1
  have qa := L.neg.mp (ql.2.2 a (N.jl f.1) (N.jq f.1) hac f.2.2.1)
  have aP := N.jne f.1 pl.1
  have aQ := N.jne f.1 ql.1
  have cP := N.jne g.2.1 pl.1
  have cQ := N.jne g.2.1 ql.1
  have e1 : L σ a P Q := far_outer jc pv pc qv qa
  have e2 : L σ Q c P := (L.neg.mp (far_outer (σ := -σ) (a := c) (b := b) (c := a)
    (L.neg.mpr jc.rot') ql.2.1 (L.neg.mpr qa) (L.neg.mpr pv) (L.neg.mpr pc)))
  let U := (D ∪ W σ p b k b l ∪ D').filter (· ∈ p)
  have hU {x : Plane} (hx : x ∈ p) (h : x ∈ D ∨ x ∈ W σ p b k b l ∨ x ∈ D') : x ∈ U := by
    refine mem_filter.mpr ⟨?_, hx⟩
    rw [mem_union, mem_union, or_assoc]
    exact h
  let C := insert P (insert Q (insert a (insert c X)))
  have hC : C.card = X.card + 4 := chain_card pl.1 ql.1 aP aQ cP cQ hac hPQ
    fun v hv => ⟨(hX v hv).2.1, (hX v hv).2.2.1, (hX v hv).2.2.2.2⟩
  have hCl : C ⊆ low s p := by
    intro x hx
    simp only [C, mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    exacts [N.qr pl.1, N.qr ql.1, N.jl f.1, N.jl g.2.1, (hX x hx).1]
  have hCP : P ∈ C := mem_insert_self _ _
  have hCQ : Q ∈ C := mem_insert_of_mem (mem_insert_self _ _)
  have hCa : a ∈ C := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hCc : c ∈ C :=
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  have hCX {u : Plane} (hu : u ∈ X) : u ∈ C :=
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu)))
  have h := N.exchange (C := C) (D := U) hCl ⟨P, hCP⟩ (fun x hx => (mem_filter.mp hx).2) (by
    intro x hx
    simp only [C, mem_insert] at hx
    have : (x = P ∨ x = a) ∨ (x = c ∨ x = Q) ∨ x ∈ X := by
      rcases hx with h | h | h | h | h
      exacts [Or.inl (Or.inl h), Or.inr (Or.inl (Or.inr h)), Or.inl (Or.inr h),
        Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inr h)]
    rcases this with h | h | h
    · refine ⟨P, a, h, hCP, hCa, aP.symm, fun y hy h1 h2 => ?_,
        fun x hx h => hU hx (N.cut_outer f g hac m m' hx h)⟩
      simp only [C, mem_insert] at hy
      rcases hy with rfl | rfl | rfl | rfl | hy
      · exact absurd rfl h1
      · exact e1
      · exact absurd rfl h2
      · exact pc.rot
      · obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hX y hy
        exact (pl.2.2 y hy1 hy2 hy3 hy4).rot
    · refine ⟨c, Q, h, hCc, hCQ, cQ, fun y hy h1 h2 => ?_, fun x hx h => hU hx ?_⟩
      · simp only [C, mem_insert] at hy
        rcases hy with rfl | rfl | rfl | rfl | hy
        · exact e2
        · exact absurd rfl h2
        · exact qa.rot'
        · exact absurd rfl h1
        · obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hX y hy
          exact (L.neg.mp (ql.2.2 y hy1 hy2 hy5 hy4)).rot'
      · have m2 := m
        rw [← neg_neg σ] at m2
        have := N.mirror.cut_outer g.neg f.neg hac.symm m' m2 hx (L.neg.mpr h)
        rw [W_neg] at this
        rcases this with h | h | h
        exacts [Or.inr (Or.inr h), Or.inr (Or.inl h), Or.inl h]
    · obtain ⟨y, z, h1, hy, hz, h2, h3, h4, h5, h6⟩ := hE x h
      have hi {u : Plane} (hu : u ∈ insert a X) : u ∈ C := by
        rcases mem_insert.mp hu with rfl | hu
        · exact hCa
        · exact hCX hu
      refine ⟨y, z, h1, hi hy, hi hz, h2, fun u hu h7 h8 => ?_, fun x hx h => hU hx (h6 x hx h)⟩
      simp only [C, mem_insert] at hu
      rcases hu with rfl | rfl | hu
      · exact h4
      · exact h5
      · exact h3 u (by rw [mem_insert, mem_insert]; exact hu) h7 h8)
  have h7 : U.card ≤ D.card + (W σ p b k b l).card + D'.card :=
    (card_filter_le _ _).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  omega

end Nest

end

section

variable {σ : ℝ} {a b c d h i k l v w x z : Plane}

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

/-- The arm which stops at the last but one point of `q` beyond `a b`. -/
private theorem arm_two (f : E σ j a b) (e₁ : E σ q h i) (e₂ : E σ q i k) (e₃ : E σ q k l)
    (hi : L σ a b i) (only : ∀ y ∈ q, L σ a b y → y = h ∨ y = i ∨ y = k)
    (li : Lo σ s p q a b i) {G : Finset Plane} (hG : i ∈ G)
    (hG' : ∀ g ∈ G, g = i ∨ g = h ∧ Lo σ s p q a b h) (hh : L σ a b h → h ∈ G) :
    Arm σ s p q a b k l i G (W σ p a i b k) where
  lo := li
  mem := hG
  low := fun g hg => by
    rcases hG' g hg with rfl | ⟨rfl, h⟩
    · exact ⟨li, Or.inl rfl⟩
    · exact ⟨h, Or.inr (N.ej e₁ f.1).rot'⟩
  loc := fun x hxp i' k' e' x1 x2 x3 hv => by
    have key {y : Plane} (hy : y ∈ q) (h' : L σ a b y ∧ y ∉ G) : y = k := by
      rcases only y hy h'.1 with rfl | rfl | h2
      exacts [absurd (hh h'.1) h'.2, absurd hG h'.2, h2]
    rcases hv with hv | hv
    · obtain rfl := key e'.1 hv
      obtain rfl := e'.next_unique e₃
      exact Or.inr (Or.inl (mem_W.mpr ⟨hxp, x1, x2, x3⟩))
    · obtain rfl := key e'.2.1 hv
      obtain rfl := e'.prev_unique e₂
      rcases N.tot (low_s (N.jl f.1)) (N.qs e'.1) (N.ps hxp) (N.jne f.1 e'.1)
        (ne_p (N.jl f.1) hxp) (ne_p (N.qr e'.1) hxp) with h1 | h1
      · exact Or.inr (Or.inr ⟨_, e', x1, x2, h1⟩)
      · exact Or.inl (mem_W.mpr ⟨hxp, x1, h1, x3⟩)

/-- The arm which stops at the first of three points of `q` beyond `a b`. -/
private theorem arm_three (f : E σ j a b) (e₁ : E σ q h i) (e₂ : E σ q i k) (e₃ : E σ q k l)
    (hh : L σ a b h) (hi : L σ a b i) (hk : L σ a b k)
    (only : ∀ y ∈ q, L σ a b y → y = h ∨ y = i ∨ y = k) (lh : Lo σ s p q a b h) :
    Arm σ s p q a b k l h {h} (M σ p a h i k b) where
  lo := lh
  mem := mem_singleton_self h
  low := fun g hg => by
    rw [mem_singleton] at hg
    subst hg
    exact ⟨lh, Or.inl rfl⟩
  loc := fun x hxp i' k' e' x1 x2 x3 hv => by
    have key {y : Plane} (hy : y ∈ q) (h' : L σ a b y ∧ y ∉ ({h} : Finset Plane)) :
        y = i ∨ y = k := by
      rcases only y hy h'.1 with rfl | h2
      exacts [absurd (mem_singleton_self y) h'.2, h2]
    have b1 := N.ej e₁ f.2.1
    have b2 := N.ej e₂ f.2.1
    have c1 : L σ h i x → L σ h b x → L σ b i x →
        x ∈ M σ p a h i k b ∨ x ∈ W σ p b k b l ∨
          ∃ T, E σ q h T ∧ L σ h T x ∧ L σ h b x ∧ L σ a h x := fun x1 x2 x3 => by
      rcases N.tot (low_s (N.jl f.1)) (N.qs e₁.1) (N.ps hxp) (N.jne f.1 e₁.1)
        (ne_p (N.jl f.1) hxp) (ne_p (N.qr e₁.1) hxp) with h1 | h1
      · exact Or.inr (Or.inr ⟨i, e₁, x1, x2, h1⟩)
      have h2 : L σ i k x := by
        by_contra hn
        exact (N.tri_A f e₁ e₂ hh hi hk (mem_V.mpr ⟨hxp, x1⟩)
          fun h => hn (mem_V.mp h).2).asymm h1
      exact Or.inl (mem_M.mpr ⟨hxp, x1, h2, h1, L.tri h2 x3 b2.rot'⟩)
    have c2 : L σ i k x → L σ i b x → L σ b k x →
        x ∈ M σ p a h i k b ∨ x ∈ W σ p b k b l ∨
          ∃ T, E σ q h T ∧ L σ h T x ∧ L σ h b x ∧ L σ a h x := fun x1 x2 x3 => by
      have h2 : L σ h i x := by
        by_contra hn
        exact (N.tri_R f e₁ e₂ hh hi hk (mem_V.mpr ⟨hxp, x1⟩)
          fun h => hn (mem_V.mp h).2).asymm x3
      rcases N.tot (low_s (N.jl f.1)) (N.qs e₁.1) (N.ps hxp) (N.jne f.1 e₁.1)
        (ne_p (N.jl f.1) hxp) (ne_p (N.qr e₁.1) hxp) with h1 | h1
      · have g1 : L σ b x h := L.tri h2.rot b1.rot' x2.rot
        exact Or.inr (Or.inr ⟨i, e₁, h2, g1.rot', h1⟩)
      · exact Or.inl (mem_M.mpr ⟨hxp, h2, x1, h1, x3⟩)
    rcases hv with hv | hv
    · rcases key e'.1 hv with rfl | rfl
      · obtain rfl := e'.next_unique e₂
        exact c2 x1 x2 x3
      · obtain rfl := e'.next_unique e₃
        exact Or.inr (Or.inl (mem_W.mpr ⟨hxp, x1, x2, x3⟩))
    · rcases key e'.2.1 hv with rfl | rfl
      · obtain rfl := e'.prev_unique e₁
        exact c1 x1 x2 x3
      · obtain rfl := e'.prev_unique e₂
        exact c2 x1 x2 x3

/-- Orientations of a deep point `v` which sees the edge `i k` over `a b`. -/
private structure Sees (σ : ℝ) (s p q : Finset Plane) (a b i k v : Plane) : Prop where
  low : v ∈ low s p
  nq : v ∉ q
  va : v ≠ a
  vb : v ≠ b
  bav : L σ b a v
  avi : L σ a v i
  avk : L σ a v k
  vbk : L σ v b k
  vbi : L σ v b i
  kiv : L σ k i v

private theorem sees (f : E σ j a b) (e : E σ q i k) (hi : L σ a b i) (hk : L σ a b k)
    (hv : v ∈ low s p) (hvq : v ∉ q) (hva : v ≠ a) (hvb : v ≠ b) (h1 : L σ a v i)
    (h2 : L σ v b k) : Sees σ s p q a b i k v := by
  have va := N.edge_deep f hv hvq hva hvb
  exact ⟨hv, hvq, hva, hvb, va, h1, gp₁ va.rot (N.ej e f.1).rot' h1 hk hi, h2,
    (gp₂ (N.ej e f.2.1).rot' va hi.rot h2.rot hk.rot).rot',
    N.edge_low e hv (fun h => hvq (h ▸ e.1)) fun h => hvq (h ▸ e.2.1)⟩

private theorem pent (f : E σ j a b) (e : E σ q i k) (hk : L σ a b k)
    (V : Sees σ s p q a b i k v) : ({a, b, v, i, k} : Finset Plane) ⊆ low s p ∧
      ({a, b, v, i, k} : Finset Plane).card = 5 ∧
      InPosition ({a, b, v, i, k} : Finset Plane) := by
  classical
  have hab := f.2.2.1
  have hai := N.jne f.1 e.1
  have hak := N.jne f.1 e.2.1
  have hbi := N.jne f.2.1 e.1
  have hbk := N.jne f.2.1 e.2.1
  have hik := e.2.2.1
  have hva := V.va
  have hvb := V.vb
  have hvi : v ≠ i := fun h => V.nq (h ▸ e.1)
  have hvk : v ≠ k := fun h => V.nq (h ▸ e.2.1)
  have hSl : ({a, b, v, i, k} : Finset Plane) ⊆ low s p := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    exacts [N.jl f.1, N.jl f.2.1, V.low, N.qr e.1, N.qr e.2.1]
  refine ⟨hSl, ?_, N.position (fun y hy => low_in (hSl hy)) fun c hc _ => ?_⟩
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hik]
    all_goals simp only [mem_insert, mem_singleton, not_or]
    exacts [⟨hvi, hvk⟩, ⟨hvb.symm, hbi, hbk⟩, ⟨hab, hva.symm, hai, hak⟩]
  · have r1 := V.bav.rot
    have r2 := V.avi
    have r3 := V.avk
    have r4 := V.bav.rot'
    have r5 := V.vbi
    have r6 := V.vbk
    have s1 := N.ej e f.1
    have s2 := N.ej e f.2.1
    have s3 := V.kiv
    have hki := hik.symm
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · expose c v
    · expose v c
    · expose c b
    · expose k c
    · expose c i

private theorem hexagon (f : E σ j a b) (e : E σ q i k) (hk : L σ a b k)
    (X : Sees σ s p q a b i k x) (Z : Sees σ s p q a b i k z) (h1 : L σ a x z)
    (h2 : L σ b x z) : InPosition ({a, b, x, z, i, k} : Finset Plane) := by
  classical
  have hab := f.2.2.1
  have hik := e.2.2.1
  have hxa := X.va
  have hza := Z.va
  have hxb := X.vb
  have hzb := Z.vb
  have hxz : x ≠ z := h1.rot.ne₁
  refine N.position (fun y hy => low_in ?_) fun c hc _ => ?_
  · simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [N.jl f.1, N.jl f.2.1, X.low, Z.low, N.qr e.1, N.qr e.2.1]
  · have r1 := X.bav.rot
    have r2 := X.avi
    have r3 := X.avk
    have r4 := h2.rot
    have r5 := h1.rot
    have r6 : L σ x z i := gp₁ h2.rot X.avi.rot h1.rot X.vbi X.bav.rot'
    have r7 : L σ x z k := gp₁ h2.rot X.avk.rot h1.rot X.vbk X.bav.rot'
    have t1 := Z.bav.rot'
    have t2 := h2.rot'
    have t3 := Z.vbi
    have t4 := Z.vbk
    have s1 := N.ej e f.1
    have s2 := N.ej e f.2.1
    have s3 := X.kiv
    have s4 := Z.kiv
    have hki := hik.symm
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · expose c x
    · expose z c
    · expose c z
    · expose c b
    · expose k c
    · expose c i

/-- If every deep point sees the edge `i k` over `a b`, one of them is nearest to `a b`. -/
private theorem nearest (f : E σ j a b) (e : E σ q i k) (hi : L σ a b i) (hk : L σ a b k)
    (hd : d ∈ low s p ∧ d ∉ q ∧ d ≠ a ∧ d ≠ b)
    (h1 : ∀ w ∈ low s p, w ∉ q → w ≠ a → w ≠ b → L σ a w i)
    (h2 : ∀ w ∈ low s p, w ∉ q → w ≠ a → w ≠ b → L σ w b k) :
    ∃ v ∈ low s p, v ∉ q ∧ v ≠ a ∧ v ≠ b ∧ ∀ z ∈ low s p, z ∉ q → z ≠ a → z ≠ b → z ≠ v →
      L σ a z v ∧ L σ z b v := by
  classical
  let T := (low s p).filter fun z => z ∉ q ∧ z ≠ a ∧ z ≠ b
  have hT {z : Plane} : z ∈ T ↔ z ∈ low s p ∧ z ∉ q ∧ z ≠ a ∧ z ≠ b := mem_filter
  obtain ⟨v, hv, hmin⟩ := T.exists_min_image (fun z => σ * turn b a z) ⟨d, hT.mpr hd⟩
  obtain ⟨hvl, hvq, hva, hvb⟩ := hT.mp hv
  have V := N.sees f e hi hk hvl hvq hva hvb (h1 v hvl hvq hva hvb) (h2 v hvl hvq hva hvb)
  -- no deep point lies in the triangle `a, v, b`
  have hno {z : Plane} (hz : z ∈ T) (h3 : L σ a v z) (h4 : L σ v b z) : False := by
    have := hmin z hz
    have h5 : turn b a v = turn b a z + turn a v z + turn v b z := by unfold turn; ring
    unfold L at h3 h4
    rw [h5, mul_add, mul_add] at this
    linarith
  obtain ⟨hSl, hS5, hpos⟩ := N.pent f e hk V
  have hclean : Clean s ({a, b, v, i, k} : Finset Plane) := by
    refine ⟨fun y hy => low_s (hSl hy), hpos, fun y hy hm => ?_⟩
    have hsub : (({a, b, v, i, k} : Finset Plane) : Set Plane) ⊆ convexHull ℝ (p : Set Plane) :=
      fun y hy => inside_sub (low_in (hSl hy))
    by_cases hyp : y ∈ p
    · exact N.pc.forced hsub hyp hm
    have hyl : y ∈ low s p := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hy, convexHull_min hsub (convex_convexHull ℝ _) hm⟩, hyp⟩
    by_cases hyq : y ∈ q
    · exact N.qc.forced ((coe_subset.mpr hSl).trans N.qcov) hyq hm
    by_contra hyS
    simp only [mem_insert, mem_singleton, not_or] at hyS
    obtain ⟨n1, n2, n3, n4, n5⟩ := hyS
    refine hno (hT.mpr ⟨hyl, hyq, n1, n2⟩) ?_ ?_
    · refine (N.tot (low_s (N.jl f.1)) (low_s hvl) hy hva.symm (Ne.symm n1)
        (Ne.symm n3)).resolve_right fun h => ?_
      refine not_mem_hull N.sgn (c := a) (d := v) (fun u hu => ?_) h hm
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr V.bav.rot), Or.inr (Or.inl rfl), Or.inr (Or.inr V.avi),
        Or.inr (Or.inr V.avk)]
    · refine (N.tot (low_s hvl) (low_s (N.jl f.2.1)) hy hvb (Ne.symm n3)
        (Ne.symm n2)).resolve_right fun h => ?_
      refine not_mem_hull N.sgn (c := v) (d := b) (fun u hu => ?_) h hm
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inr (Or.inr V.bav.rot'), Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr V.vbi),
        Or.inr (Or.inr V.vbk)]
  refine ⟨v, hvl, hvq, hva, hvb, fun z hzl hzq hza hzb hzv => ?_⟩
  have Z := N.sees f e hi hk hzl hzq hza hzb (h1 z hzl hzq hza hzb) (h2 z hzl hzq hza hzb)
  have hzS : z ∉ ({a, b, v, i, k} : Finset Plane) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hza, hzb, hzv, fun h => hzq (h ▸ e.1), fun h => hzq (h ▸ e.2.1)⟩
  have hext := N.no_extend hclean hS5 (low_s hzl) hzS
  rcases N.tot (low_s (N.jl f.1)) (low_s hzl) (low_s hvl) hza.symm hva.symm hzv with z3 | z3
  · refine ⟨z3, (N.tot (low_s hzl) (low_s (N.jl f.2.1)) (low_s hvl) hzb hzv
      hvb.symm).resolve_right fun z4 => hext ?_⟩
    have := N.hexagon f e hk Z V z3 z4
    rwa [show insert z ({a, b, v, i, k} : Finset Plane) = {a, b, z, v, i, k} by
      rw [insert_comm z a, insert_comm z b]]
  · have z3 : L σ a v z := z3.rot
    exfalso
    rcases N.tot (low_s hvl) (low_s (N.jl f.2.1)) (low_s hzl) hvb hzv.symm
      hzb.symm with z4 | z4
    · exact hno (hT.mpr ⟨hzl, hzq, hza, hzb⟩) z3 z4
    · refine hext ?_
      have := N.hexagon f e hk V Z z3 z4
      rwa [show insert z ({a, b, v, i, k} : Finset Plane) = {a, b, v, z, i, k} by
        rw [insert_comm z a, insert_comm z b, insert_comm z v]]

end Nest

end

section

variable {σ : ℝ} {a b c d h i k l u v w x z : Plane}

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

private theorem over_three (f : E σ j a b) (e₀ : E σ q u h) (e₁ : E σ q h i) (e₂ : E σ q i k)
    (e₃ : E σ q k l) (hh : L σ a b h) (hi : L σ a b i) (hk : L σ a b k)
    (only : ∀ y ∈ q, L σ a b y → y = h ∨ y = i ∨ y = k) (hxp : x ∈ p) (hx : L σ a b x) :
    L σ h i x ∨ L σ i k x := by
  by_contra! hn
  have side {y z : Plane} (e : E σ q y z) (h : ¬ L σ y z x) : L σ z y x :=
    (N.tot (N.qs e.1) (N.qs e.2.1) (N.ps hxp) e.2.2.1 (ne_p (N.qr e.1) hxp)
      (ne_p (N.qr e.2.1) hxp)).resolve_left h
  obtain ⟨i', k', e', x1, x2, x3, hv⟩ := N.beyond f (Or.inl rfl) hxp hx
  have hr : E σ q k k' → L σ k k' x → False := fun e x1 =>
    N.tri_over f e₁ e₂ e hh hi hk hxp x1 (side e₂ hn.2) hx
  have hl : E σ q i' h → L σ i' h x → False := fun e x1 =>
    N.mirror.tri_over f.neg e₂.neg e₁.neg e.neg (L.neg.mpr hk) (L.neg.mpr hi) (L.neg.mpr hh) hxp
      (L.neg.mpr x1) (L.neg.mpr (side e₁ hn.1)) (L.neg.mpr hx)
  rcases hv with hv | hv
  · rcases only _ e'.1 hv with rfl | rfl | rfl
    · obtain rfl := e'.next_unique e₁
      exact hn.1 x1
    · obtain rfl := e'.next_unique e₂
      exact hn.2 x1
    · exact hr e' x1
  · rcases only _ e'.2.1 hv with rfl | rfl | rfl
    · exact hl e' x1
    · obtain rfl := e'.prev_unique e₁
      exact hn.1 x1
    · obtain rfl := e'.prev_unique e₂
      exact hn.2 x1

/-- If `h, i` are beyond an edge `d a` of `j` but the point `u` before them is not, a point of `p`
beyond `d a` is beyond `u h`, `h i` or `i k`. -/
private theorem over_two (g : E σ j d a) (e₀ : E σ q u h) (e₁ : E σ q h i) (e₂ : E σ q i k)
    (e₃ : E σ q k l) (hh : L σ d a h) (hi : L σ d a i) (hu : ¬ L σ d a u) (hxp : x ∈ p)
    (hx : L σ d a x) : L σ u h x ∨ L σ h i x ∨ L σ i k x := by
  obtain ⟨h', i', k', l', f₁, f₂, f₃, hi', hk', hl', only⟩ := N.seen g
  rcases only h e₁.1 hh with rfl | rfl | rfl
  · obtain rfl := f₁.next_unique e₁
    obtain rfl := f₂.next_unique e₂
    exact Or.inr (N.over_three g e₀ f₁ f₂ f₃ hh hi hk' only hxp hx)
  · obtain rfl := f₂.next_unique e₁
    obtain rfl := f₁.prev_unique e₀
    obtain ⟨y, z, e', x1, x2, x3, hv⟩ := N.beyond g (Or.inl rfl) hxp hx
    rcases hv with hv | hv
    · rcases only _ e'.1 hv with rfl | rfl | rfl
      · exact absurd hv hu
      · obtain rfl := e'.next_unique f₂
        exact Or.inr (Or.inl x1)
      · obtain rfl := e'.next_unique e₂
        exact Or.inr (Or.inr x1)
    · rcases only _ e'.2.1 hv with rfl | rfl | rfl
      · exact absurd hv hu
      · obtain rfl := e'.prev_unique f₁
        exact Or.inl x1
      · obtain rfl := e'.prev_unique f₂
        exact Or.inr (Or.inl x1)
  · obtain rfl := f₃.next_unique e₁
    exact absurd hi hl'

/-- If `h` and `i` are also beyond the edge `d a` before `a b`, and no point of `p` lies in the
strip over `i k`, then at most one point of `p` is beyond both `h i` and `i k` and between the outer
rays. -/
private theorem arm_short (g : E σ j d a) (f : E σ j a b) (hdb : d ≠ b) (e₀ : E σ q u h)
    (e₁ : E σ q h i) (e₂ : E σ q i k) (e₃ : E σ q k l) (hh : L σ a b h) (hi : L σ a b i)
    (hk : L σ a b k) (only : ∀ y ∈ q, L σ a b y → y = h ∨ y = i ∨ y = k)
    (gh : L σ d a h) (gi : L σ d a i) (hW : ∀ x, x ∉ W σ p a i b k) :
    (M σ p a h i k b).card ≤ 1 := by
  classical
  by_contra! hM
  have ld := N.jl g.1
  have qd := N.jq g.1
  have la := N.jl f.1
  have qa := N.jq f.1
  have huh := e₀.2.2.1
  have hui := N.q_ne2 e₀ e₁
  have huk := N.q_ne3 e₀ e₁ e₂
  have hhk := N.q_ne2 e₁ e₂
  -- the two middle points
  have hMI : M σ p a h i k b = V σ p i k ∩ V σ p h i := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨h0, h1, h2, _, _⟩ := mem_M.mp hx
      exact mem_inter.mpr ⟨mem_V.mpr ⟨h0, h2⟩, mem_V.mpr ⟨h0, h1⟩⟩
    · have h1 := N.nu_inter (h := h) e₂
      have h2 := N.nu_pos e₁ e₂
      omega
  have hMa {x : Plane} (hx : x ∈ M σ p a h i k b) : L σ a i x := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := mem_M.mp hx
    exact (N.tot (low_s la) (N.qs e₂.1) (N.ps h0) (N.jne f.1 e₂.1) (ne_p la h0)
      (ne_p (N.qr e₂.1) h0)).resolve_right fun h => hW x (mem_W.mpr ⟨h0, h2, h, h4⟩)
  have dh {x : Plane} (hx : x ∈ p) (h' : ¬ L σ h d x) : L σ d h x :=
    (N.tot (low_s ld) (N.qs e₁.1) (N.ps hx) (N.jne g.1 e₁.1) (ne_p ld hx)
      (ne_p (N.qr e₁.1) hx)).resolve_right h'
  obtain ⟨y, hy, hyd⟩ : ∃ y ∈ M σ p a h i k b, ¬ L σ h d y := by
    by_contra! hc
    have := card_le_card (show M σ p a h i k b ⊆ W σ p d h a i from fun x hx => by
      obtain ⟨h0, h1, _, _, _⟩ := mem_M.mp hx
      exact mem_W.mpr ⟨h0, h1, hc x hx, hMa hx⟩)
    have := N.W_one g e₁ gh gi
    omega
  have yV := (mem_M.mp hy)
  have yu : L σ u h y := N.prev_of_left e₀ e₁ ld qd hui yV.2.1 (dh yV.1 hyd)
  -- points beyond `h i` but not beyond `i k`
  have first {x : Plane} (hx : x ∈ V σ p h i) (hn : x ∉ V σ p i k) : L σ d h x ∧ L σ u h x := by
    have h1 := N.tri_A f e₁ e₂ hh hi hk hx hn
    have h2 := (mem_V.mp hx).2
    exact ⟨N.left_mono e₁ ld qd la qa gh h2 h1, N.prev_of_left e₀ e₁ la qa hui h2 h1⟩
  have n1 : nu σ p h i k = 1 := by
    have h1 := N.nu_inter (h := h) e₂
    rw [← hMI] at h1
    have h2 := N.nu_pos e₁ e₂
    omega
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (show 0 < (V σ p h i \ V σ p i k).card by
    rw [N.nu_left e₁ e₂]; omega)
  obtain ⟨hx₁, hx₂⟩ := mem_sdiff.mp hx₀
  -- the third point beyond `h i`
  obtain ⟨y₂, hy₂⟩ := card_pos.mp (N.nu_pos e₀ e₁)
  obtain ⟨hy₃, hy₄⟩ := mem_sdiff.mp hy₂
  have hy₅ : y₂ ∈ M σ p a h i k b := by
    rw [hMI, mem_inter]
    refine ⟨?_, hy₃⟩
    by_contra hn
    exact hy₄ (mem_V.mpr ⟨(mem_V.mp hy₃).1, (first hy₃ hn).2⟩)
  by_cases gu : L σ d a u
  · exact (N.tri_R g e₀ e₁ gu gh gi hy₃ hy₄).asymm (hMa hy₅)
  have yVh : y ∈ V σ p h i := mem_V.mpr ⟨yV.1, yV.2.1⟩
  have xy : x₀ ≠ y := by
    rintro rfl
    exact hx₂ (mem_V.mpr ⟨yV.1, yV.2.2.1⟩)
  have n2 : ({x₀, y} : Finset Plane) = V σ p h i ∩ V σ p u h := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rw [mem_inter]
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨hx₁, mem_V.mpr ⟨(mem_V.mp hx₁).1, (first hx₁ hx₂).2⟩⟩
      · rw [mem_singleton.mp hx]
        exact ⟨yVh, mem_V.mpr ⟨yV.1, yu⟩⟩
    · have h1 := N.nu_inter (h := u) e₁
      have h2 := N.nu_pos e₀ e₁
      rw [card_pair xy]
      omega
  have n3 : nu σ p u h i = 1 := by
    have h1 := N.nu_inter (h := u) e₁
    rw [← n2, card_pair xy] at h1
    omega
  have left {x : Plane} (hx : x ∈ p) (h1 : L σ u h x) : L σ d h x := by
    by_cases h2 : L σ h i x
    · have : x ∈ V σ p h i ∩ V σ p u h :=
        mem_inter.mpr ⟨mem_V.mpr ⟨hx, h2⟩, mem_V.mpr ⟨hx, h1⟩⟩
      rw [← n2] at this
      rcases mem_insert.mp this with rfl | h3
      · exact (first hx₁ hx₂).1
      · rw [mem_singleton.mp h3]
        exact dh yV.1 hyd
    · exact dh hx fun h3 => h2 (N.next_of_right e₀ e₁ ld qd hui h1 h3)
  let D := W σ p d u d h ∪ (V σ p h i \ V σ p u h) ∪ (V σ p i k \ V σ p h i)
  have hD : D.card ≤ 4 := by
    have h1 := N.W_two e₀ g.1
    have h2 := card_union_le (W σ p d u d h ∪ (V σ p h i \ V σ p u h)) (V σ p i k \ V σ p h i)
    have h3 := card_union_le (W σ p d u d h) (V σ p h i \ V σ p u h)
    unfold nu at n1 n3
    simp only [D]
    omega
  have in1 {x : Plane} (hx : x ∈ p) (h1 : L σ u h x) (h2 : L σ u d x) : x ∈ D :=
    mem_union_left _ (mem_union_left _ (mem_W.mpr ⟨hx, h1, h2, left hx h1⟩))
  have in2 {x : Plane} (hx : x ∈ p) (h1 : L σ h i x) (h2 : ¬ L σ u h x) : x ∈ D :=
    mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_V.mpr ⟨hx, h1⟩, fun h => h2 (mem_V.mp h).2⟩))
  have in3 {x : Plane} (hx : x ∈ p) (h1 : L σ i k x) (h2 : ¬ L σ h i x) : x ∈ D :=
    mem_union_right _ (mem_sdiff.mpr ⟨mem_V.mpr ⟨hx, h1⟩, fun h => h2 (mem_V.mp h).2⟩)
  have fu : ¬ L σ a b u := fun h' => by
    rcases only u e₀.1 h' with h | h | h
    exacts [huh h, hui h, huk h]
  have bu := N.below f e₀.1 fu
  have du := N.below g e₀.1 gu
  have t3 := turn3 g f hdb
  have e1 := N.ej e₀ g.1
  have e2 := N.ej e₀ f.1
  have e3 := N.ej e₀ f.2.1
  have hud := (N.jne g.1 e₀.1).symm
  have hub := (N.jne f.2.1 e₀.1).symm
  have hua := (N.jne f.1 e₀.1).symm
  have cb : L σ d u b := by
    refine (N.tot (low_s ld) (N.qs e₀.1) (low_s (N.jl f.2.1)) hud.symm hdb
      hub).resolve_right fun bad => ?_
    have g1 : L σ d h b := gp₃ e1.rot' t3.rot gh bad.rot du.rot
    have g2 : L σ d b h := L.tri hh gh t3.rot
    exact g1.asymm g2.rot'
  have h := N.exchange (C := {u, d, a, b}) (D := D) (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [N.qr e₀.1, ld, la, N.jl f.2.1]) ⟨u, mem_insert_self _ _⟩ (by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact (mem_W.mp hx).1
        · exact (mem_V.mp (mem_sdiff.mp hx).1).1
      · exact (mem_V.mp (mem_sdiff.mp hx).1).1) (by
      intro c hc
      simp only [mem_insert, mem_singleton] at hc
      have : (c = u ∨ c = d) ∨ (c = a ∨ c = b) := by
        rcases hc with h | h | h | h
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inl h), Or.inr (Or.inr h)]
      rcases this with hc | hc
      · refine ⟨u, d, hc, by simp, by simp, hud, ?_, fun x hx h1 => ?_⟩
        · intro y hy h₁ h₂
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          exacts [absurd rfl h₁, absurd rfl h₂, du.rot, cb]
        · by_cases h2 : L σ d a x
          · by_cases h3 : L σ u h x
            · exact in1 hx h3 h1
            by_cases h4 : L σ h i x
            · exact in2 hx h4 h3
            · exact in3 hx (((N.over_two g e₀ e₁ e₂ e₃ gh gi gu hx h2).resolve_left
                h3).resolve_left h4) h4
          · exact in1 hx (N.end_cone g e₀ gh gu hx h1 h2).1 h1
      · refine ⟨a, b, hc, by simp, by simp, f.2.2.1, ?_, fun x hx h1 => ?_⟩
        · intro y hy h₁ h₂
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          exacts [bu, t3.rot'.rot'.rot'.rot', absurd rfl h₁, absurd rfl h₂]
        · by_cases h4 : L σ h i x
          · by_cases h3 : L σ u h x
            · refine in1 hx h3 ((N.tot (low_s ld) (N.qs e₀.1) (N.ps hx) hud.symm
                (ne_p ld hx) (ne_p (N.qr e₀.1) hx)).resolve_left fun x3 => ?_)
              have g1 : L σ u x a := gp₃ x3.rot e2.rot h3 du.rot' e1.rot
              have g2 : L σ a x h := gp₄ g1.rot' hh h1 e2.rot' bu.rot
              have g3 : L σ a h x := L.tri h3 g1.rot' e2.rot'
              exact g2.asymm g3.rot'
            · exact in2 hx h4 h3
          · exact in3 hx ((N.over_three f e₀ e₁ e₂ e₃ hh hi hk only hx h1).resolve_left h4) h4)
  have h4 : ({u, d, a, b} : Finset Plane).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair f.2.2.1]
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨g.2.2.1, hdb⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hud, hua, hub⟩
  omega

end Nest

end

section

variable {σ : ℝ} {a b c d h i k l u v w x z P Q : Plane}

/-- `v` is the deep point nearest to `a b`: it is beyond `a z` and `z b` for every other one `z`. -/
private def Near (σ : ℝ) (s p q : Finset Plane) (a b v : Plane) : Prop :=
  v ∈ low s p ∧ v ∉ q ∧ v ≠ a ∧ v ≠ b ∧ ∀ z ∈ low s p, z ∉ q → z ≠ a → z ≠ b → z ≠ v →
    L σ a z v ∧ L σ z b v

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

private theorem j_other (t : Finset Plane) (ht : t.card ≤ 4) : ∃ y ∈ low s p, y ∉ q ∧ y ∉ t := by
  by_contra! h
  have := card_le_card (show j ⊆ t from fun y hy => h y (N.jl hy) (N.jq hy))
  have := N.j5
  omega

private theorem j_ne (f : E σ j a b) (g : E σ j b c) : a ≠ c := by
  classical
  rintro rfl
  obtain ⟨y, hy, hq, hn⟩ := N.j_other {a, b} (card_le_two.trans (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact (N.edge_deep f hy hq hn.1 hn.2).asymm (N.edge_deep g hy hq hn.2 hn.1)

private theorem left_arm (f : E σ j a b) (g : E σ j b c) (e₁ : E σ q h i) (e₂ : E σ q i k)
    (e₃ : E σ q k l) (hi : L σ a b i) (hk : L σ a b k) (hl : ¬ L σ a b l)
    (only : ∀ y ∈ q, L σ a b y → y = h ∨ y = i ∨ y = k) (hk' : ¬ L σ b c k) :
    ∃ P G D, Arm σ s p q a b k l P G D ∧
      (D.card ≤ 1 ∨ D.card ≤ 2 ∧ ∃ v, Near σ s p q a b v) := by
  classical
  have jc := turn3 f g (N.j_ne f g)
  have gk := N.below g e₂.2.1 hk'
  have sees : ∀ w ∈ low s p, w ∉ q → w ≠ a → w ≠ b → L σ w b k := fun w hw hwq hwa hwb => by
    rcases eq_or_ne w c with rfl | hwc
    · exact gk
    · exact (gp₁ hk.rot (N.edge_deep g hw hwq hwb hwc).rot gk.rot
        (N.edge_deep f hw hwq hwa hwb) jc).rot'
  have lo {y : Plane} (hy : y ∈ q) (hv : L σ a b y)
      (hn : ∀ w ∈ low s p, w ∉ q → w ≠ a → w ≠ b → ¬ L σ a w y) : Lo σ s p q a b y :=
    ⟨hy, hv, fun w hw hwq hwa hwb => (N.tot (low_s (N.jl f.1)) (low_s hw) (N.qs hy) hwa.symm
      (N.jne f.1 hy) (fun h => hwq (h ▸ hy))).resolve_left (hn w hw hwq hwa hwb)⟩
  have lh : L σ a b h → Lo σ s p q a b h := fun hv => lo e₁.1 hv fun w hw hwq hwa hwb =>
    (N.first f e₁ e₂ e₃ hi hk hl only hw hwq (sees w hw hwq hwa hwb)).1 hv
  by_cases li : Lo σ s p q a b i
  · let G : Finset Plane := if L σ a b h then {h, i} else {i}
    refine ⟨i, G, W σ p a i b k, N.arm_two f e₁ e₂ e₃ hi only li ?_ (fun g hg => ?_)
      (fun hv => ?_), Or.inl (N.W_one f e₂ hi hk)⟩
    · by_cases hv : L σ a b h <;> simp [G, hv]
    · by_cases hv : L σ a b h
      · simp only [G, hv, ite_true, mem_insert, mem_singleton] at hg
        exact hg.symm.imp_right fun h => ⟨h, lh hv⟩
      · simp only [G, hv, ite_false, mem_singleton] at hg
        exact Or.inl hg
    · simp [G, hv]
  have hex : ∃ w ∈ low s p, w ∉ q ∧ w ≠ a ∧ w ≠ b ∧ L σ a w i := by
    by_contra! hn
    exact li (lo e₁.2.1 hi hn)
  obtain ⟨w, hw, hwq, hwa, hwb, hwi⟩ := hex
  have hh : L σ a b h := by
    by_contra hv
    exact (N.first f e₁ e₂ e₃ hi hk hl only hw hwq (sees w hw hwq hwa hwb)).2 hv hwi
  refine ⟨h, {h}, M σ p a h i k b, N.arm_three f e₁ e₂ e₃ hh hi hk only (lh hh), ?_⟩
  obtain ⟨d, hd⟩ := N.prev_j f.1
  have hdb := N.j_ne hd f
  have ld := N.jl hd.1
  have qd := N.jq hd.1
  have hda := hd.2.2.1
  rcases N.tot (low_s ld) (low_s (N.jl f.1)) (N.qs e₁.2.1) hda (N.jne hd.1 e₁.2.1)
    (N.jne f.1 e₁.2.1) with hi' | hi'
  · obtain ⟨u, e₀⟩ := N.prev_q e₁.1
    refine Or.inl (N.arm_short hd f hdb e₀ e₁ e₂ e₃ hh hi hk only ((lh hh).2.2 d ld qd hda hdb)
      hi' fun x hx => ?_)
    obtain ⟨x0, x1, x2, x3⟩ := mem_W.mp hx
    exact N.strip_empty f e₂ hi hk hw hwq hwi (sees w hw hwq hwa hwb) x0 x1 x2 x3
  · refine Or.inr ⟨N.M_two e₁ e₂, ?_⟩
    have j1 := turn3 hd f hdb
    obtain ⟨v, h1, h2, h3, h4, h5⟩ := N.nearest f e₂ hi hk ⟨ld, qd, hda, hdb⟩
      (fun z hz hzq hza hzb => by
        rcases eq_or_ne z d with rfl | hzd
        · exact hi'
        · exact gp₂ (N.edge_deep hd hz hzq hzd hza) hi (N.edge_deep f hz hzq hza hzb).rot hi' j1)
      sees
    exact ⟨v, h1, h2, h3, h4, h5⟩

private theorem near_ne (f : E σ j a b) (g : E σ j b c) (hv : Near σ s p q a b v) :
    v ≠ c ∧ L σ a c v := by
  classical
  have hac := N.j_ne f g
  have hbc := g.2.2.1
  have hvc : v ≠ c := by
    rintro rfl
    obtain ⟨z, hz, hzq, hn⟩ := N.j_other {a, b, v} (card_le_three.trans (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hn
    have h1 := (hv.2.2.2.2 z hz hzq hn.1 hn.2.1 hn.2.2).2
    exact h1.asymm (N.edge_deep g hz hzq hn.2.1 hn.2.2).rot
  exact ⟨hvc, (hv.2.2.2.2 c (N.jl g.2.1) (N.jq g.2.1) hac.symm hbc.symm hvc.symm).1⟩

private theorem arms_ne (f : E σ j a b) (g : E σ j b c) {G G' D D' : Finset Plane}
    (m : Arm σ s p q a b k l P G D) (m' : Arm (-σ) s p q c b l k Q G' D') : P ≠ Q := by
  have hac := N.j_ne f g
  rintro rfl
  exact (far_outer (turn3 f g hac) m.lo.2.1
    (m.lo.2.2 c (N.jl g.2.1) (N.jq g.2.1) hac.symm g.2.2.1.symm) (L.neg.mp m'.lo.2.1)
    (L.neg.mp (m'.lo.2.2 a (N.jl f.1) (N.jq f.1) hac f.2.2.1))).rot.ne₁ rfl

private theorem chain_v (f : E σ j a b) (g : E σ j b c) {G G' D D' : Finset Plane}
    (m : Arm σ s p q a b k l P G D) (m' : Arm (-σ) s p q c b l k Q G' D')
    (hv : Near σ s p q a b v) : 6 ≤ D.card + (W σ p b k b l).card + D'.card := by
  classical
  have hac := N.j_ne f g
  obtain ⟨hvc, v1⟩ := N.near_ne f g hv
  obtain ⟨hvl, hvq, hva, hvb, _⟩ := hv
  have h := N.chain (X := {v}) f g hac m m' (N.arms_ne f g m m') (fun z hz => by
    rw [mem_singleton.mp hz]
    exact ⟨hvl, hvq, hva, hvb, hvc⟩) (fun z hz => by
    rw [mem_singleton.mp hz]
    refine ⟨a, v, Or.inr rfl, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _),
      hva.symm, fun u hu h1 h2 => ?_, m.lo.2.2 v hvl hvq hva hvb, ?_, fun x hx h =>
        N.cut_av f g hac m m' hvl hvq hva hvb hvc v1 hx h⟩
    · simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [absurd rfl h1, v1.rot', absurd rfl h2]
    · exact far_av (turn3 f g hac) (L.neg.mp m'.lo.2.1)
        (L.neg.mp (m'.lo.2.2 a (N.jl f.1) (N.jq f.1) hac f.2.2.1)) v1
        (N.edge_deep f hvl hvq hva hvb))
  rwa [card_singleton] at h

private theorem chain_vw (f : E σ j a b) (g : E σ j b c) {G G' D D' : Finset Plane}
    (m : Arm σ s p q a b k l P G D) (m' : Arm (-σ) s p q c b l k Q G' D')
    (hv : Near σ s p q a b v) (hw : Near (-σ) s p q c b w) :
    7 ≤ D.card + (W σ p b k b l).card + D'.card := by
  classical
  have hac := N.j_ne f g
  obtain ⟨hvc, v1⟩ := N.near_ne f g hv
  obtain ⟨hwa, w1⟩ := N.mirror.near_ne g.neg f.neg hw
  have w1 := L.neg.mp w1
  obtain ⟨hvl, hvq, hva, hvb, hv'⟩ := hv
  obtain ⟨hwl, hwq, hwc, hwb, hw'⟩ := hw
  have hvw : v ≠ w := by
    rintro rfl
    obtain ⟨z, hz, hzq, hn⟩ := N.j_other {a, b, c, v} card_le_four
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact (hv' z hz hzq hn.1 hn.2.1 hn.2.2.2).2.asymm
      (L.neg.mp (hw' z hz hzq hn.2.2.1 hn.2.1 hn.2.2.2).2)
  have c1 : L σ v a w := (hv' w hwl hwq hwa hwb hvw.symm).1.rot'
  have c2 : L σ c w v := (L.neg.mp (hw' v hvl hvq hvc hvb hvw).1).rot
  have v2 := N.edge_deep f hvl hvq hva hvb
  have v3 := N.edge_deep g hvl hvq hvb hvc
  have w2 := N.edge_deep f hwl hwq hwa hwb
  have w3 := N.edge_deep g hwl hwq hwb hwc
  have h := N.chain (X := {v, w}) f g hac m m' (N.arms_ne f g m m') (fun z hz => by
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hvl, hvq, hva, hvb, hvc⟩
    · rw [mem_singleton.mp hz]
      exact ⟨hwl, hwq, hwa, hwb, hwc⟩) (fun z hz => by
    refine ⟨v, w, by simpa using hz, by simp, by simp, hvw, fun u hu h1 h2 => ?_, ?_, ?_,
      fun x hx h => N.cut_vw f g hac m m' hvl hvq hva hvb hvc hwl hwq hwa hwb hwc v1 w1 c1 c2 hx h⟩
    · simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [c1.rot', c2.rot, absurd rfl h1, absurd rfl h2]
    · exact far_vw m.lo.2.1 (m.lo.2.2 v hvl hvq hva hvb) v1 v2 v3 c1 c2
    · exact L.neg.mp (far_vw (σ := -σ) (a := c) (b := b) (c := a) (v := w) (w := v) m'.lo.2.1
        (m'.lo.2.2 w hwl hwq hwc hwb) (L.neg.mpr w1) (L.neg.mpr w3) (L.neg.mpr w2)
        (L.neg.mpr c2) (L.neg.mpr c1)))
  rwa [card_pair hvw] at h

/-- The last point of `q` beyond an edge of `j` is also beyond the next one. -/
private theorem no_tip (f : E σ j a b) (g : E σ j b c) (e₁ : E σ q h i) (e₂ : E σ q i k)
    (e₃ : E σ q k l) (hi : L σ a b i) (hk : L σ a b k) (hl : ¬ L σ a b l)
    (only : ∀ y ∈ q, L σ a b y → y = h ∨ y = i ∨ y = k) : L σ b c k := by
  classical
  by_contra hk'
  have hac := N.j_ne f g
  have jc := turn3 f g hac
  have gk := N.below g e₂.2.1 hk'
  have hl' : L σ b c l := by
    by_contra hn
    have g1 : L σ b a k := gp₁ (N.below f e₃.2.1 hl) gk.rot jc (N.ej e₃ f.2.1).rot'
      (N.below g e₃.2.1 hn).rot
    exact g1.asymm hk
  obtain ⟨P, G, D, m, hD⟩ := N.left_arm f g e₁ e₂ e₃ hi hk hl only hk'
  obtain ⟨h', i', k', l', e₁', e₂', e₃', hi', hk'', hl'', only'⟩ := N.mirror.seen g.neg
  obtain rfl := N.mirror.descent g.neg e₃' e₃.neg hk'' hl'' (L.neg.mpr hl')
    fun h => hk' (L.neg.mp h)
  obtain rfl := e₃'.next_unique e₃.neg
  obtain ⟨Q, G', D', m', hD'⟩ := N.mirror.left_arm g.neg f.neg e₁' e₂' e₃' hi' hk'' hl'' only'
    fun h => hl (L.neg.mp h)
  have h2 := N.W_two e₃ f.2.1
  have hM : W (-σ) p b k' b l' = W σ p b l' b k' := W_neg
  have m2 := m
  rw [← neg_neg σ] at m2
  rcases hD with hD | ⟨hD, v, hv⟩ <;> rcases hD' with hD' | ⟨hD', w, hw⟩
  · have := N.chain (X := ∅) f g hac m m' (N.arms_ne f g m m') (by simp) (by simp)
    rw [card_empty] at this
    omega
  · have := N.mirror.chain_v g.neg f.neg m' m2 hw
    rw [hM] at this
    omega
  · have := N.chain_v f g m m' hv
    omega
  · have := N.chain_vw f g m m' hv hw
    omega

end Nest

end

section

variable {σ : ℝ} {a b c i k l : Plane}

namespace Nest
variable {s p q j : Finset Plane} (N : Nest σ s p q j)
include N

private theorem back (f : E σ j a b) (g : E σ j b c) (e : E σ q i k) (gi : L σ b c i)
    (gk : L σ b c k)
    (fk : L σ a b k) : L σ a b i := by
  by_contra h
  have g1 : L σ b a k := gp₁ (turn3 f g (N.j_ne f g)) (N.ej e f.2.1).rot'
    (N.below f e.1 h) gk gi
  exact g1.asymm fk

open Classical in
/-- The sum of `nu - 1` over the points of `q` beyond `b c` but not `a b` is at most the drop from
the number of points of `A` at the last point `k` beyond `a b`, seen from `b`, to that at the last
point `m` beyond `b c`, seen from `c`. -/
private theorem pay (f : E σ j a b) (g : E σ j b c) (e : E σ q k l) (hk : L σ a b k)
    (hl : ¬ L σ a b l) {m n : Plane} (e' : E σ q m n) (hm : L σ b c m) (hn : ¬ L σ b c n)
    {pr nx : Plane → Plane} (hpr : ∀ y ∈ q, E σ q (pr y) y) (hnx : ∀ y ∈ q, E σ q y (nx y)) :
    (∑ y ∈ q with L σ b c y ∧ ¬ L σ a b y, (nu σ p (pr y) y (nx y) - 1)) +
      (A σ p c m n).card ≤ (A σ p b k l).card := by
  obtain ⟨h₁, i₁, k₁, l₁, e₁, e₂, e₃, hi₁, hk₁, hl₁, only₁⟩ := N.seen f
  obtain rfl := N.descent f e₃ e hk₁ hl₁ hk hl
  obtain rfl := e₃.next_unique e
  have gk := N.no_tip f g e₁ e₂ e₃ hi₁ hk₁ hl₁ only₁
  obtain ⟨h₂, i₂, k₂, l₂, f₁, f₂, f₃, hi₂, hk₂, hl₂, only₂⟩ := N.seen g
  obtain rfl := N.descent g f₃ e' hk₂ hl₂ hm hn
  obtain rfl := f₃.next_unique e'
  let ν : Plane → ℕ := fun y => nu σ p (pr y) y (nx y) - 1
  have hν {x y z : Plane} (d₁ : E σ q x y) (d₂ : E σ q y z) :
      ν y + 1 = nu σ p x y z := by
    have h1 : pr y = x := (hpr y d₁.2.1).prev_unique d₁
    have h2 : nx y = z := (hnx y d₂.1).next_unique d₂
    have h3 := N.nu_pos d₁ d₂
    simp only [ν, h1, h2]
    omega
  have bound {S : Finset Plane} (hS : ∀ y ∈ q, L σ b c y → ¬ L σ a b y → y ∈ S) :
      ∑ y ∈ q with L σ b c y ∧ ¬ L σ a b y, ν y ≤ ∑ y ∈ S, ν y :=
    sum_le_sum_of_subset fun y hy => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hy
      exact hS y h1 h2 h3
  change ∑ y ∈ q with L σ b c y ∧ ¬ L σ a b y, ν y + _ ≤ _
  rcases only₂ _ e₃.1 gk with rfl | rfl | rfl
  · obtain rfl := e₃.next_unique f₁
    have h1 := bound (S := {l₁, k₂}) fun y hy h2 h3 => by
      rcases only₂ y hy h2 with rfl | rfl | rfl
      exacts [absurd hk₁ h3, by simp, by simp]
    rw [sum_pair f₂.2.2.1] at h1
    have h2 := N.step_two g e₃ f₂ f₃ gk hi₂ hk₂
    have h3 := hν e₃ f₂
    have h4 := hν f₂ f₃
    omega
  · obtain rfl := e₃.next_unique f₂
    have h1 := bound (S := {l₁}) fun y hy h2 h3 => by
      rcases only₂ y hy h2 with rfl | rfl | rfl
      exacts [absurd (N.back f g f₁ h2 gk hk₁) h3, absurd hk₁ h3, by simp]
    rw [sum_singleton] at h1
    have h2 := N.step_one g e₃ f₃ gk hk₂
    have h3 := hν e₃ f₃
    omega
  · obtain rfl := e₃.next_unique f₃
    have h1 := bound (S := ∅) fun y hy h2 h3 => by
      have hi := N.back f g f₂ hi₂ gk hk₁
      rcases only₂ y hy h2 with rfl | rfl | rfl
      exacts [absurd (N.back f g f₁ h2 hi₂ hi) h3, absurd hi h3, absurd hk₁ h3]
    rw [sum_empty] at h1
    have h2 := N.A_mono g e₃ gk
    omega

private theorem card_le : p.card ≤ q.card := by
  classical
  choose! pr hpr using fun y (hy : y ∈ q) => N.prev_q hy
  choose! nx hnx using fun y (hy : y ∈ q) => N.next_q hy
  choose! jp hjp using fun y (hy : y ∈ j) => N.prev_j hy
  choose! jn hjn using fun y (hy : y ∈ j) => N.next_j hy
  have last : ∀ b ∈ j, ∃ k l, E σ q k l ∧ L σ (jp b) b k ∧ ¬ L σ (jp b) b l := fun b hb => by
    obtain ⟨_, _, k, l, _, _, e, _, hk, hl, _⟩ := N.seen (hjp b hb)
    exact ⟨k, l, e, hk, hl⟩
  choose! K M' hK using last
  let ψ : Plane → ℕ := fun b => (A σ p b (K b) (M' b)).card
  let ν : Plane → ℕ := fun y => nu σ p (pr y) y (nx y)
  let S : Plane → Finset Plane := fun b => q.filter fun y => L σ b (jn b) y ∧ ¬ L σ (jp b) b y
  have step : ∀ b ∈ j, ∑ y ∈ S b, (ν y - 1) + ψ (jn b) ≤ ψ b := fun b hb => by
    have hc := (hjn b hb).2.1
    have hb' : jp (jn b) = b := (hjp _ hc).prev_unique (hjn b hb)
    obtain ⟨e, h1, h2⟩ := hK b hb
    obtain ⟨e', h3, h4⟩ := hK _ hc
    rw [hb'] at h3 h4
    exact N.pay (hjp b hb) (hjn b hb) e h1 h2 e' h3 h4 hpr hnx
  have cyc : ∑ b ∈ j, ψ (jn b) = ∑ b ∈ j, ψ b := by
    refine sum_nbij' jn jp (fun b hb => (hjn b hb).2.1) (fun b hb => (hjp b hb).1)
      (fun b hb => ?_) (fun b hb => ?_) fun _ _ => rfl
    · exact (hjp _ (hjn b hb).2.1).prev_unique (hjn b hb)
    · exact (hjn _ (hjp b hb).1).next_unique (hjp b hb)
  have tot := sum_le_sum step
  rw [sum_add_distrib, cyc] at tot
  have zero : ∑ b ∈ j, ∑ y ∈ S b, (ν y - 1) = 0 := by omega
  have one : ∀ y ∈ q, ν y ≤ 1 := fun y hy => by
    obtain ⟨a, b, c, f, g, h1, h2⟩ := N.tan_j hy
    have hb := f.2.1
    have hyS : y ∈ S b := by
      refine mem_filter.mpr ⟨hy, ?_, ?_⟩
      · rwa [(hjn b hb).next_unique g]
      · rwa [(hjp b hb).prev_unique f]
    have h3 := sum_eq_zero_iff.mp (sum_eq_zero_iff.mp zero b hb) y hyS
    omega
  calc p.card ≤ (q.biUnion fun y => V σ p y (nx y) \ V σ p (pr y) y).card := by
        refine card_le_card fun x hx => ?_
        obtain ⟨h, i, k, e₁, e₂, h1, h2⟩ := N.tan_q hx
        have hi := e₁.2.1
        refine mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨?_, fun h3 => ?_⟩⟩
        · rw [(hnx i hi).next_unique e₂]
          exact mem_V.mpr ⟨hx, h1⟩
        · rw [(hpr i hi).prev_unique e₁] at h3
          exact h2 (mem_V.mp h3).2
    _ ≤ ∑ y ∈ q, ν y := card_biUnion_le
    _ ≤ ∑ _y ∈ q, 1 := sum_le_sum one
    _ = q.card := by simp

end Nest

end

section

/-- A point lies in a layer below `q` when it lies below `p` and is not in `q`. -/
private theorem inner_iff {s p q : Finset Plane} (hc : InPosition p) (hq : q ⊆ low s p)
    (hcov : (low s p : Set Plane) ⊆ convexHull ℝ (q : Set Plane)) {y : Plane} :
    y ∈ low s q ↔ y ∈ low s p ∧ y ∉ q := by
  classical
  have hs : (q : Set Plane) ⊆ convexHull ℝ (p : Set Plane) := fun x hx =>
    inside_sub (mem_sdiff.mp (hq hx)).1
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp h
    obtain ⟨hs', hc'⟩ := mem_filter.mp h₁
    have hy : y ∈ inside s p :=
      mem_filter.mpr ⟨hs', convexHull_min hs (convex_convexHull ℝ _) hc'⟩
    exact ⟨mem_sdiff.mpr ⟨hy, fun hyp => h₂ (hc.forced hs hyp hc')⟩, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨(mem_filter.mp (mem_sdiff.mp h₁).1).1, hcov h₁⟩, h₂⟩

private theorem six_of_minimal {s p : Finset Plane} (hs : NonTrilinear (s : Set Plane))
    (hp : p ⊆ s) (hn : p.card = 100) (hc : InPosition p)
    (hmin : ∀ t ⊆ inside s p, InPosition t → 100 ≤ t.card → p ⊆ t) :
    ∃ u : Finset Plane, u.card = 6 ∧ Clean s u := by
  classical
  by_contra hno
  obtain ⟨q, hq, hqc, hcover⟩ := layer_exists (inside s p \ p)
  have hq1 : 1 < q.card := by
    by_contra! h
    exact hno (six_of_small hs hp (by omega) hc hq hcover h)
  have hcap := cap_bound hs hp hc hq hqc hcover hq1 hno
  have hqs : q ⊆ s := hq.trans (sdiff_subset.trans (filter_subset _ _))
  obtain ⟨j, hj, hjc, hjcover⟩ := layer_exists (inside s q \ q)
  have hq34 : 34 ≤ q.card := by omega
  have hj1 : 1 < j.card := by
    by_contra! h
    exact hno (six_of_small hs hqs hq34 hqc hj hjcover h)
  have hcap' := cap_bound hs hqs hqc hj hjc hjcover hj1 hno
  have hiff {y : Plane} : y ∈ low s q ↔ y ∈ low s p ∧ y ∉ q := inner_iff hc hq hcover
  have N : Nest 1 s p q j := {
    sgn := Or.inl rfl
    gp := hs
    ps := hp
    pc := hc
    opt := fun t ht hpos hcard => hmin t ht hpos (hn ▸ hcard)
    no := hno
    qr := hq
    qc := hqc
    qcov := hcover
    jr := fun z hz => hiff.mp (hj hz)
    jc := hjc
    jcov := fun z hz hzq => hjcover (hiff.mpr ⟨hz, hzq⟩)
    q5 := by omega
    j5 := by omega }
  have hle := N.card_le
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < p.card by omega)
  exact (mem_sdiff.mp (hq (hmin q (hq.trans sdiff_subset) hqc (by omega) hx))).2 hx

end

private theorem Clean.subpolygon {s u : Finset Plane} (hu : Clean s u) {k : ℕ}
    (hk : k ≤ u.card) : ∃ t, IsEmptyConvexPolygon s t k := by
  obtain ⟨t, ht, hcard⟩ := exists_subset_card_eq hk
  have htu := coe_subset.mpr ht
  refine ⟨t, ht.trans hu.1, hcard, ?_, ?_⟩
  · intro x hx
    rw [coe_erase]
    exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp (hu.2.1.mono htu) _ hx
  · intro x hx h
    have hi := interior_mono (convexHull_mono (𝕜 := ℝ) htu) h
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi
      (InPosition.extreme hu.2.1 (hu.2.2 x hx (interior_subset hi)))

/--
Resolved true: `g(3) = 3` and `g(4) = 5`, Harborth proved `g(5) = 10`, and Nicolás and Gerken
independently proved that `g(6)` exists; Heule and Scheucher record these values for points in
general position (§1) and proved `g(6) = 30` (Theorem 1). Source: T. F. Bloom, Erdős Problems,
Problem #216, https://www.erdosproblems.com/216 (status DISPROVED); resolution: J. D. Horton, Sets
with no empty convex 7-gons, Canad. Math. Bull. 26 (1983), 482-484; H. Harborth, Konvexe Fünfecke in
ebenen Punktmengen, Elem. Math. 33 (1978), 116-118; C. M. Nicolás, The empty hexagon theorem,
Discrete Comput. Geom. 38 (2007), 389-397; T. Gerken, Empty convex hexagons in planar point sets,
Discrete Comput. Geom. 39 (2008), 239-272; M. J. H. Heule and M. Scheucher, Happy Ending: An Empty
Hexagon in Every Set of 30 Points, TACAS 2024, Lecture Notes in Comput. Sci., Springer (2024),
61-80, arXiv:2403.00737, erdosproblems.com/216: g(4) = 5, g(5) = 10 (Harborth), g(6) exists
(Nicolás, Gerken; g(6) = 30 by Heule-Scheucher), g(k) does not exist for k ≥ 7 (Horton);
Heule-Scheucher §1: h(3) = 3, h(4) = 5, h(5) = 10 for points in general position, and Theorem 1:
h(6) = 30, https://doi.org/10.4153/CMB-1983-077-8.
-/
public theorem emptyConvexPolygonNumberExistsUpToSix_holds :
    emptyConvexPolygonNumberExistsUpToSix := by
  intro k _ hk
  obtain ⟨N, hN⟩ := large_convex 100 (by decide)
  refine ⟨N, fun s hs hnt => ?_⟩
  obtain ⟨p, hp, hn, hc, hmin⟩ := minimal_convex (hN s hs hnt)
  obtain ⟨u, hu, hclean⟩ := six_of_minimal hnt hp hn hc hmin
  exact hclean.subpolygon (hk.trans_eq hu.symm)

end MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216Wanted
