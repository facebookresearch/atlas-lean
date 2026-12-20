/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.BridgeBounds

/-!
# Hammersley-Welsh bridge decomposition

Every self-avoiding walk splits into two half-plane walks, and every half-plane walk into
bridges of strictly monotone heights. With the critical bridge bound this makes the
generating function converge below the critical activity.

The proof works with the layer `2y + s` of a vertex `(x, y, s)`, which every lattice step
changes by one, and with the point reflections `(x, y, s) ↦ (c.x - x, c.y - y, !s)`, which
are lattice automorphisms reversing layers. A walk is cut at its first vertex of maximal
layer into two walks that start at a vertex of minimal layer, and such a walk is cut at its
last vertex of maximal layer into a bridge and a reflected walk whose start is a strict
minimum and whose layer span is smaller. Bridges are extended by at most two vertices to
strip bridges, whose critical mass is at most one. All sums are taken in `ℝ≥0∞`.

## References

* J. M. Hammersley and D. J. A. Welsh, *Further results on the rate of convergence to the
  connective constant of the hypercubical lattice*, Quart. J. Math. Oxford Ser. (2) 13 (1962),
  108–110, [doi:10.1093/qmath/13.1.108](https://doi.org/10.1093/qmath/13.1.108).
* H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals
  sqrt(2 + sqrt 2)*, Ann. of Math. 175 (2012), 1653–1665,
  [doi:10.4007/annals.2012.175.3.14](https://doi.org/10.4007/annals.2012.175.3.14).
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge
open scoped ENNReal

/-! ### Layers and point reflections -/

/-- The layer `2y + s` of a vertex; every lattice step changes it by one. -/
private def hwLayer (v : HoneycombVertex) : ℤ := 2 * v.y + if v.side then 1 else 0

private theorem hwLayer_bounds (v : HoneycombVertex) :
    2 * v.y ≤ hwLayer v ∧ hwLayer v ≤ 2 * v.y + 1 := by
  unfold hwLayer
  split <;> omega

private theorem hwLayer_adj {v w : HoneycombVertex} (h : Adjacent v w) :
    hwLayer w = hwLayer v + 1 ∨ hwLayer w = hwLayer v - 1 := by
  obtain ⟨d, rfl⟩ := h
  rcases v with ⟨x, y, side⟩
  fin_cases d <;> cases side <;> simp [step, hwLayer] <;> omega

/-- The point reflection `(x, y, s) ↦ (c.x - x, c.y - y, !s)`. -/
private def hwRefl (c v : HoneycombVertex) : HoneycombVertex := ⟨c.x - v.x, c.y - v.y, !v.side⟩

@[simp] private theorem hwRefl_hwRefl (c v : HoneycombVertex) :
    hwRefl c (hwRefl c v) = v := by
  rcases v with ⟨x, y, side⟩
  simp [hwRefl]

private theorem hwRefl_injective (c : HoneycombVertex) : Function.Injective (hwRefl c) :=
  Function.Involutive.injective (hwRefl_hwRefl c)

private theorem hwRefl_adj (c : HoneycombVertex) {v w : HoneycombVertex} (h : Adjacent v w) :
    Adjacent (hwRefl c v) (hwRefl c w) := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d, ?_⟩
  rcases v with ⟨x, y, side⟩
  fin_cases d <;> cases side <;> simp [step, hwRefl] <;> omega

private theorem hwLayer_hwRefl (c v : HoneycombVertex) :
    hwLayer (hwRefl c v) = 2 * c.y + 1 - hwLayer v := by
  rcases v with ⟨x, y, side⟩
  cases side <;> simp [hwRefl, hwLayer] <;> omega

private theorem hwRefl_hwRefl_origin (c : HoneycombVertex) :
    hwRefl (hwRefl c origin) = hwRefl c := by
  funext v
  simp [hwRefl, origin]

private theorem hwLayer_sub_lt_length : ∀ {l : List HoneycombVertex}, l.IsChain Adjacent →
    ∀ u ∈ l, ∀ v ∈ l, hwLayer u - hwLayer v < l.length
  | [], _, u, hu, _, _ => by simp at hu
  | [a], _, u, hu, v, hv => by
    rw [List.mem_singleton] at hu hv
    subst hu hv
    simp
  | a :: b :: l, h, u, hu, v, hv => by
    rw [List.isChain_cons_cons] at h
    have ih := hwLayer_sub_lt_length h.2
    have hab := hwLayer_adj h.1
    have hb : b ∈ b :: l := List.mem_cons_self
    have hlen : ((a :: b :: l).length : ℤ) = ((b :: l).length : ℤ) + 1 := by simp
    rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
    · omega
    · have := ih b hb v hv'
      omega
    · have := ih u hu' b hb
      omega
    · have := ih u hu' v hv'
      omega

/-! ### List helpers -/

private theorem hwSAW_prefix {p r : List HoneycombVertex} {c : HoneycombVertex}
    (h : IsSAWList (p ++ c :: r)) : IsSAWList (p ++ [c]) :=
  And.intro ((And.left h).sublist (by simp)) (List.isChain_split.1 (And.right h)).1

private theorem hwSAW_suffix {p r : List HoneycombVertex} {c : HoneycombVertex}
    (h : IsSAWList (p ++ c :: r)) : IsSAWList (c :: r) :=
  And.intro ((And.left h).sublist (List.sublist_append_right p (c :: r)))
    (List.isChain_split.1 (And.right h)).2

private theorem hwSAW_map (c : HoneycombVertex) {l : List HoneycombVertex} (h : IsSAWList l) :
    IsSAWList (l.map (hwRefl c)) :=
  And.intro ((And.left h).map (hwRefl_injective c))
    (List.isChain_map_of_isChain _ (fun _ _ hab => hwRefl_adj c hab) (And.right h))

private theorem hwSAW_reverse {l : List HoneycombVertex} (h : IsSAWList l) :
    IsSAWList l.reverse :=
  And.intro (List.nodup_reverse.2 (And.left h))
    (List.isChain_reverse.2 ((And.right h).imp fun _ _ hab => hab.symm))

private theorem hw_mem_iff {l : List HoneycombVertex} {a v : HoneycombVertex}
    (ha : l.head? = some a) : v ∈ l ↔ v = a ∨ v ∈ l.tail := by
  cases l with
  | nil => simp at ha
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    simp

private theorem hw_ne_nil {l : List HoneycombVertex} {a : HoneycombVertex}
    (ha : l.head? = some a) : l ≠ [] := by
  rintro rfl
  simp at ha

private theorem hw_mem_tail_of_mem_right {p r : List HoneycombVertex} {c v : HoneycombVertex}
    (hv : v ∈ r) : v ∈ (p ++ c :: r).tail := by
  cases p with
  | nil => simpa using hv
  | cons a p => simp [hv]

private theorem hw_last_occ {α : Type*} (P : α → Prop) :
    ∀ l : List α, (∃ v ∈ l, P v) → ∃ p c r, l = p ++ c :: r ∧ P c ∧ ∀ u ∈ r, ¬ P u
  | [], ⟨v, hv, _⟩ => by simp at hv
  | x :: l, ⟨v, hv, hPv⟩ => by
    by_cases h : ∃ w ∈ l, P w
    · obtain ⟨p, c, r, rfl, hc, hr⟩ := hw_last_occ P l h
      exact ⟨x :: p, c, r, rfl, hc, hr⟩
    · refine ⟨[], x, l, rfl, ?_, fun u hu hPu => h ⟨u, hu, hPu⟩⟩
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact hPv
      · exact absurd ⟨v, hv', hPv⟩ h

private theorem hw_first_occ {α : Type*} (P : α → Prop) :
    ∀ l : List α, (∃ v ∈ l, P v) → ∃ p c r, l = p ++ c :: r ∧ P c ∧ ∀ u ∈ p, ¬ P u
  | [], ⟨v, hv, _⟩ => by simp at hv
  | x :: l, ⟨v, hv, hPv⟩ => by
    by_cases hx : P x
    · exact ⟨[], x, l, rfl, hx, by simp⟩
    · have hl : ∃ w ∈ l, P w := by
        rcases List.mem_cons.1 hv with rfl | hv'
        · exact absurd hPv hx
        · exact ⟨v, hv', hPv⟩
      obtain ⟨p, c, r, rfl, hc, hp⟩ := hw_first_occ P l hl
      refine ⟨x :: p, c, r, rfl, hc, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact hx
      · exact hp u hu'

private theorem hw_exists_max {l : List HoneycombVertex} {a : HoneycombVertex} (ha : a ∈ l) :
    ∃ c ∈ l, ∀ v ∈ l, hwLayer v ≤ hwLayer c := by
  obtain ⟨c, hc, hmax⟩ := l.toFinset.exists_max_image hwLayer ⟨a, List.mem_toFinset.2 ha⟩
  exact ⟨c, List.mem_toFinset.1 hc, fun v hv => hmax v (List.mem_toFinset.2 hv)⟩

/-! ### Classes of walks, weights and gluing -/

/-- Walks from some `(0, 0, s)` whose later vertices lie strictly above the first layer and at
most `n` layers above it. -/
private def hwHP (n : ℕ) : Set (List HoneycombVertex) :=
  {l | IsSAWList l ∧ ∃ a, l.head? = some a ∧ a.x = 0 ∧ a.y = 0 ∧
    ∀ v ∈ l.tail, hwLayer a < hwLayer v ∧ hwLayer v ≤ hwLayer a + n}

/-- Walks from some `(0, 0, s)` whose later vertices lie strictly above the first layer. -/
private def hwHPi : Set (List HoneycombVertex) :=
  {l | IsSAWList l ∧ ∃ a, l.head? = some a ∧ a.x = 0 ∧ a.y = 0 ∧
    ∀ v ∈ l.tail, hwLayer a < hwLayer v}

/-- Walks from some `(0, 0, s)` whose vertices lie in or above the first layer. -/
private def hwNHP : Set (List HoneycombVertex) :=
  {l | IsSAWList l ∧ ∃ a, l.head? = some a ∧ a.x = 0 ∧ a.y = 0 ∧
    ∀ v ∈ l, hwLayer a ≤ hwLayer v}

/-- Bridge-like walks from some `(0, 0, s)` spanning `n` layers and ending in the top one. -/
private def hwGB (n : ℕ) : Set (List HoneycombVertex) :=
  {l | IsSAWList l ∧ ∃ a, l.head? = some a ∧ a.x = 0 ∧ a.y = 0 ∧
    (∀ v ∈ l, hwLayer a ≤ hwLayer v ∧ hwLayer v ≤ hwLayer a + n) ∧
    ∃ e, l.getLast? = some e ∧ hwLayer e = hwLayer a + n}

/-- Self-avoiding walks from the origin. -/
private def hwSAWs : Set (List HoneycombVertex) := {l | l.head? = some origin ∧ IsSAWList l}

/-- The `n`-step self-avoiding walks from the origin, as a set. -/
private def hwSAWn (n : ℕ) : Set (List HoneycombVertex) :=
  {l | l.length = n + 1 ∧ l.head? = some origin ∧ IsSAWList l}

/-- The weight of a walk: the activity to the number of edges. -/
private noncomputable def hwWt (z : ℝ≥0∞) (l : List HoneycombVertex) : ℝ≥0∞ := z ^ (l.length - 1)

/-- Glue a bridge to a reflected walk starting at the reflection of its last vertex. -/
private def hwGlue (p r : List HoneycombVertex) : List HoneycombVertex :=
  p ++ (r.map (hwRefl (p.getLast?.getD origin))).tail

/-- Glue two reflected walks from the vertex reflected to their common start. -/
private def hwGlue2 (r s : List HoneycombVertex) : List HoneycombVertex :=
  (r.map (hwRefl (r.getLast?.getD origin))).reverse ++
    (s.map (hwRefl (r.getLast?.getD origin))).tail

/-- The image of a product of two sets under a gluing map. -/
private def hwImg (G : List HoneycombVertex → List HoneycombVertex → List HoneycombVertex)
    (A B : Set (List HoneycombVertex)) : Set (List HoneycombVertex) :=
  (fun q : List HoneycombVertex × List HoneycombVertex => G q.1 q.2) '' (A ×ˢ B)

private theorem hwWt_glue (z : ℝ≥0∞) {p r : List HoneycombVertex} (hp : p ≠ []) (hr : r ≠ []) :
    hwWt z (hwGlue p r) = hwWt z p * hwWt z r := by
  have hp' : p.length ≠ 0 := by simpa using hp
  have hr' : r.length ≠ 0 := by simpa using hr
  unfold hwWt
  rw [← pow_add]
  congr 1
  simp only [hwGlue, List.length_append, List.length_tail, List.length_map]
  omega

private theorem hwWt_glue2 (z : ℝ≥0∞) {p r : List HoneycombVertex} (hp : p ≠ [])
    (hr : r ≠ []) : hwWt z (hwGlue2 p r) = hwWt z p * hwWt z r := by
  have hp' : p.length ≠ 0 := by simpa using hp
  have hr' : r.length ≠ 0 := by simpa using hr
  unfold hwWt
  rw [← pow_add]
  congr 1
  simp only [hwGlue2, List.length_append, List.length_tail, List.length_map,
    List.length_reverse]
  omega

private theorem hw_tsum_image_le (z : ℝ≥0∞)
    (G : List HoneycombVertex → List HoneycombVertex → List HoneycombVertex)
    {A B : Set (List HoneycombVertex)}
    (hG : ∀ p ∈ A, ∀ q ∈ B, hwWt z (G p q) ≤ hwWt z p * hwWt z q) :
    ∑' l : hwImg G A B, hwWt z l ≤ (∑' p : A, hwWt z p) * ∑' q : B, hwWt z q := by
  let f : A × B → hwImg G A B := fun q => ⟨G q.1 q.2, (q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, ⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩
  calc _ ≤ ∑' q : A × B, hwWt z (f q) := tsum_le_tsum_comp_of_surjective hf _
    _ ≤ ∑' q : A × B, hwWt z q.1 * hwWt z q.2 :=
        tsum_le_tsum fun q => hG _ q.1.2 _ q.2.2
    _ = _ := by
        rw [tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem hw_tsum_glue_le (z : ℝ≥0∞) {A B : Set (List HoneycombVertex)}
    (hA : ∀ p ∈ A, p ≠ []) (hB : ∀ q ∈ B, q ≠ []) :
    ∑' l : hwImg hwGlue A B, hwWt z l ≤ (∑' p : A, hwWt z p) * ∑' q : B, hwWt z q :=
  hw_tsum_image_le z hwGlue fun p hp q hq => (hwWt_glue z (hA p hp) (hB q hq)).le

private theorem hw_tsum_glue2_le (z : ℝ≥0∞) {A B : Set (List HoneycombVertex)}
    (hA : ∀ p ∈ A, p ≠ []) (hB : ∀ q ∈ B, q ≠ []) :
    ∑' l : hwImg hwGlue2 A B, hwWt z l ≤ (∑' p : A, hwWt z p) * ∑' q : B, hwWt z q :=
  hw_tsum_image_le z hwGlue2 fun p hp q hq => (hwWt_glue2 z (hA p hp) (hB q hq)).le

private theorem hwGB_ne_nil {n : ℕ} {l : List HoneycombVertex} (h : l ∈ hwGB n) : l ≠ [] := by
  obtain ⟨-, a, ha, -⟩ := h
  exact hw_ne_nil ha

private theorem hwHP_ne_nil {n : ℕ} {l : List HoneycombVertex} (h : l ∈ hwHP n) : l ≠ [] := by
  obtain ⟨-, a, ha, -⟩ := h
  exact hw_ne_nil ha

private theorem hwHPi_ne_nil {l : List HoneycombVertex} (h : l ∈ hwHPi) : l ≠ [] := by
  obtain ⟨-, a, ha, -⟩ := h
  exact hw_ne_nil ha

private theorem hwNHP_ne_nil {l : List HoneycombVertex} (h : l ∈ hwNHP) : l ≠ [] := by
  obtain ⟨-, a, ha, -⟩ := h
  exact hw_ne_nil ha

/-! ### Cutting walks -/

/-- Cut a walk whose first vertex is a lowest one at its last vertex of maximal layer. -/
private theorem hwCut {l : List HoneycombVertex} {a : HoneycombVertex} {n : ℕ}
    (hl : IsSAWList l) (ha : l.head? = some a) (hax : a.x = 0) (hay : a.y = 0)
    (hbd : ∀ v ∈ l, hwLayer a ≤ hwLayer v ∧ hwLayer v ≤ hwLayer a + n)
    (htop : ∃ v ∈ l, hwLayer v = hwLayer a + n) :
    ∃ p c r, l = p ++ c :: r ∧ hwLayer c = hwLayer a + n ∧ (∀ u ∈ r, hwLayer u < hwLayer c) ∧
      p ++ [c] ∈ hwGB n ∧ (c :: r).map (hwRefl c) ∈ hwHPi ∧
      hwGlue (p ++ [c]) ((c :: r).map (hwRefl c)) = l := by
  obtain ⟨p, c, r, rfl, hc, hr⟩ := hw_last_occ (fun v => hwLayer v = hwLayer a + n) l htop
  have hc' : hwLayer c = hwLayer a + n := hc
  have hr' : ∀ u ∈ r, hwLayer u < hwLayer c := fun u hu => by
    have h1 := (hbd u (List.mem_append.2 (Or.inr (List.mem_cons_of_mem c hu)))).2
    have h2 : ¬ hwLayer u = hwLayer a + n := hr u hu
    omega
  refine ⟨p, c, r, rfl, hc', hr',
    ⟨hwSAW_prefix hl, a, ?_, hax, hay, ?_, c, List.getLast?_concat, hc'⟩,
    ⟨hwSAW_map c (hwSAW_suffix hl), hwRefl c c, by simp, by simp [hwRefl], by simp [hwRefl], ?_⟩,
    ?_⟩
  · cases p <;> simpa using ha
  · intro v hv
    apply hbd
    rcases List.mem_append.1 hv with h | h
    · exact List.mem_append.2 (Or.inl h)
    · rw [List.mem_singleton] at h
      subst h
      exact List.mem_append.2 (Or.inr List.mem_cons_self)
  · intro v hv
    simp only [List.map_cons, List.tail_cons, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [hwLayer_hwRefl, hwLayer_hwRefl]
    have := hr' u hu
    omega
  · simp [hwGlue, Function.comp_def]

private theorem hwTop {n : ℕ} {l : List HoneycombVertex} {a : HoneycombVertex}
    (hl : IsSAWList l) (ha : l.head? = some a) (hax : a.x = 0) (hay : a.y = 0)
    (hbd : ∀ v ∈ l.tail, hwLayer a < hwLayer v ∧ hwLayer v ≤ hwLayer a + (n + 1 : ℕ))
    (htop : ∃ v ∈ l, hwLayer v = hwLayer a + (n + 1 : ℕ)) :
    l ∈ hwImg hwGlue (hwGB (n + 1)) (hwHP n) := by
  have hlow : ∀ v ∈ l, hwLayer a ≤ hwLayer v ∧ hwLayer v ≤ hwLayer a + (n + 1 : ℕ) := by
    intro v hv
    rcases (hw_mem_iff ha).1 hv with rfl | hv'
    · omega
    · have := hbd v hv'
      omega
  obtain ⟨p, c, r, hlr, hc, -, hp, hrr, hg⟩ := hwCut hl ha hax hay hlow htop
  refine ⟨(p ++ [c], (c :: r).map (hwRefl c)), ⟨hp, ?_⟩, hg⟩
  obtain ⟨hr1, b, hb, hbx, hby, hb2⟩ := hrr
  refine ⟨hr1, b, hb, hbx, hby, fun v hv => ⟨hb2 v hv, ?_⟩⟩
  simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hb
  simp only [List.map_cons, List.tail_cons, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  subst hb
  rw [hwLayer_hwRefl, hwLayer_hwRefl]
  have hu' : u ∈ l.tail := by
    rw [hlr]
    exact hw_mem_tail_of_mem_right hu
  have := hbd u hu'
  omega

private theorem hwHP_succ_subset (n : ℕ) :
    hwHP (n + 1) ⊆ hwHP n ∪ hwImg hwGlue (hwGB (n + 1)) (hwHP n) := by
  rintro l ⟨hl, a, ha, hax, hay, hbd⟩
  by_cases htop : ∃ v ∈ l, hwLayer v = hwLayer a + (n + 1 : ℕ)
  · exact Set.mem_union_right _ (hwTop hl ha hax hay hbd htop)
  · refine Set.mem_union_left _ ⟨hl, a, ha, hax, hay, fun v hv => ?_⟩
    have h1 := hbd v hv
    have h2 : hwLayer v ≠ hwLayer a + (n + 1 : ℕ) := fun h =>
      htop ⟨v, List.mem_of_mem_tail hv, h⟩
    omega

private theorem hwHPi_subset :
    hwHPi ⊆ hwHP 0 ∪ ⋃ n, hwImg hwGlue (hwGB (n + 1)) (hwHP n) := by
  rintro l ⟨hl, a, ha, hax, hay, hlow⟩
  obtain ⟨c, hc, hmax⟩ := hw_exists_max (List.mem_of_mem_head? ha)
  by_cases hca : hwLayer c = hwLayer a
  · refine Set.mem_union_left _ ⟨hl, a, ha, hax, hay, fun v hv => ⟨hlow v hv, ?_⟩⟩
    have := hmax v (List.mem_of_mem_tail hv)
    omega
  · have hac : hwLayer a < hwLayer c := by
      rcases (hw_mem_iff ha).1 hc with rfl | hc'
      · exact absurd rfl hca
      · exact hlow c hc'
    refine Set.mem_union_right _ (Set.mem_iUnion.2 ⟨(hwLayer c - hwLayer a).toNat - 1, ?_⟩)
    apply hwTop hl ha hax hay
    · intro v hv
      have := hlow v hv
      have := hmax v (List.mem_of_mem_tail hv)
      omega
    · exact ⟨c, hc, by omega⟩

private theorem hwNHP_subset : hwNHP ⊆ ⋃ n, hwImg hwGlue (hwGB n) hwHPi := by
  rintro l ⟨hl, a, ha, hax, hay, hlow⟩
  obtain ⟨c, hc, hmax⟩ := hw_exists_max (List.mem_of_mem_head? ha)
  have hca := hlow c hc
  obtain ⟨p, c', r, -, -, -, hp, hr, hg⟩ := hwCut (n := (hwLayer c - hwLayer a).toNat) hl ha hax
    hay (fun v hv => ⟨hlow v hv, by have := hmax v hv; omega⟩) ⟨c, hc, by omega⟩
  exact Set.mem_iUnion.2 ⟨_, (p ++ [c'], (c' :: r).map (hwRefl c')), ⟨hp, hr⟩, hg⟩

private theorem hwSAWs_subset : hwSAWs ⊆ hwImg hwGlue2 hwHPi hwNHP := by
  rintro l ⟨hh, hl⟩
  obtain ⟨c, hc, hmax⟩ := hw_exists_max (List.mem_of_mem_head? hh)
  obtain ⟨p, c', r, rfl, hc', hp⟩ :=
    hw_first_occ (fun v => hwLayer v = hwLayer c) l ⟨c, hc, rfl⟩
  have hc'' : hwLayer c' = hwLayer c := hc'
  have hp' : ∀ u ∈ p, hwLayer u < hwLayer c' := fun u hu => by
    have h1 := hmax u (List.mem_append.2 (Or.inl hu))
    have h2 : ¬ hwLayer u = hwLayer c := hp u hu
    omega
  have hsaw1 : IsSAWList ((c' :: p.reverse).map (hwRefl c')) := by
    apply hwSAW_map
    have h := hwSAW_reverse (hwSAW_prefix hl)
    simpa using h
  refine ⟨((c' :: p.reverse).map (hwRefl c'), (c' :: r).map (hwRefl c')), ⟨?_, ?_⟩, ?_⟩
  · refine ⟨hsaw1, hwRefl c' c', by simp, by simp [hwRefl], by simp [hwRefl], fun v hv => ?_⟩
    simp only [List.map_cons, List.tail_cons, List.mem_map, List.mem_reverse] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [hwLayer_hwRefl, hwLayer_hwRefl]
    have := hp' u hu
    omega
  · refine ⟨hwSAW_map c' (hwSAW_suffix hl), hwRefl c' c', by simp, by simp [hwRefl],
      by simp [hwRefl], fun v hv => ?_⟩
    simp only [List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [hwLayer_hwRefl, hwLayer_hwRefl]
    have := hmax u (List.mem_append.2 (Or.inr hu))
    omega
  · have hlast : ((c' :: p.reverse).map (hwRefl c')).getLast?.getD origin =
        hwRefl c' origin := by
      cases p with
      | nil =>
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp
      | cons b p =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp [List.getLast?_cons]
    simp only [hwGlue2, hlast, hwRefl_hwRefl_origin]
    simp [Function.comp_def]

/-! ### Bridges -/

private theorem hw_one_lt_two_cos : 1 < 2 * Real.cos (Real.pi / 8) := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := Real.pi / 8) (y := Real.pi / 3)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at h
  linarith

private theorem hwCrit_pos : 0 < criticalActivity := by
  unfold criticalActivity
  exact inv_pos.2 (by linarith [hw_one_lt_two_cos])

private theorem hwCrit_lt_one : criticalActivity < 1 := by
  unfold criticalActivity
  exact inv_lt_one_of_one_lt₀ hw_one_lt_two_cos

private theorem hwBridge_length {h : ℕ} (p : BridgePath h) : 2 * h ≤ p.vertices.length := by
  obtain ⟨i, hi⟩ := p.terminal
  have := hwLayer_sub_lt_length p.connected _ (List.mem_of_getLast? hi) _
    (List.mem_of_mem_head? p.source)
  have h1 : hwLayer ⟨i, (h : ℤ) - 1, true⟩ = 2 * ((h : ℤ) - 1) + 1 := by simp [hwLayer]
  have h2 : hwLayer origin = 0 := by simp [hwLayer, origin]
  omega

/-- A strip bridge built from a walk with the right endpoints and layers. -/
private def hwMkBridge (h : ℕ) (L : List HoneycombVertex) (hL : IsSAWList L)
    (hh : L.head? = some origin) (y x : ℤ) (hlast : L.getLast? = some ⟨x, y, true⟩)
    (hy : (h : ℤ) = y + 1) (hbd : ∀ v ∈ L, 0 ≤ hwLayer v ∧ hwLayer v ≤ 2 * y + 1) :
    BridgePath h where
  vertices := L
  distinct := And.left hL
  connected := And.right hL
  source := hh
  terminal := ⟨x, by rw [hlast, show (h : ℤ) - 1 = y by omega]⟩
  inStrip := fun v hv => by
    have := hbd v hv
    have := hwLayer_bounds v
    omega

private theorem hw_prepend {l : List HoneycombVertex} {a e : HoneycombVertex}
    (hl : IsSAWList l) (ha : l.head? = some a) (hax : a.x = 0) (hay : a.y = 0)
    (he : l.getLast? = some e) (hbd : ∀ v ∈ l, hwLayer a ≤ hwLayer v ∧ hwLayer v ≤ hwLayer e) :
    ∃ L : List HoneycombVertex, IsSAWList L ∧ L.head? = some origin ∧ L.getLast? = some e ∧
      (∀ v ∈ L, 0 ≤ hwLayer v ∧ hwLayer v ≤ hwLayer e) ∧ (if a.side then L.tail else L) = l := by
  rcases a with ⟨ax, ay, sa⟩
  obtain rfl : ax = 0 := hax
  obtain rfl : ay = 0 := hay
  have hea := hbd e (List.mem_of_getLast? he)
  cases sa with
  | false =>
    have h0 : hwLayer ⟨0, 0, false⟩ = 0 := by simp [hwLayer]
    refine ⟨l, hl, ha, he, fun v hv => ?_, rfl⟩
    have := hbd v hv
    omega
  | true =>
    have h1 : hwLayer ⟨0, 0, true⟩ = 1 := by simp [hwLayer]
    have h0 : hwLayer origin = 0 := by simp [hwLayer, origin]
    have horig : origin ∉ l := fun h => by
      have := hbd origin h
      omega
    refine ⟨origin :: l, And.intro (List.nodup_cons.2 ⟨horig, And.left hl⟩)
      ((And.right hl).cons fun y hy => ?_), rfl, ?_, fun v hv => ?_, rfl⟩
    · have hy' : (⟨0, 0, true⟩ : HoneycombVertex) = y := Option.some.inj (ha.symm.trans hy)
      subst hy'
      exact ⟨0, by simp [step, origin]⟩
    · simp [List.getLast?_cons, he]
    · rcases List.mem_cons.1 hv with rfl | hv'
      · omega
      · have := hbd v hv'
        omega

private theorem hw_append {L : List HoneycombVertex} {e : HoneycombVertex} (hL : IsSAWList L)
    (hh : L.head? = some origin) (he : L.getLast? = some e)
    (hbd : ∀ v ∈ L, 0 ≤ hwLayer v ∧ hwLayer v ≤ hwLayer e) :
    ∃ L' : List HoneycombVertex, IsSAWList L' ∧ L'.head? = some origin ∧
      L'.getLast? = some ⟨e.x, e.y, true⟩ ∧
      (∀ v ∈ L', 0 ≤ hwLayer v ∧ hwLayer v ≤ 2 * e.y + 1) ∧
      (if e.side then L' else L'.dropLast) = L := by
  have he0 := hbd e (List.mem_of_getLast? he)
  cases hse : e.side with
  | true =>
    have h1 : hwLayer e = 2 * e.y + 1 := by simp [hwLayer, hse]
    have hfe : (⟨e.x, e.y, true⟩ : HoneycombVertex) = e := by
      rcases e with ⟨ex, ey, se⟩
      obtain rfl : se = true := hse
      rfl
    refine ⟨L, hL, hh, by rw [hfe]; exact he, fun v hv => ?_, rfl⟩
    have := hbd v hv
    omega
  | false =>
    have h1 : hwLayer e = 2 * e.y := by simp [hwLayer, hse]
    have h2 : hwLayer ⟨e.x, e.y, true⟩ = 2 * e.y + 1 := by simp [hwLayer]
    have hnot : ∀ v ∈ L, v ≠ ⟨e.x, e.y, true⟩ := fun v hv h => by
      have := hbd v hv
      rw [h] at this
      omega
    refine ⟨L ++ [⟨e.x, e.y, true⟩], And.intro (List.nodup_append.2 ⟨And.left hL,
        List.nodup_singleton _, fun v hv w hw => ?_⟩)
      ((And.right hL).append (List.isChain_singleton _) fun y hy w hw => ?_), ?_,
      List.getLast?_concat, fun v hv => ?_, by simp⟩
    · rw [List.mem_singleton] at hw
      rw [hw]
      exact hnot v hv
    · have hy' : e = y := Option.some.inj (he.symm.trans hy)
      have hw' : (⟨e.x, e.y, true⟩ : HoneycombVertex) = w := Option.some.inj hw
      subst hy' hw'
      exact ⟨0, by simp [step, hse]⟩
    · simp [hh]
    · rcases List.mem_append.1 hv with hv' | hv'
      · have := hbd v hv'
        omega
      · rw [List.mem_singleton] at hv'
        rw [hv', h2]
        omega

/-- The strip height of the bridge extending a bridge-like walk of span `n` with the given
start and end sides. -/
private def hwHgt (n : ℕ) (b1 b2 : Bool) : ℕ :=
  (n + (if b1 then 1 else 0) + (if b2 then 0 else 1) + 1) / 2

private theorem hwHgt_le (n : ℕ) (b1 b2 : Bool) : n ≤ 2 * hwHgt n b1 b2 := by
  unfold hwHgt
  split_ifs <;> omega

/-- Undo the extension of a bridge-like walk to a strip bridge. -/
private def hwTrim (b1 b2 : Bool) (L : List HoneycombVertex) : List HoneycombVertex :=
  if b1 then (if b2 then L else L.dropLast).tail else (if b2 then L else L.dropLast)

private theorem hwTrim_length (b1 b2 : Bool) (L : List HoneycombVertex) :
    L.length - 2 ≤ (hwTrim b1 b2 L).length := by
  unfold hwTrim
  cases b1 <;> cases b2 <;> simp <;> omega

private theorem hwGB_subset (n : ℕ) : hwGB n ⊆ ⋃ b : Bool × Bool,
    Set.range (fun p : BridgePath (hwHgt n b.1 b.2) => hwTrim b.1 b.2 p.vertices) := by
  rintro l ⟨hl, a, ha, hax, hay, hbd, e, he, hel⟩
  obtain ⟨L1, hL1, hL1h, hL1e, hL1b, hL1t⟩ := hw_prepend hl ha hax hay he
    (fun v hv => ⟨(hbd v hv).1, by have := (hbd v hv).2; omega⟩)
  obtain ⟨L, hL, hLh, hLe, hLb, hLt⟩ := hw_append hL1 hL1h hL1e hL1b
  have key : (2 * e.y + if e.side then 1 else 0) = (if a.side then 1 else 0) + (n : ℤ) := by
    have h := hel
    simp only [hwLayer, hay, mul_zero, zero_add] at h
    exact h
  have hgt : (hwHgt n a.side e.side : ℤ) = e.y + 1 := by
    unfold hwHgt
    revert key
    cases a.side <;> cases e.side <;> intro key <;> simp at key ⊢ <;> omega
  refine Set.mem_iUnion.2 ⟨(a.side, e.side), hwMkBridge _ L hL hLh e.y e.x hLe hgt hLb, ?_⟩
  change (if a.side then (if e.side then L else L.dropLast).tail
    else (if e.side then L else L.dropLast)) = l
  rw [hLt]
  exact hL1t

private theorem hwBridge_tsum_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < criticalActivity) (h : ℕ) :
    ∑' p : BridgePath h, ENNReal.ofReal x ^ (p.vertices.length - 3) ≤
      ENNReal.ofReal ((x⁻¹) ^ 3 * (x / criticalActivity) ^ (2 * h)) := by
  have hc := hwCrit_pos
  have hxl : x < 1 := hx1.trans hwCrit_lt_one
  have hr0 : 0 ≤ x / criticalActivity := div_nonneg hx0.le hc.le
  have hr1 : x / criticalActivity ≤ 1 := (div_le_one hc).2 hx1.le
  have hi0 : 0 ≤ (x⁻¹) ^ 3 := pow_nonneg (inv_nonneg.2 hx0.le) 3
  have hC0 : 0 ≤ (x⁻¹) ^ 3 * (x / criticalActivity) ^ (2 * h) := mul_nonneg hi0 (pow_nonneg hr0 _)
  have hterm : ∀ p : BridgePath h, ENNReal.ofReal x ^ (p.vertices.length - 3) ≤
      ENNReal.ofReal ((x⁻¹) ^ 3 * (x / criticalActivity) ^ (2 * h)) *
        ENNReal.ofReal (weight p) := by
    intro p
    have hL := hwBridge_length p
    rw [← ENNReal.ofReal_pow hx0.le, ← ENNReal.ofReal_mul hC0, weight]
    apply ENNReal.ofReal_le_ofReal
    generalize p.vertices.length = L at hL ⊢
    have e1 : x ^ (L - 3) * x ^ 3 ≤ x ^ L := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hx0.le hxl.le (by omega)
    have e2 : x ^ L = (x / criticalActivity) ^ L * criticalActivity ^ L := by
      rw [← mul_pow, div_mul_cancel₀ x hc.ne']
    have e3 : (x / criticalActivity) ^ L ≤ (x / criticalActivity) ^ (2 * h) :=
      pow_le_pow_of_le_one hr0 hr1 hL
    have key : (x⁻¹) ^ 3 * x ^ 3 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hx0.ne', one_pow]
    calc x ^ (L - 3) = (x⁻¹) ^ 3 * (x ^ (L - 3) * x ^ 3) := by
          rw [mul_left_comm, key, mul_one]
      _ ≤ (x⁻¹) ^ 3 * x ^ L := mul_le_mul_of_nonneg_left e1 hi0
      _ = (x⁻¹) ^ 3 * ((x / criticalActivity) ^ L * criticalActivity ^ L) := by rw [e2]
      _ ≤ (x⁻¹) ^ 3 * ((x / criticalActivity) ^ (2 * h) * criticalActivity ^ L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 (pow_nonneg hc.le _)) hi0
      _ = (x⁻¹) ^ 3 * (x / criticalActivity) ^ (2 * h) * criticalActivity ^ L := by ring
  calc ∑' p : BridgePath h, ENNReal.ofReal x ^ (p.vertices.length - 3)
      ≤ ∑' p : BridgePath h, ENNReal.ofReal ((x⁻¹) ^ 3 * (x / criticalActivity) ^ (2 * h)) *
          ENNReal.ofReal (weight p) := tsum_le_tsum hterm
    _ = ENNReal.ofReal ((x⁻¹) ^ 3 * (x / criticalActivity) ^ (2 * h)) *
          ∑' p : BridgePath h, ENNReal.ofReal (weight p) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((x⁻¹) ^ 3 * (x / criticalActivity) ^ (2 * h)) * 1 := by
        apply mul_le_mul' le_rfl
        rcases Nat.eq_zero_or_pos h with rfl | hh
        · have : IsEmpty (BridgePath 0) := ⟨fun p => by
            have := p.inStrip origin (List.mem_of_mem_head? p.source)
            simp [origin] at this⟩
          simp
        · obtain ⟨hs, hm⟩ := bridge_bound hh
          calc ∑' p : BridgePath h, ENNReal.ofReal (weight p)
              = ENNReal.ofReal (∑' p : BridgePath h, weight p) :=
                (ENNReal.ofReal_tsum_of_nonneg (fun p => pow_nonneg hc.le _) hs).symm
            _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hm
            _ = 1 := ENNReal.ofReal_one
    _ = _ := mul_one _

/-- The bound on the weight of bridge-like walks spanning `t` layers. -/
private noncomputable def hwBeta (x : ℝ) (t : ℕ) : ℝ :=
  4 * (x⁻¹) ^ 3 * (x / criticalActivity) ^ t

private theorem hwGB_tsum_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < criticalActivity) (n : ℕ) :
    ∑' l : hwGB n, hwWt (ENNReal.ofReal x) l ≤ ENNReal.ofReal (hwBeta x n) := by
  have hz1 : ENNReal.ofReal x ≤ 1 := ENNReal.ofReal_le_one.2 (hx1.trans hwCrit_lt_one).le
  have hr0 : 0 ≤ x / criticalActivity := div_nonneg hx0.le hwCrit_pos.le
  have hr1 : x / criticalActivity ≤ 1 := (div_le_one hwCrit_pos).2 hx1.le
  have hb : ∀ b : Bool × Bool, ∑' l : Set.range (fun p : BridgePath (hwHgt n b.1 b.2) =>
      hwTrim b.1 b.2 p.vertices), hwWt (ENNReal.ofReal x) l ≤
      ENNReal.ofReal ((x⁻¹) ^ 3 * (x / criticalActivity) ^ n) := by
    intro b
    calc _ ≤ ∑' p : BridgePath (hwHgt n b.1 b.2),
          hwWt (ENNReal.ofReal x) (hwTrim b.1 b.2 p.vertices) := tsum_range_le_tsum_comp _ _
      _ ≤ ∑' p : BridgePath (hwHgt n b.1 b.2), ENNReal.ofReal x ^ (p.vertices.length - 3) :=
          tsum_le_tsum fun p => pow_le_pow_of_le_one (by simp) hz1
            (by have := hwTrim_length b.1 b.2 p.vertices; omega)
      _ ≤ ENNReal.ofReal ((x⁻¹) ^ 3 * (x / criticalActivity) ^ (2 * hwHgt n b.1 b.2)) :=
          hwBridge_tsum_le hx0 hx1 _
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.2 hx0.le) 3)
          exact pow_le_pow_of_le_one hr0 hr1 (hwHgt_le n b.1 b.2)
  calc ∑' l : hwGB n, hwWt (ENNReal.ofReal x) l
      ≤ ∑' l : ⋃ b : Bool × Bool, Set.range (fun p : BridgePath (hwHgt n b.1 b.2) =>
          hwTrim b.1 b.2 p.vertices), hwWt (ENNReal.ofReal x) l :=
        tsum_mono_subtype _ (hwGB_subset n)
    _ ≤ ∑ b : Bool × Bool, ∑' l : Set.range (fun p : BridgePath (hwHgt n b.1 b.2) =>
          hwTrim b.1 b.2 p.vertices), hwWt (ENNReal.ofReal x) l :=
        tsum_iUnion_le _ _
    _ ≤ ∑ _b : Bool × Bool, ENNReal.ofReal ((x⁻¹) ^ 3 * (x / criticalActivity) ^ n) :=
        Finset.sum_le_sum fun b _ => hb b
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          nsmul_eq_mul, hwBeta, mul_assoc, ENNReal.ofReal_mul (p := 4) (by norm_num)]
        norm_num

/-! ### Summing over half-plane walks -/

private theorem hwHP_zero_le (z : ℝ≥0∞) : ∑' l : hwHP 0, hwWt z l ≤ 2 := by
  have hsub : hwHP 0 ⊆ Set.range (fun b : Bool => [(⟨0, 0, b⟩ : HoneycombVertex)]) := by
    rintro l ⟨-, ⟨ax, ay, s⟩, ha, hax, hay, hbd⟩
    obtain rfl : ax = 0 := hax
    obtain rfl : ay = 0 := hay
    have ht : l.tail = [] := List.eq_nil_iff_forall_not_mem.2 fun v hv => by
      have := hbd v hv
      omega
    refine ⟨s, ?_⟩
    rw [List.eq_cons_of_mem_head? ha, ht]
  calc ∑' l : hwHP 0, hwWt z l
      ≤ ∑' l : Set.range (fun b : Bool => [(⟨0, 0, b⟩ : HoneycombVertex)]), hwWt z l :=
        tsum_mono_subtype _ hsub
    _ ≤ ∑' b : Bool, hwWt z [(⟨0, 0, b⟩ : HoneycombVertex)] := tsum_range_le_tsum_comp _ _
    _ = 2 := by
        rw [tsum_fintype, Fintype.sum_bool]
        simp [hwWt, one_add_one_eq_two]

private theorem hwHP_succ_le (z : ℝ≥0∞) (n : ℕ) :
    ∑' l : hwHP (n + 1), hwWt z l ≤
      ∑' l : hwHP n, hwWt z l + (∑' l : hwGB (n + 1), hwWt z l) * ∑' l : hwHP n, hwWt z l :=
  calc ∑' l : hwHP (n + 1), hwWt z l
      ≤ ∑' l : (hwHP n ∪ hwImg hwGlue (hwGB (n + 1)) (hwHP n) : Set _), hwWt z l :=
        tsum_mono_subtype _ (hwHP_succ_subset n)
    _ ≤ _ := tsum_union_le _ _ _
    _ ≤ _ := add_le_add le_rfl
        (hw_tsum_glue_le z (fun _ h => hwGB_ne_nil h) (fun _ h => hwHP_ne_nil h))

private theorem hw_natCard_mul_le (α : Type*) (c : ℝ≥0∞) :
    (Nat.card α : ℝ≥0∞) * c ≤ ∑' _ : α, c := by
  rcases finite_or_infinite α with h | h
  · have := Fintype.ofFinite α
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  · simp [Nat.card_eq_zero_of_infinite]

private theorem hw_sawSum_le (z : ℝ≥0∞) :
    ∑' n, (sawCount n : ℝ≥0∞) * z ^ n ≤ ∑' l : hwSAWs, hwWt z l := by
  have h1 : ∀ n, (sawCount n : ℝ≥0∞) * z ^ n ≤ ∑' l : hwSAWn n, hwWt z l := by
    intro n
    calc (sawCount n : ℝ≥0∞) * z ^ n = (Nat.card (hwSAWn n) : ℝ≥0∞) * z ^ n := rfl
      _ ≤ ∑' _ : hwSAWn n, z ^ n := hw_natCard_mul_le _ _
      _ = ∑' l : hwSAWn n, hwWt z l := by
          refine tsum_congr fun l => ?_
          change z ^ n = z ^ ((l : List HoneycombVertex).length - 1)
          rw [l.2.1, Nat.add_sub_cancel]
  have hdisj : Pairwise (Function.onFun Disjoint hwSAWn) := by
    intro i j hij
    refine Set.disjoint_left.2 fun l hi hj => hij ?_
    have h1 := hi.1
    have h2 := hj.1
    omega
  calc ∑' n, (sawCount n : ℝ≥0∞) * z ^ n ≤ ∑' n, ∑' l : hwSAWn n, hwWt z l :=
        tsum_le_tsum h1
    _ = ∑' l : ⋃ n, hwSAWn n, hwWt z l := (tsum_iUnion_eq_tsum _ _ hdisj).symm
    _ ≤ ∑' l : hwSAWs, hwWt z l :=
        tsum_mono_subtype _ (Set.iUnion_subset fun n l hl => ⟨hl.2.1, hl.2.2⟩)

/-- **Convergence below the critical activity.** With $c_n$ = `sawCount n` and
$x_c = (2\cos(\pi/8))^{-1}$, the series $\sum_n c_n x^n$ converges for $0 < x < x_c$. Derived
here from `bridge_bound` by the Hammersley-Welsh bridge decomposition. -/
theorem summable_sawCount_of_lt {x : ℝ} (hx0 : 0 < x) (hx : x < criticalActivity) :
    Summable fun n ↦ (sawCount n : ℝ) * x ^ n := by
  have hr0 : 0 ≤ x / criticalActivity := div_nonneg hx0.le hwCrit_pos.le
  have hr1 : x / criticalActivity < 1 := (div_lt_one hwCrit_pos).2 hx
  have hβ0 : ∀ t, 0 ≤ hwBeta x t := fun t =>
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.2 hx0.le) 3)) (pow_nonneg hr0 t)
  have hβs : Summable (hwBeta x) := (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hβs' : Summable fun t => hwBeta x (t + 1) := (summable_nat_add_iff 1).2 hβs
  have hG := hwGB_tsum_le hx0 hx
  set z := ENNReal.ofReal x with hz
  have hP : ∀ n, ∑' l : hwHP n, hwWt z l ≤
      2 * ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range n, hwBeta x (t + 1))) := by
    intro n
    induction n with
    | zero => simpa using hwHP_zero_le z
    | succ n ih =>
      have hexp : (1 + hwBeta x (n + 1)) * Real.exp (∑ t ∈ Finset.range n, hwBeta x (t + 1)) ≤
          Real.exp (∑ t ∈ Finset.range (n + 1), hwBeta x (t + 1)) := by
        rw [Finset.sum_range_succ, Real.exp_add]
        have h1 := Real.add_one_le_exp (hwBeta x (n + 1))
        have h2 := Real.exp_pos (∑ t ∈ Finset.range n, hwBeta x (t + 1))
        nlinarith
      calc ∑' l : hwHP (n + 1), hwWt z l
          ≤ ∑' l : hwHP n, hwWt z l +
              (∑' l : hwGB (n + 1), hwWt z l) * ∑' l : hwHP n, hwWt z l := hwHP_succ_le z n
        _ = (1 + ∑' l : hwGB (n + 1), hwWt z l) * ∑' l : hwHP n, hwWt z l := by ring
        _ ≤ (1 + ENNReal.ofReal (hwBeta x (n + 1))) *
              (2 * ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range n, hwBeta x (t + 1)))) :=
            mul_le_mul' (add_le_add le_rfl (hG (n + 1))) ih
        _ = 2 * ENNReal.ofReal ((1 + hwBeta x (n + 1)) *
              Real.exp (∑ t ∈ Finset.range n, hwBeta x (t + 1))) := by
            rw [ENNReal.ofReal_mul (p := 1 + hwBeta x (n + 1)) (by linarith [hβ0 (n + 1)]),
              ENNReal.ofReal_add zero_le_one (hβ0 _), ENNReal.ofReal_one]
            ring
        _ ≤ 2 * ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range (n + 1), hwBeta x (t + 1))) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hexp)
  have hPK : ∀ n, ∑' l : hwHP n, hwWt z l ≤
      2 * ENNReal.ofReal (Real.exp (∑' t, hwBeta x (t + 1))) := fun n =>
    (hP n).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (hβs'.sum_le_tsum _ fun t _ => hβ0 _))))
  have hH : ∑' l : hwHPi, hwWt z l ≤ 2 + ENNReal.ofReal (∑' t, hwBeta x (t + 1)) *
      (2 * ENNReal.ofReal (Real.exp (∑' t, hwBeta x (t + 1)))) := by
    calc ∑' l : hwHPi, hwWt z l
        ≤ ∑' l : (hwHP 0 ∪ ⋃ n, hwImg hwGlue (hwGB (n + 1)) (hwHP n) : Set _), hwWt z l :=
          tsum_mono_subtype _ hwHPi_subset
      _ ≤ ∑' l : hwHP 0, hwWt z l +
            ∑' l : ⋃ n, hwImg hwGlue (hwGB (n + 1)) (hwHP n), hwWt z l :=
          tsum_union_le _ _ _
      _ ≤ 2 + ∑' n, ∑' l : hwImg hwGlue (hwGB (n + 1)) (hwHP n), hwWt z l :=
          add_le_add (hwHP_zero_le z) (tsum_iUnion_le_tsum _ _)
      _ ≤ 2 + ∑' n, ENNReal.ofReal (hwBeta x (n + 1)) *
            (2 * ENNReal.ofReal (Real.exp (∑' t, hwBeta x (t + 1)))) :=
          add_le_add le_rfl (tsum_le_tsum fun n =>
            (hw_tsum_glue_le z (fun _ h => hwGB_ne_nil h) (fun _ h => hwHP_ne_nil h)).trans
              (mul_le_mul' (hG (n + 1)) (hPK n)))
      _ = _ := by
          rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun t => hβ0 _) hβs']
  have hN : ∑' l : hwNHP, hwWt z l ≤
      ENNReal.ofReal (∑' t, hwBeta x t) * ∑' l : hwHPi, hwWt z l := by
    calc ∑' l : hwNHP, hwWt z l
        ≤ ∑' l : ⋃ n, hwImg hwGlue (hwGB n) hwHPi, hwWt z l :=
          tsum_mono_subtype _ hwNHP_subset
      _ ≤ ∑' n, ∑' l : hwImg hwGlue (hwGB n) hwHPi, hwWt z l :=
          tsum_iUnion_le_tsum _ _
      _ ≤ ∑' n, ENNReal.ofReal (hwBeta x n) * ∑' l : hwHPi, hwWt z l :=
          tsum_le_tsum fun n =>
            (hw_tsum_glue_le z (fun _ h => hwGB_ne_nil h) (fun _ h => hwHPi_ne_nil h)).trans
              (mul_le_mul' (hG n) le_rfl)
      _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg hβ0 hβs]
  have hS : ∑' l : hwSAWs, hwWt z l ≤
      (∑' l : hwHPi, hwWt z l) * ∑' l : hwNHP, hwWt z l :=
    (tsum_mono_subtype _ hwSAWs_subset).trans
      (hw_tsum_glue2_le z (fun _ h => hwHPi_ne_nil h) (fun _ h => hwNHP_ne_nil h))
  have hHfin : ∑' l : hwHPi, hwWt z l ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)⟩) hH
  have hNfin : ∑' l : hwNHP, hwWt z l ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHfin) hN
  have hSfin : ∑' l : hwSAWs, hwWt z l ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hHfin hNfin) hS
  have hsum : ∑' n, ENNReal.ofReal ((sawCount n : ℝ) * x ^ n) ≠ ⊤ := by
    have heq : ∀ n, ENNReal.ofReal ((sawCount n : ℝ) * x ^ n) = (sawCount n : ℝ≥0∞) * z ^ n := by
      intro n
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg (sawCount n)), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow hx0.le]
    simp_rw [heq]
    exact ne_top_of_le_ne_top hSfin (hw_sawSum_le z)
  refine (ENNReal.summable_toReal hsum).congr fun n => ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le n))

end Combinatorics.HoneycombSAW
