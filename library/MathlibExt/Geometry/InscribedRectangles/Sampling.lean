/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.TripleParity
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sampling continuous cylinders

A common fine parameter mesh separates all the pieces of disjoint cylinders. On a product
of three triangles either a spatial coordinate isolates one of the three images, or the
heights have a common strict minimum. Both statements hold on every sufficiently fine mesh.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Linking

open Set Filter Metric Topology

/-- The depth parameter runs from zero to two. The seam is at depth one. -/
def strip : Set (ℝ × ℝ) := Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1

/-- A continuously parametrized cylinder on `strip` with equal angular endpoints and two
boundary circles each repeating after half of a turn. -/
structure Track where
  atPoint : ℝ × ℝ → Space
  continuous : ContinuousOn atPoint strip
  seam : ∀ i, atPoint (i, 1) = atPoint (i, 0)
  twice : ∀ i, i = 0 ∨ i = 2 → ∀ j, atPoint (i, 1 / 2 + j) = atPoint (i, j)

namespace Track

private lemma compact : IsCompact strip := isCompact_Icc.prod isCompact_Icc

variable (P Q R : Track)

/-- The full image of the parametrization, including both end cores. -/
def carrier := P.atPoint '' strip

private lemma compact_carrier : IsCompact P.carrier := compact.image_of_continuousOn P.continuous

/-- Coordinates of a grid vertex at scale `n`. -/
def vertex (n i j : ℕ) : ℝ × ℝ := ((i : ℝ) / n, (j : ℝ) / ((n + n : ℕ) : ℝ))

private lemma top_depth {n : ℕ} (hn : 0 < n) : ((n + n : ℕ) : ℝ) / n = 2 := by
  rw [div_eq_iff (Nat.cast_pos.mpr hn).ne', Nat.cast_add, two_mul]

/-- Sample the depth and angular coordinates using `2n` equal intervals on each axis. -/
def grid (n : ℕ) (hn : 0 < n) : Cylinder where
  n := n + n
  m := n
  pt i j := P.atPoint (vertex n i j)
  seam i := by
    have h : ((n + n : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n + n by omega)).ne'
    simp only [vertex, div_self h, Nat.cast_zero, zero_div, P.seam]
  double i hi j := by
    have h : ((n + n : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n + n by omega)).ne'
    have ht : (n : ℝ) / ((n + n : ℕ) : ℝ) = 1 / 2 := by
      rw [div_eq_div_iff h (by norm_num), Nat.cast_add]; ring
    unfold vertex
    rw [Nat.cast_add n j, add_div, ht, P.twice]
    rcases hi with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (top_depth hn)

private lemma vertex_mem {n i j : ℕ} (hn : 0 < n) (hi : i ≤ n + n) (hj : j ≤ n + n) :
    vertex n i j ∈ strip := by
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩,
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩⟩
  · change (i : ℝ) / n ≤ 2
    rw [← top_depth hn]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)
  · exact (div_le_one (Nat.cast_pos.mpr (show 0 < n + n by omega))).mpr (Nat.cast_le.mpr hj)

private lemma patches {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      (P.grid n hn).Pieces (fun S ↦ ∃ x ∈ P.carrier, S ⊆ ball x ε) := by
  obtain ⟨δ, hδ, hu⟩ := uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous P.continuous) ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop (N+1)] with n hn hn'
  have hsmall (m : ℕ) (hm : n ≤ m) : 1 / (m : ℝ) < δ := by
    apply lt_of_le_of_lt _ hN
    apply div_le_div_of_nonneg_left zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) N])
    exact_mod_cast hn.trans hm
  let g := P.grid n hn'
  have mem {i j : ℕ} (hi : i ≤ n + n) (hj : j ≤ n + n) : g.pt i j ∈ P.carrier :=
    mem_image_of_mem _ (vertex_mem hn' hi hj)
  have near {i j k l : ℕ} (hi : i ≤ n + n) (hj : j ≤ n + n) (hk : k ≤ n + n) (hl : l ≤ n + n)
      (h₁ : k = i ∨ k = i+1) (h₂ : l = j ∨ l = j + 1) : g.pt k l ∈ ball (g.pt i j) ε := by
    apply mem_ball.mpr
    refine hu _ (vertex_mem hn' hk hl) _ (vertex_mem hn' hi hj) ?_
    rw [Prod.dist_eq]
    exact max_lt ((sample_near h₁).trans_lt (hsmall n le_rfl))
      ((sample_near h₂).trans_lt (hsmall (n + n) (by omega)))
  constructor
  · intro i hi j hj
    change i < n + n at hi
    have v := mem hi.le hj.le
    have f := near hi.le hj.le hi hj (Or.inr rfl) (Or.inr rfl)
    constructor
    · exact ⟨_, v, insert_subset (mem_ball_self hε) (insert_subset
        (near hi.le hj.le hi hj.le (Or.inr rfl) (Or.inl rfl)) (singleton_subset_iff.mpr f))⟩
    · exact ⟨_, v, insert_subset (mem_ball_self hε) (insert_subset
        (near hi.le hj.le hi.le hj (Or.inl rfl) (Or.inr rfl)) (singleton_subset_iff.mpr f))⟩
  · intro i hi j hj
    change i = 0 ∨ i = n + n at hi
    change j < n at hj
    have hi' : i ≤ n + n := by omega
    exact ⟨_, mem hi' (show j ≤ n + n by omega), insert_subset (mem_ball_self hε)
      (singleton_subset_iff.mpr (near hi' (by omega) hi' (by omega) (Or.inl rfl) (Or.inr rfl)))⟩

private lemma neighborhood_radius {E : Type} [MetricSpace E] {K : Set E} (hK : IsCompact K)
    (P : Set E → Prop) (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, P U) :
    ∃ δ > 0, ∀ x ∈ K, ∃ U, ball x δ ⊆ U ∧ P U := by
  let 𝒱 : Set (Set E) := {V | IsOpen V ∧ ∃ U, V ⊆ U ∧ P U}
  have hcov : K ⊆ ⋃₀ 𝒱 := by
    intro x hx
    obtain ⟨U, hu, hp⟩ := h _ hx
    exact mem_sUnion.mpr ⟨interior U, ⟨isOpen_interior, U, interior_subset, hp⟩,
      mem_interior_iff_mem_nhds.mpr hu⟩
  obtain ⟨δ, hδ, hb⟩ := lebesgue_number_lemma_of_metric_sUnion (c := 𝒱) hK
    (fun _ h ↦ h.1) hcov
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨V, ⟨_, U, hv, hp⟩, hs⟩ := hb _ hx
  exact ⟨U, hs.trans hv, hp⟩

private lemma pieces_mono {B : Cylinder} {f g : Set Space → Prop}
    (h : B.Pieces f) (k : ∀ S, f S → g S) : B.Pieces g := by
  exact ⟨fun i hi j hj ↦ ⟨k _ (h.1 i hi j hj).1, k _ (h.1 i hi j hj).2⟩,
    fun i hi j hj ↦ k _ (h.2 i hi j hj)⟩

/-- Disjoint compact cylinder images give separated grids at every sufficiently fine mesh. -/
theorem eventually_apart (h : Disjoint P.carrier Q.carrier) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, (P.grid n hn).Apart (Q.grid n hn) := by
  let test : Set (Space × Space) → Prop := fun U ↦ ∃ i,
    (∀ p ∈ U, p.1 i < p.2 i) ∨ (∀ p ∈ U, p.2 i < p.1 i)
  have hc := P.compact_carrier.prod Q.compact_carrier
  have loc : ∀ p ∈ P.carrier ×ˢ Q.carrier, ∃ U ∈ 𝓝 p, test U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hxy : x ≠ y := fun e ↦ Set.disjoint_left.mp h hx (e.symm ▸ hy)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    rcases hi.lt_or_gt with h₁ | h₂
    · refine ⟨{p | p.1 i < p.2 i}, ?_, i, Or.inl (fun _ h ↦ h)⟩
      exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h₁
    · refine ⟨{p | p.2 i < p.1 i}, ?_, i, Or.inr (fun _ h ↦ h)⟩
      exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h₂
  obtain ⟨δ, hδ, hu⟩ := neighborhood_radius hc test loc
  filter_upwards [P.patches hδ, Q.patches hδ] with n hp hq hn
  apply pieces_mono (hp hn)
  rintro S ⟨x, hx, hs⟩
  apply pieces_mono (hq hn)
  rintro T ⟨y, hy, ht⟩
  obtain ⟨U, hv, i, hi⟩ := hu (x,y) ⟨hx,hy⟩
  have e : S ×ˢ T ⊆ U := by
    intro p hst
    apply hv
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp (hs hst.1)) (mem_ball.mp (ht hst.2))
  exact ⟨i, hi.imp (fun l a ha b hb ↦ l (a,b) (e ⟨ha,hb⟩))
    (fun l a ha b hb ↦ l (a,b) (e ⟨ha,hb⟩))⟩

open Cylinder

private lemma open_both {f g u v : Triple → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hu : Continuous u) (hv : Continuous v) : IsOpen {q | f q < g q ∧ u q < v q} :=
  (isOpen_lt hf hg).inter (isOpen_lt hu hv)

private lemma local_order (u v w z : Triple → Space) (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) (hz : Continuous z) (p : Triple) (i : Fin 4)
    (h : (u p i < v p i ∧ w p i < z p i) ∨ (v p i < u p i ∧ z p i < w p i)) :
    ∃ U ∈ 𝓝 p, ∃ s : ℤ, ∀ q ∈ U, cut (u q - v q) i = s ∧ cut (w q - z q) i = s ∧
      cut (v q - u q) i = 1 - s ∧ cut (z q - w q) i = 1 - s := by
  rcases h with h | h
  · refine ⟨{q | u q i < v q i ∧ w q i < z q i}, ?_, 1, ?_⟩
    · refine IsOpen.mem_nhds ?_ h
      apply open_both <;> fun_prop
    · rintro q ⟨h₁, h₂⟩
      simp [cut, sub_neg, h₁, h₂, h₁.not_gt, h₂.not_gt]
  · refine ⟨{q | v q i < u q i ∧ z q i < w q i}, ?_, 0, ?_⟩
    · refine IsOpen.mem_nhds ?_ h
      apply open_both <;> fun_prop
    · rintro q ⟨h₁, h₂⟩
      simp [cut, sub_neg, h₁, h₂, h₁.not_gt, h₂.not_gt]

private lemma local_regular (p : Triple) (h₁ : p.1 ≠ p.2.1) (h₂ : p.1 ≠ p.2.2)
    (h₃ : p.2.1 ≠ p.2.2) : ∃ U ∈ 𝓝 p, ∀ V ⊆ U, Regular V := by
  let x := fun q : Triple ↦ q.1
  let y := fun q : Triple ↦ q.2.1
  let z := fun q : Triple ↦ q.2.2
  have hx : Continuous x := continuous_fst
  have hy : Continuous y := continuous_fst.comp continuous_snd
  have hz : Continuous z := continuous_snd.comp continuous_snd
  by_cases he : ∀ i : Fin 4, i < 3 → x p i = y p i ∧ y p i = z p i
  · have ne {a b : Space} (h : a ≠ b) (heq : ∀ i : Fin 4, i < 3 → a i = b i) : a 3 ≠ b 3 := by
      intro e
      apply h
      funext i
      by_cases hi : i < 3
      · exact heq i hi
      · rwa [show i = 3 by omega]
    have hxy := ne h₁ (fun i hi ↦ (he i hi).1)
    have hxz := ne h₂ (fun i hi ↦ (he i hi).1.trans (he i hi).2)
    have hyz := ne h₃ (fun i hi ↦ (he i hi).2)
    have low : (p.1 3 < p.2.1 3 ∧ p.1 3 < p.2.2 3) ∨
        (p.2.1 3 < p.1 3 ∧ p.2.1 3 < p.2.2 3) ∨
        (p.2.2 3 < p.1 3 ∧ p.2.2 3 < p.2.1 3) := by grind
    rcases low with h | h | h
    · refine ⟨{q | q.1 3 < q.2.1 3 ∧ q.1 3 < q.2.2 3}, ?_, fun V hv ↦ .inl (fun _ hq ↦ hv hq)⟩
      refine IsOpen.mem_nhds ?_ h
      apply open_both <;> fun_prop
    · refine ⟨{q | q.2.1 3 < q.1 3 ∧ q.2.1 3 < q.2.2 3}, ?_,
        fun V hv ↦ .inr (.inl (fun _ hq ↦ hv hq))⟩
      refine IsOpen.mem_nhds ?_ h
      apply open_both <;> fun_prop
    · refine ⟨{q | q.2.2 3 < q.1 3 ∧ q.2.2 3 < q.2.1 3}, ?_,
        fun V hv ↦ .inr (.inr (.inl (fun _ hq ↦ hv hq)))⟩
      refine IsOpen.mem_nhds ?_ h
      apply open_both <;> fun_prop
  · obtain ⟨i, hi⟩ := not_forall.mp he
    obtain ⟨hi, hne⟩ := not_imp.mp hi
    have e : ((x p i < y p i ∧ x p i < z p i) ∨ (y p i < x p i ∧ z p i < x p i)) ∨
        ((x p i < y p i ∧ z p i < y p i) ∨ (y p i < x p i ∧ y p i < z p i)) ∨
        ((x p i < z p i ∧ y p i < z p i) ∨ (z p i < x p i ∧ z p i < y p i)) := by grind
    rcases e with e | e | e
    · obtain ⟨U, hu, s, hs⟩ := local_order x y x z hx hy hx hz p i e
      exact ⟨U, hu, fun _ hv ↦ .inr (.inr (.inr ⟨i, hi, s, .inl (fun q hq ↦ hs q (hv hq))⟩))⟩
    · obtain ⟨U, hu, s, hs⟩ := local_order x y z y hx hy hz hy p i e
      exact ⟨U, hu, fun _ hv ↦ .inr (.inr (.inr
        ⟨i, hi, s, .inr (.inl (fun q hq ↦ hs q (hv hq)))⟩))⟩
    · obtain ⟨U, hu, s, hs⟩ := local_order x z y z hx hz hy hz p i e
      exact ⟨U, hu, fun _ hv ↦ .inr (.inr (.inr
        ⟨i, hi, s, .inr (.inr (fun q hq ↦ hs q (hv hq)))⟩))⟩

/-- Three pairwise disjoint cylinder images have regular triangle products on all
sufficiently fine grids. -/
theorem eventually_regular (hpq : Disjoint P.carrier Q.carrier)
    (hpr : Disjoint P.carrier R.carrier) (hqr : Disjoint Q.carrier R.carrier) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      (P.grid n hn).RegularFaces (Q.grid n hn) (R.grid n hn) := by
  have hc := P.compact_carrier.prod (Q.compact_carrier.prod R.compact_carrier)
  obtain ⟨δ, hδ, hu⟩ := neighborhood_radius hc (fun U ↦ ∀ V ⊆ U, Regular V)
    (fun p hp ↦ local_regular p (fun e ↦ Set.disjoint_left.mp hpq hp.1 (e.symm ▸ hp.2.1))
      (fun e ↦ Set.disjoint_left.mp hpr hp.1 (e.symm ▸ hp.2.2))
      (fun e ↦ Set.disjoint_left.mp hqr hp.2.1 (e.symm ▸ hp.2.2)))
  filter_upwards [P.patches hδ, Q.patches hδ, R.patches hδ] with n hp hq hr hn
  suffices h : (P.grid n hn).Pieces (fun S ↦ (Q.grid n hn).Pieces
      (fun T ↦ (R.grid n hn).Pieces (fun U ↦ Regular (S ×ˢ T ×ˢ U)))) by
    have reduce {S : Set Space} (hS : (Q.grid n hn).Pieces
        (fun T ↦ (R.grid n hn).Pieces (fun U ↦ Regular (S ×ˢ T ×ˢ U)))) :
        (Q.grid n hn).Faces (fun a b c ↦ (R.grid n hn).Faces (fun x y z ↦
          Regular (S ×ˢ {a,b,c} ×ˢ {x,y,z}))) :=
      fun i hi j hj ↦ ⟨(hS.1 i hi j hj).1.1, (hS.1 i hi j hj).2.1⟩
    exact fun i hi j hj ↦ ⟨reduce (h.1 i hi j hj).1, reduce (h.1 i hi j hj).2⟩
  apply pieces_mono (hp hn)
  rintro S ⟨x,hx,hs⟩
  apply pieces_mono (hq hn)
  rintro T ⟨y,hy,ht⟩
  apply pieces_mono (hr hn)
  rintro U ⟨z,hz,hv⟩
  obtain ⟨V, he, h⟩ := hu (x,y,z) ⟨hx,hy,hz⟩
  apply h
  intro p hst
  apply he
  simp only [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨mem_ball.mp (hs hst.1), mem_ball.mp (ht hst.2.1), mem_ball.mp (hv hst.2.2)⟩

/-- The upper half of `P` is the band at phase `x`, and its lower half is at nonpositive
height. The formulas use every real angular representative. -/
def Closes (B : Bands) (x : ℝ) : Prop :=
  (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P.atPoint (1 + u, t) = B.point x u t) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P.atPoint (u, t) 3 ≤ 0

private lemma endpoint {B : Bands} {x : ℝ} (h : P.Closes B x) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (P.grid n hn).pt (n + n) k = B.point x 1 (((k : ℝ) / n) / 2) := by
  have h₀ : (k : ℝ) / ((n + n : ℕ) : ℝ) = ((k : ℝ) / n) / 2 := by
    rw [div_div, Nat.cast_add, mul_two]
  simp only [grid, vertex, top_depth hn, h₀]
  simpa only [one_add_one_eq_two] using h.1 1 ⟨zero_le_one, le_rfl⟩ (((k : ℝ) / n) / 2)

private def sq (f : ℕ → ℕ → Space) (a b : Space) (i j : ℕ) : ℤ :=
  prism crossing a b (f i j) (f (i+1) j) (f (i+1) (j+1)) -
    prism crossing a b (f i j) (f i (j+1)) (f (i+1) (j+1))

private lemma below (a b : Space) (f : ℕ → ℕ → Space) (i j : ℕ) (h : f i j 3 ≤ a 3) :
    sq f a b i j = 0 := by
  have hz : cut (a - f i j) 3 = 0 := by simp [cut, sub_neg, h.not_gt]
  simp only [sq, prism, crossing, hz, zero_mul, sub_zero, add_zero]

private lemma grid_slice (g : ℕ → ℕ → Space) (u : ℕ → Space) (n k : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + n), sq g (u k) (u (k + 1)) i j =
      sweep₂ (n + n) (sweep₃ n (pull (fun p : ℕ × ℕ × ℕ ↦ u p.2.2 - g p.1 p.2.1))) k (k + 1) := by
  rw [Finset.sum_comm]
  simp only [sweep₂, sweep₃, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [sq, prism, pull]
  abel

private lemma upper_block {B : Bands} {y : ℝ} (h : Q.Closes B y) {n : ℕ} (hn : 0 < n)
    (u : ℕ → Space) (k : ℕ) (hu : 0 ≤ u k 3) :
    (Q.grid n hn).trace crossing (u k) (u (k + 1)) =
      sweep₂ (n + n) (sweep₃ n (pull (fun p : ℕ × ℕ × ℕ ↦ u p.2.2 -
        B.point y (p.1 / (n : ℝ)) (p.2.1 / ((n + n : ℕ) : ℝ))))) k (k + 1) := by
  let g := fun i j : ℕ ↦ B.point y (i / (n : ℝ)) (j / ((n + n : ℕ) : ℝ))
  let f := (Q.grid n hn).pt
  have hmem (i : ℕ) (hi : i ≤ n) : (i : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hi)⟩
  have hf (i : ℕ) (hi : i ≤ n) (j : ℕ) : f (n+i) j = g i j := by
    dsimp only [f, grid, vertex, g]
    rw [Nat.cast_add n i, add_div, div_self (Nat.cast_pos.mpr hn).ne', h.1 _ (hmem i hi)]
  have hz : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + n), sq f (u k) (u (k + 1)) i j = 0 := by
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
      below _ _ _ _ _ ((h.2 _ (hmem i (Finset.mem_range.mp hi).le) _).trans hu)
  change ∑ i ∈ Finset.range (n + n), ∑ j ∈ Finset.range (n + n), sq f (u k) (u (k + 1)) i j = _
  rw [Finset.sum_range_add, hz, zero_add, ← grid_slice g u n k]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hi' := Finset.mem_range.mp hi
  simp only [sq, Nat.add_assoc, hf i hi'.le, hf (i+1) hi']

/-- In a pair of closed tracks the upper core period is the positive band linking sum,
with the same sampling size on both tracks and on the band. -/
theorem upper_period {B : Bands} {x y : ℝ} (p : P.Closes B x) (q : Q.Closes B y)
    {n : ℕ} (hn : 0 < n) :
    (P.grid n hn).period (P.grid n hn).n (Q.grid n hn).flux = B.linking n x y := by
  let u := fun k : ℕ ↦ B.point x 1 (((k : ℝ) / n) / 2)
  unfold Bands.linking link
  rw [Int.cast_sum]
  change ∑ k ∈ Finset.range n, (Q.grid n hn).flux ((P.grid n hn).pt (n + n) k)
    ((P.grid n hn).pt (n + n) (k + 1)) = _
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [P.endpoint p hn, P.endpoint p hn]
  exact congrArg Int.cast (Q.upper_block q hn u k (B.high _ _).le)

end Track

namespace Cylinder

open Finset

/-- Sign cochain in projection onto three-space. The first coordinate of the first
vertex must be negative, then the other two signs must change on successive edges. -/
def planar (a b c : Space) : ℤ :=
  cut a 0 * (cut b 1 - cut a 1) * (cut c 2 - cut b 2)

/-- Projected comparison on an edge pair, triangulating the parameter square. -/
def square (a b p q : Space) : ℤ :=
  planar (a-p) (b-p) (b-q) - planar (a-p) (a-q) (b-q)

/-- Mod-two crossing sum of the lower core of `P` with the full row `i` of `Q` in
projection onto the three spatial coordinates. -/
def contour (P Q : Cylinder) (i : ℕ) : ZMod 2 :=
  Int.cast (∑ k ∈ range P.m, ∑ j ∈ range (Q.m + Q.m),
    square (P.pt 0 k) (P.pt 0 (k+1)) (Q.pt i j) (Q.pt i (j+1)))

private def shadow (a p q r : Space) : ℤ := planar (a-p) (a-q) (a-r)

private lemma projected (a b p q r : Space) (h : a 3 < p 3) :
    prism crossing a b p q r = shadow b p q r - shadow a p q r - cob (square a b) p q r := by
  have ht : cut (a - p) 3 = 1 := by simp [cut, sub_neg, h]
  simp only [prism, crossing, ht, shadow, cob, square, planar]
  ring

private def layer (Q : Cylinder) (i : ℕ) (w : C₂ Space) : ℤ :=
  ∑ j ∈ range (Q.m + Q.m), (w (Q.pt i j) (Q.pt (i+1) j) (Q.pt (i+1) (j+1)) -
    w (Q.pt i j) (Q.pt i (j+1)) (Q.pt (i+1) (j+1)))

private def edgeRow (Q : Cylinder) (a b : Space) (i : ℕ) :=
  ∑ j ∈ range (Q.m + Q.m), square a b (Q.pt i j) (Q.pt i (j+1))

private lemma layer_step (Q : Cylinder) (i : ℕ) (a b : Space)
    (h : ∀ j < Q.m + Q.m, a 3 < Q.pt i j 3) :
    Q.layer i (prism crossing a b) = Q.layer i (shadow b) - Q.layer i (shadow a) +
      (Q.edgeRow a b i - Q.edgeRow a b (i+1)) := by
  let f := fun j ↦ square a b (Q.pt i j) (Q.pt (i+1) j)
  have hz : f (Q.m+Q.m) - f 0 = 0 := by simp [f, Q.seam]
  rw [← sub_zero (Q.layer i (prism crossing a b)), ← hz, ← sum_range_sub f]
  simp only [layer, edgeRow, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [projected _ _ _ _ _ (h j (mem_range.mp hj)), projected _ _ _ _ _ (h j (mem_range.mp hj))]
  dsimp only [f, cob]
  abel

private lemma layer_zero (Q : Cylinder) (i : ℕ) (a b : Space)
    (h : ∀ j < Q.m + Q.m, ¬ a 3 < Q.pt i j 3) : Q.layer i (prism crossing a b) = 0 := by
  refine sum_eq_zero fun j hj ↦ ?_
  have hz : cut (a - Q.pt i j) 3 = 0 := by simp [cut, sub_neg, h j (mem_range.mp hj)]
  simp only [prism, crossing, hz, zero_mul, sub_zero, add_zero]

private lemma contour_doubled (P Q : Cylinder) (i : ℕ) (hi : i = 0 ∨ i = Q.n) :
    P.contour Q i = 0 := by
  unfold contour
  rw [Int.cast_sum]
  apply sum_eq_zero
  intro k _
  rw [sum_range_add]
  simp only [Nat.add_assoc, Q.double i hi, Int.cast_add]
  rw [CharTwo.add_self_eq_zero]

/-- If at every layer `i < Q.n` each lower-core sample of `P` is strictly below each
starting row sample of `Q` precisely when `l ≤ i`, with `l ≤ Q.n`, the core period
equals the projected crossing sum at row `l`. -/
theorem lower_period_at (P Q : Cylinder) {l : ℕ} (hl : l ≤ Q.n)
    (h : ∀ i < Q.n, ∀ j < Q.m + Q.m, ∀ k < P.m, P.pt 0 k 3 < Q.pt i j 3 ↔ l ≤ i) :
    P.period 0 Q.flux = P.contour Q l := by
  have step (i : ℕ) (hi : i < Q.n) :
      Int.cast (∑ k ∈ range P.m, Q.layer i (prism crossing (P.pt 0 k) (P.pt 0 (k+1)))) =
      if l ≤ i then P.contour Q i - P.contour Q (i+1) else 0 := by
    split_ifs with hl'
    · let f := fun k ↦ Q.layer i (shadow (P.pt 0 k))
      have hs : (∑ k ∈ range P.m, (f (k+1) - f k)) = 0 := by
        have e : P.pt 0 P.m = P.pt 0 0 := by simpa using P.double 0 (Or.inl rfl) 0
        rw [sum_range_sub, show f P.m = f 0 by simp only [f, e], sub_self]
      unfold contour
      rw [← Int.cast_sub, ← zero_add (_ - _ : ℤ), ← hs, ← sum_sub_distrib, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun k hk ↦ layer_step Q i _ _ fun j hj ↦
        (h i hi j hj k (mem_range.mp hk)).mpr hl'
    · rw [Int.cast_sum]
      exact sum_eq_zero fun k hk ↦ by
        rw [layer_zero Q i _ _ (fun j hj ↦ mt (h i hi j hj k (mem_range.mp hk)).mp hl'),
          Int.cast_zero]
  let f := fun i ↦ P.contour Q (max l i)
  have tel : (∑ i ∈ range Q.n, (f i - f (i+1))) = P.contour Q l := by
    rw [sum_sub_distrib, ← neg_sub, ← sum_sub_distrib, sum_range_sub]
    simp only [f, max_eq_right hl, max_eq_left (Nat.zero_le _),
      contour_doubled _ _ _ (Or.inr rfl), zero_sub, neg_neg]
  refine Eq.trans ?_ tel
  change (∑ k ∈ range P.m, Int.cast (∑ i ∈ range Q.n,
    Q.layer i (prism crossing (P.pt 0 k) (P.pt 0 (k+1))))) = _
  rw [← Int.cast_sum, sum_comm, Int.cast_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [step i (mem_range.mp hi)]
  unfold f
  split_ifs with e
  · rw [max_eq_right e, max_eq_right (by omega : l ≤ i+1)]
  · rw [max_eq_left (by omega : i ≤ l), max_eq_left (by omega : i+1 ≤ l), sub_self]

/-- A lower core lying strictly below every starting row of the other cylinder's layers
has zero period. -/
theorem lower_period_zero (P Q : Cylinder)
    (h : ∀ i < Q.n, ∀ j < Q.m + Q.m, ∀ k < P.m, P.pt 0 k 3 < Q.pt i j 3) :
    P.period 0 Q.flux = 0 := by
  rw [lower_period_at P Q (Nat.zero_le Q.n) (fun i hi j hj k hk ↦
    iff_of_true (h i hi j hj k hk) (Nat.zero_le i)), contour_doubled _ _ _ (Or.inl rfl)]

end Cylinder

end MathlibExt.Geometry.InscribedRectangles.Linking
