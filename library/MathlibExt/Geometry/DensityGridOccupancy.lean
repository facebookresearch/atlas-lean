/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PointSetDensity
public import MathlibExt.Geometry.TwoD
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Occupancy of square cells by separated sites

The open disks of radius $1/2$ about the sites are disjoint. For small cells we clip their union
to a square with a quarter-unit margin. Only sites close to an edge contribute to the area beyond
that edge; two rectangles suffice to bound each protruding circular cap.
-/

noncomputable section

namespace EuclideanSpace

open MeasureTheory Set Metric

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- A signed normal coordinate lets one estimate all four sides in the same way.
private def signed (s : Bool) (x : ℝ) : ℝ := if s then x else -x

private def rect (i : Fin 2) (s : Bool) (a b c d : ℝ) : Set Plane :=
  {x | signed s (x i) ∈ Icc a b ∧ x i.rev ∈ Icc c d}

private theorem rect_area (i : Fin 2) (s : Bool) {a b c d : ℝ} (hab : a ≤ b) :
    volume (rect i s a b c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  let lo : Fin 2 → ℝ := fun j => if j = i then (if s then a else -b) else c
  let hi : Fin 2 → ℝ := fun j => if j = i then (if s then b else -a) else d
  have hrect : rect i s a b c d = WithLp.ofLp ⁻¹' Icc lo hi := by
    ext x
    change (_ ∧ _) ↔ (∀ j, lo j ≤ x j) ∧ (∀ j, x j ≤ hi j)
    fin_cases i <;> cases s <;>
      simp [lo, hi, signed, Fin.forall_fin_two, Set.mem_Icc, neg_le, le_neg] <;> tauto
  rw [hrect, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_two,
    ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
  fin_cases i <;> cases s <;> simp [lo, hi, sub_eq_add_neg, add_comm, mul_comm]

private theorem dist_sq_signed (i : Fin 2) (s : Bool) (x p : Plane) :
    dist x p ^ 2 = (signed s (x i) - signed s (p i)) ^ 2 + (x i.rev - p i.rev) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> cases s <;> simp [signed, Real.dist_eq, sq_abs] <;> ring

-- The rectangles covering one cap have thickness 1/8 and widths 7/8 and 2/3.
private def cap (i : Fin 2) (s : Bool) (e t : ℝ) : Set Plane :=
  rect i s (e + 1 / 4) (e + 3 / 8) (t - 7 / 16) (t + 7 / 16) ∪
    rect i s (e + 3 / 8) (e + 1 / 2) (t - 1 / 3) (t + 1 / 3)

private theorem cap_area (i : Fin 2) (s : Bool) (e t : ℝ) :
    volume (cap i s e t) ≤ ENNReal.ofReal (37 / 192) := by
  refine (measure_union_le _ _).trans ?_
  rw [rect_area i s (by linarith : e + 1 / 4 ≤ e + 3 / 8),
    rect_area i s (by linarith : e + 3 / 8 ≤ e + 1 / 2)]
  ring_nf
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem mem_cap {i : Fin 2} {s : Bool} {x p : Plane} {e : ℝ}
    (hx : x ∈ ball p (1 / 2)) (hp : signed s (p i) ≤ e) (he : e + 1 / 4 < signed s (x i)) :
    e - 1 / 4 ≤ signed s (p i) ∧ x ∈ cap i s e (p i.rev) := by
  have hd := (sq_lt_sq₀ dist_nonneg (by norm_num)).mpr (mem_ball.mp hx)
  rw [dist_sq_signed i s] at hd
  let u := signed s (x i) - signed s (p i)
  let v := x i.rev - p i.rev
  change u ^ 2 + v ^ 2 < _ at hd
  have hu : u < 1 / 2 := by
    by_contra! hn
    linarith [(sq_le_sq₀ (by norm_num) (by linarith)).2 hn, sq_nonneg v]
  have hv {a b : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (hb : 0 ≤ b) (hab : 1 / 4 ≤ a ^ 2 + b ^ 2) :
      |v| ≤ b := by
    rw [← sq_le_sq₀ (abs_nonneg v) hb, sq_abs]
    linarith [(sq_le_sq₀ ha (ha.trans hau)).2 hau]
  dsimp [u] at hu
  refine ⟨by linarith, ?_⟩
  by_cases hmid : signed s (x i) ≤ e + 3 / 8
  · have ht := abs_le.mp (hv (a := 1 / 4) (by norm_num) (by dsimp [u]; linarith)
      (b := 7 / 16) (by norm_num) (by norm_num))
    exact Or.inl ⟨⟨he.le, hmid⟩, by dsimp [v] at ht; constructor <;> linarith [ht.1, ht.2]⟩
  · have ht := abs_le.mp (hv (a := 3 / 8) (by norm_num) (by dsimp [u]; linarith)
      (b := 1 / 3) (by norm_num) (by norm_num))
    exact Or.inr ⟨⟨by linarith, by linarith⟩,
      by dsimp [v] at ht; constructor <;> linarith [ht.1, ht.2]⟩

private def edge (o : Fin 2 → ℝ) (L : ℝ) (i : Fin 2) (s : Bool) : ℝ :=
  if s then o i + L else -o i

private def square (o : Fin 2 → ℝ) (L t : ℝ) : Set Plane :=
  rect 0 true (o 0 - t) (o 0 + L + t) (o 1 - t) (o 1 + L + t)

private theorem mem_square {x : Plane} {o : Fin 2 → ℝ} {L t : ℝ} :
    x ∈ square o L t ↔ ∀ i s, signed s (x i) ≤ edge o L i s + t := by
  simp only [Bool.forall_bool, Fin.forall_fin_two]
  change ((_ ≤ x 0 ∧ x 0 ≤ _) ∧ _ ≤ x 1 ∧ x 1 ≤ _) ↔
    ((-x 0 ≤ -o 0 + t ∧ x 0 ≤ o 0 + L + t) ∧ -x 1 ≤ -o 1 + t ∧ x 1 ≤ o 1 + L + t)
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

private theorem square_area (o : Fin 2 → ℝ) {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) :
    volume (square o L t) = ENNReal.ofReal ((L + 2 * t) ^ 2) := by
  unfold square
  rw [rect_area _ _ (by linarith)]
  congr 1
  ring

private def band (P : Finset Plane) (i : Fin 2) (s : Bool) (e : ℝ) : Finset Plane :=
  P.filter fun p => e - 1 / 4 ≤ signed s (p i)

-- A strip of depth 1/4 admits at most one site per longitudinal bin of width 24/25:
-- the squared diagonal of such a bin is strictly less than one.
private theorem band_card {P : Finset Plane} {o : Fin 2 → ℝ} {L : ℝ} {m : ℕ}
    (hsep : (P : Set Plane).Pairwise fun p q => 1 ≤ dist p q)
    (hbox : ∀ p ∈ P, ∀ j, p j ∈ Icc (o j) (o j + L)) (hL : L < m * (24 / 25 : ℝ))
    (i : Fin 2) (s : Bool) : (band P i s (edge o L i s)).card ≤ m := by
  let z (p : Plane) := (p i.rev - o i.rev) * (25 / 24)
  let idx (p : Plane) := ⌊z p⌋₊
  have hz (p : Plane) (hp : p ∈ P) : 0 ≤ z p := by
    dsimp [z]
    linarith [(hbox p hp i.rev).1]
  have hbounds (p : Plane) (hp : p ∈ band P i s (edge o L i s)) :
      signed s (p i) ∈ Icc (edge o L i s - 1 / 4) (edge o L i s) := by
    obtain ⟨hpP, hlo⟩ := Finset.mem_filter.mp hp
    exact ⟨hlo, by cases s <;> simp [signed, edge, (hbox p hpP i).1, (hbox p hpP i).2]⟩
  rw [← Finset.card_range m]
  apply Finset.card_le_card_of_injOn idx
  · intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    apply Finset.mem_range.mpr
    apply (Nat.floor_lt (hz p hpP)).2
    dsimp [z]
    linarith [(hbox p hpP i.rev).2]
  · intro p hp q hq heq
    have hpP := (Finset.mem_filter.mp hp).1
    have hqP := (Finset.mem_filter.mp hq).1
    by_contra hne
    have hd := (sq_le_sq₀ (by norm_num) dist_nonneg).2 (hsep hpP hqP hne)
    rw [dist_sq_signed i s] at hd
    have hnormal : (signed s (p i) - signed s (q i)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [(hbounds p hp).1, (hbounds q hq).2])
        (by linarith [(hbounds p hp).2, (hbounds q hq).1])
    have hfloor : (idx p : ℝ) = idx q := by exact_mod_cast heq
    have hclose (r : Plane) (hr : r ∈ P) : (idx r : ℝ) ≤ z r ∧ z r < idx r + 1 :=
      ⟨Nat.floor_le (hz r hr), Nat.lt_floor_add_one _⟩
    have hdiff : (p i.rev - q i.rev) ^ 2 ≤ (24 / 25 : ℝ) ^ 2 := by
      have hpz := hclose p hpP
      have hqz := hclose q hqP
      dsimp [z] at hpz hqz
      exact sq_le_sq' (by linarith [hpz.1, hqz.2]) (by linarith [hpz.2, hqz.1])
    linarith

private def disks (P : Finset Plane) : Set Plane := ⋃ p ∈ P, ball p (1 / 2)

private theorem disks_area {P : Finset Plane}
    (hsep : (P : Set Plane).Pairwise fun p q => 1 ≤ dist p q) :
    volume (disks P) = ENNReal.ofReal (P.card * (Real.pi / 4)) := by
  have hd : (P : Set Plane).PairwiseDisjoint (fun p => ball p (1 / 2)) := by
    intro p hp q hq hpq
    apply Set.disjoint_left.mpr
    intro x hxp hxq
    linarith [dist_triangle_left p q x, mem_ball.mp hxp, mem_ball.mp hxq, hsep hp hq hpq,
      dist_comm x p, dist_comm x q]
  have hball (p : Plane) : volume (ball p (1 / 2)) = ENNReal.ofReal (Real.pi / 4) := by
    rw [volume_ball_fin_two, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [disks, measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
  simp only [hball, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

private theorem signed_le_edge {o : Fin 2 → ℝ} {L : ℝ} {p : Plane} {i : Fin 2}
    (h : p i ∈ Icc (o i) (o i + L)) (s : Bool) : signed s (p i) ≤ edge o L i s := by
  cases s <;> simp [signed, edge, h.1, h.2]

private theorem disks_subset {P : Finset Plane} {o : Fin 2 → ℝ} {L : ℝ}
    (hbox : ∀ p ∈ P, ∀ j, p j ∈ Icc (o j) (o j + L)) : disks P ⊆ square o L (1 / 2) := by
  intro x hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
  apply mem_square.mpr
  intro i s
  have hd := (sq_lt_sq₀ dist_nonneg (by norm_num)).2 (mem_ball.mp hxp)
  rw [dist_sq_signed i s] at hd
  by_contra! hn
  have hg : 1 / 2 ≤ signed s (x i) - signed s (p i) := by
    linarith [signed_le_edge (hbox p hp i) s]
  linarith [(sq_le_sq₀ (by norm_num) (by linarith)).2 hg, sq_nonneg (x i.rev - p i.rev)]

private def sideCaps (P : Finset Plane) (o : Fin 2 → ℝ) (L : ℝ) (d : Fin 2 × Bool) : Set Plane :=
  ⋃ p ∈ band P d.1 d.2 (edge o L d.1 d.2), cap d.1 d.2 (edge o L d.1 d.2) (p d.1.rev)

private theorem clipped_area {P : Finset Plane} {o : Fin 2 → ℝ} {L : ℝ} {m : ℕ}
    (hsep : (P : Set Plane).Pairwise fun p q => 1 ≤ dist p q)
    (hbox : ∀ p ∈ P, ∀ j, p j ∈ Icc (o j) (o j + L)) (hL : 0 ≤ L) (hm : L < m * (24 / 25 : ℝ)) :
    P.card * (Real.pi / 4) ≤ (L + 1 / 2) ^ 2 + 4 * (m * (37 / 192 : ℝ)) := by
  have hcover : disks P ⊆ square o L (1 / 4) ∪ ⋃ d, sideCaps P o L d := by
    intro x hx
    by_cases hc : x ∈ square o L (1 / 4)
    · exact Or.inl hc
    rw [mem_square] at hc
    push Not at hc
    obtain ⟨i, s, he⟩ := hc
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨hb, hcap⟩ := mem_cap hxp (signed_le_edge (hbox p hp i) s) he
    exact Or.inr (mem_iUnion.mpr ⟨(i, s), mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hb⟩,
      hcap⟩⟩)
  have hs (d : Fin 2 × Bool) : volume (sideCaps P o L d) ≤ m * ENNReal.ofReal (37 / 192) := by
    let B := band P d.1 d.2 (edge o L d.1 d.2)
    calc
      _ ≤ ∑ p ∈ B, volume (cap d.1 d.2 (edge o L d.1 d.2) (p d.1.rev)) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ B, ENNReal.ofReal (37 / 192) := Finset.sum_le_sum fun p _ => cap_area _ _ _ _
      _ = B.card * ENNReal.ofReal (37 / 192) := by simp [nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact_mod_cast band_card hsep hbox hm d.1 d.2
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  calc
    _ = volume (disks P) := (disks_area hsep).symm
    _ ≤ _ := measure_mono hcover
    _ ≤ _ := measure_union_le _ _
    _ ≤ volume (square o L (1 / 4)) + ∑ _d : Fin 2 × Bool, m * ENNReal.ofReal (37 / 192) := by
      apply add_le_add_right
      exact (measure_iUnion_fintype_le volume _).trans (Finset.sum_le_sum fun d _ => hs d)
    _ = _ := by
      rw [square_area _ hL (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num [nsmul_eq_mul, ENNReal.ofReal_mul, Nat.cast_nonneg]

private theorem square_card {P : Finset Plane} {o : Fin 2 → ℝ} {L : ℝ}
    (hsep : (P : Set Plane).Pairwise fun p q => 1 ≤ dist p q)
    (hbox : ∀ p ∈ P, ∀ j, p j ∈ Icc (o j) (o j + L)) (hL : 0 ≤ L) (hsize : 12 ≤ L ^ 2) :
    (P.card : ℝ) ≤ 2 * L ^ 2 := by
  apply le_of_mul_le_mul_right (a := Real.pi / 4) _ (by positivity)
  have hπ : 2 * L ^ 2 * (3.14 / 4) ≤ 2 * L ^ 2 * (Real.pi / 4) := by
    gcongr
    exact Real.pi_gt_d2.le
  apply le_trans _ hπ
  by_cases hsmall : L ≤ 3.8
  · have hmin : 3.46 ≤ L := by
      by_contra! hn
      linarith [(sq_lt_sq₀ hL (by norm_num)).2 hn]
    have hclip := clipped_area (m := 4) hsep hbox hL (by norm_num; linarith)
    nlinarith [sq_nonneg (L - 3.46)]
  by_cases hmid : L ≤ 4
  · have hclip := clipped_area (m := 5) hsep hbox hL (by norm_num; linarith)
    nlinarith [sq_nonneg (L - 3.8)]
  have harea := measure_mono (μ := volume) (disks_subset hbox)
  rw [disks_area hsep, square_area _ hL (by norm_num)] at harea
  have hcoarse := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 harea
  nlinarith [sq_nonneg (L - 4)]

/-- **Occupancy bound for a cell in the density grid.** Let $P$ consist of $n$ sites in the
Euclidean plane at pairwise distances at least $1$. For $\alpha>0$, choose an integer
$k\ge 3\alpha^2$ and suppose $n\ge\lceil 12k^2/\alpha^2\rceil$. Divide a square of side
$\alpha\sqrt n$ into $k$ rows and $k$ columns. Each cell contains at most $2\alpha^2 n/k^2$
sites. The square may have any lower corner: the estimate is local and does not require the other
sites to lie in the square. Even sites on the boundary of the chosen cell are counted.

Source: [A. Dumitrescu and J. Pach, *Partitioning Complete Geometric Graphs on Dense Point Sets
into Plane Subgraphs* (§2, p. 9:4, equation (3) and Lemma 8)][dumitrescu2024partitioning]. -/
public theorem card_densityGridCell_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hsep : (P : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun p q => 1 ≤ dist p q)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 3 * α ^ 2 ≤ k)
    (hn : ⌈12 * (k : ℝ) ^ 2 / α ^ 2⌉₊ ≤ P.card) (o : Fin 2 → ℝ) (cell : Fin 2 → Fin k) :
    let L := α * Real.sqrt P.card / k
    let a := fun j => o j + (cell j : ℕ) * L
    ((P.filter fun p => ∀ j, p j ∈ Icc (a j) (a j + L)).card : ℝ) ≤
      2 * α ^ 2 * P.card / (k : ℝ) ^ 2 := by
  dsimp only
  let L := α * Real.sqrt P.card / k
  let a := fun j => o j + (cell j : ℕ) * L
  let S := P.filter fun p => ∀ j, p j ∈ Icc (a j) (a j + L)
  have hkpos : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hLs : L ^ 2 = α ^ 2 * P.card / (k : ℝ) ^ 2 := by
    simp [L, div_pow, mul_pow, Real.sq_sqrt]
  have hsize : 12 ≤ L ^ 2 := by
    rw [hLs, le_div_iff₀ (by positivity)]
    have hnum := (div_le_iff₀ (sq_pos_of_pos hα)).mp (Nat.ceil_le.mp hn)
    linarith
  have hcount := square_card (P := S) (o := a) (L := L)
    (hsep.mono (Finset.filter_subset _ _)) (fun _ hp => (Finset.mem_filter.mp hp).2)
    (by dsimp [L]; positivity) hsize
  calc
    (S.card : ℝ) ≤ 2 * L ^ 2 := hcount
    _ = _ := by rw [hLs]; ring

open MathlibExt.Geometry.PointSetDensityWanted in
/-- **Occupancy bound for a cell in the density grid.** Let $P$ be an $\alpha$-dense set of $n$
plane points, with $\alpha\ge\sqrt{2}\,3^{1/4}/\sqrt{\pi}$. Suppose no three sites are collinear
and the minimum distance between distinct sites is $1$. For an integer $k\ge 3\alpha^2$ with
$n\ge\lceil 12k^2/\alpha^2\rceil$, enclose $P$ in an axis-aligned square of side $\alpha\sqrt n$.
Subdivide it into $k$ rows and $k$ columns with no site on a grid line. Then each cell contains
at most $2\alpha^2 n/k^2$ sites. The closed intervals in the count give the same sites as the
open cell because its boundary is empty of sites. Density, general position, enclosure, and
boundary avoidance are hypotheses of the grid construction; the local packing estimate needs
only the separation and the cell size.

Source: [A. Dumitrescu and J. Pach, *Partitioning Complete Geometric Graphs on Dense Point Sets
into Plane Subgraphs* (§2, p. 9:4, equation (3) and Lemma 8)][dumitrescu2024partitioning]. -/
public theorem card_densityGridCell_le_of_isAlphaDense (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {α : ℝ} (hα : Real.sqrt 2 * Real.sqrt (Real.sqrt 3) / Real.sqrt Real.pi ≤ α)
    (_hdense : IsAlphaDense α P)
    (_hgeneral : EuclideanGeometry.NonTrilinear (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hmin : (P : Set (EuclideanSpace ℝ (Fin 2))).infsep = 1)
    {k : ℕ} (hk : 3 * α ^ 2 ≤ k) (hn : ⌈12 * (k : ℝ) ^ 2 / α ^ 2⌉₊ ≤ P.card)
    (o : Fin 2 → ℝ) (_henclosed : ∀ p ∈ P, ∀ j, p j ∈ Icc (o j) (o j + α * Real.sqrt P.card))
    (_hoff : ∀ p ∈ P, ∀ j (r : Fin (k + 1)), p j ≠ o j + (r : ℕ) * (α * Real.sqrt P.card / k))
    (cell : Fin 2 → Fin k) :
    let L := α * Real.sqrt P.card / k
    let a := fun j => o j + (cell j : ℕ) * L
    ((P.filter fun p => ∀ j, p j ∈ Icc (a j) (a j + L)).card : ℝ) ≤
      2 * α ^ 2 * P.card / (k : ℝ) ^ 2 := by
  apply card_densityGridCell_le P _ (lt_of_lt_of_le (by positivity) hα) hk hn o cell
  intro p hp q hq hpq
  exact hmin.ge.trans (infsep_le_dist_of_mem hp hq hpq)

end EuclideanSpace
