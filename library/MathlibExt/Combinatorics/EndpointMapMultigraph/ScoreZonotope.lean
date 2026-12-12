/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.GroupFlowReorientation
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Forest enumeration of distinct orientation scores

Use a reference orientation and subtract its indegree vector. Reorienting copies of an edge
then adds integer multiples of a difference of two vertex unit vectors. Contraction merges
two vertex coordinates by adding their entries; the other coordinates are unchanged.
-/
namespace EndpointMapMultigraph.ScoreZonotope
open Finset Function Submodule
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

private def edgeVec {R : Type*} [AddGroup R] [One R] (a b : V) : V → R :=
  fun i => (if i = b then 1 else 0) - if i = a then 1 else 0
private def col {R : Type*} [AddGroup R] [One R] (u v : E → V) (e : E) : V → R :=
  edgeVec (u e) (v e)
private def castVec (p : V → ℤ) : V → ℝ := fun i => p i

/-- **Integral orientation displacements.** On a retained set of labeled edges, orient $k$
copies of each toward the first endpoint as reference. Reversing $j_e$ of those copies
adds $j_e$ times the second-minus-first unit vector. Store the resulting vertex vectors
as a set, so different orientations with the same indegrees are counted only once.

Source: E. Gioan, [*Enumerating degree sequences in digraphs and a cycle–cocycle reversing system*, §3, p. 1355](https://www.lirmm.fr/~gioan/telecharger/2007%20Gioan%20-%20Enumerating%20degree%20sequences%20in%20digraphs%20and%20a%20cycle-cocycle%20reversing%20system%20%5BEurop.J.Comb.%5D.pdf#page=5), for distinct in-sequences; Bach, Beck and Rehberg, [*Acyclotopes and Tocyclotopes*, pp. 1–2](https://arxiv.org/pdf/2409.15227v1#page=2), for the incidence generators. -/
@[expose] public def points [Fintype V] (u v : E → V) (S : Finset E) (k : ℕ) : Finset (V → ℤ) :=
  univ.image fun j : (e : S) → Fin (k + 1) =>
    ∑ e : S, (j e).val • (fun i => (if i = v e.val then (1 : ℤ) else 0) -
      if i = u e.val then 1 else 0)

/-- **Real graphical zonotope at integer dilation.** Take the Minkowski sum of the segments
from zero to $k$ times each signed incidence column. Parallel edges remain separate segments
and a loop contributes the zero segment. This realization is a translate of the endpoint-score
polytope, in the full labeled vertex coordinate space.

Source: Bach, Beck and Rehberg, [*Acyclotopes and Tocyclotopes*, §§1–2, pp. 1–3](https://arxiv.org/pdf/2409.15227v1#page=2), for graphical zonotopes and dilation. -/
public def zone (u v : E → V) (S : Finset E) (k : ℕ) : Set (V → ℝ) :=
  {p | ∃ j : E → ℝ, (∀ e ∈ S, 0 ≤ j e ∧ j e ≤ k) ∧ p = ∑ e ∈ S, j e • edgeVec (u e) (v e)}
private lemma point_iff [Fintype V] {u v : E → V} {S : Finset E} {k : ℕ} {p : V → ℤ} :
    p ∈ points u v S k ↔ ∃ j : E → ℕ, (∀ e ∈ S, j e ≤ k) ∧ p = ∑ e ∈ S, j e • col u v e := by
  classical
  constructor
  · intro h; obtain ⟨j, _, rfl⟩ := mem_image.mp h
    let t (e : E) := if h : e ∈ S then (j ⟨e, h⟩).val else 0
    refine ⟨t, fun e he => by simpa [t, he] using Nat.le_of_lt_succ (j ⟨e, he⟩).isLt, ?_⟩
    rw [← sum_coe_sort S]; apply sum_congr rfl; intro e _
    change (j e).val • col (R := ℤ) u v e.val = t e.val • col u v e.val
    rw [show t e.val = (j e).val by simp [t, e.prop]]
  · rintro ⟨j, h, rfl⟩; let t (e : S) : Fin (k + 1) := ⟨j e.val, Nat.lt_succ_of_le (h _ e.prop)⟩
    exact mem_image.mpr ⟨t, mem_univ _, sum_coe_sort S (fun e => j e • col u v e)⟩
private lemma insert_point [Fintype V] (u v : E → V) {e} {S : Finset E} (fresh : e ∉ S) (k) (p) :
    p ∈ points u v (insert e S) k ↔
      ∃ q ∈ points u v S k, ∃ j : ℕ, j ≤ k ∧ p = q + j • col u v e := by
  simp only [point_iff]; constructor
  · rintro ⟨j, bound, rfl⟩
    refine ⟨_, ⟨j, fun i hi => bound _ (mem_insert_of_mem hi), rfl⟩, j e,
      bound _ (mem_insert_self ..), ?_⟩
    rw [sum_insert fresh, add_comm]
  · rintro ⟨q, ⟨j, bound, rfl⟩, m, hm, rfl⟩; refine ⟨update j e m, ?_, ?_⟩
    · intro i hi; rcases mem_insert.mp hi with rfl | hi; · simpa using hm
      simpa [update_of_ne (ne_of_mem_of_not_mem hi fresh)] using bound i hi
    · rw [sum_insert fresh, update_self, add_comm]; congr 1; apply sum_congr rfl
      intro i hi; rw [update_of_ne (ne_of_mem_of_not_mem hi fresh)]
private lemma insert_zone (u v : E → V) {e} {S : Finset E} (fresh : e ∉ S) (k) (p) :
    p ∈ zone u v (insert e S) k ↔
      ∃ q ∈ zone u v S k, ∃ a : ℝ, 0 ≤ a ∧ a ≤ k ∧ p = q + a • col u v e := by
  constructor
  · rintro ⟨j, bound, rfl⟩
    refine ⟨_, ⟨j, fun i hi => bound _ (mem_insert_of_mem hi), rfl⟩, j e,
       (bound _ (mem_insert_self ..)).1, (bound _ (mem_insert_self ..)).2, ?_⟩
    rw [sum_insert fresh, add_comm]; rfl
  · rintro ⟨q, ⟨j, bound, rfl⟩, m, hm, hk, rfl⟩; refine ⟨update j e m, ?_, ?_⟩
    · intro i hi; rcases mem_insert.mp hi with rfl | hi; · simpa using And.intro hm hk
      simpa [update_of_ne (ne_of_mem_of_not_mem hi fresh)] using bound i hi
    · rw [sum_insert fresh, update_self, add_comm]; congr 1; apply sum_congr rfl
      intro i hi; rw [update_of_ne (ne_of_mem_of_not_mem hi fresh)]
omit [DecidableEq E] in
private lemma cast_sum (u v : E → V) (S : Finset E) (j : E → ℕ) :
    castVec (∑ e ∈ S, j e • col (R := ℤ) u v e) = ∑ e ∈ S, (j e : ℝ) • col (R := ℝ) u v e := by
  funext i; simp [castVec, Pi.smul_apply, col, edgeVec, Int.cast_ite, nsmul_eq_mul, smul_eq_mul]
private lemma inside [Fintype V] {u v : E → V} {S : Finset E} {k} {p} (h : p ∈ points u v S k) :
    castVec p ∈ zone u v S k := by
  obtain ⟨j, b, rfl⟩ := point_iff.mp h
  exact ⟨fun e => j e, fun e he => ⟨by positivity, by
    change (j e : ℝ) ≤ (k : ℝ); exact_mod_cast b e he⟩, cast_sum ..⟩

private def collapse (a b i : V) := if i = b then a else i
private def merge {R : Type*} [AddCommMonoid R] (a b : V) : (V → R) →+ (V → R) where
  toFun p i := if i = b then 0 else if i = a then p a + p b else p i
  map_zero' := by funext i; simp
  map_add' p q := by
    funext i; by_cases hb : i = b <;> by_cases ha : i = a <;> simp_all [add_add_add_comm]
private lemma merge_col {R : Type*} [AddCommGroup R] [One R] {a b : V} (ne : a ≠ b) (x y : V) :
    merge a b (edgeVec (R := R) x y) = edgeVec (collapse a b x) (collapse a b y) := by
  funext i
  change (if i = b then 0 else if i = a then edgeVec x y a + edgeVec x y b else edgeVec x y i) = _
  by_cases xb : x = b <;> by_cases yb : y = b <;> by_cases ia : i = a <;> by_cases ib : i = b <;>
    simp only [edgeVec, collapse] <;> split_ifs <;> grind
private lemma image_points [Fintype V] (u v : E → V) (S : Finset E) (k) {a b} (ne : a ≠ b) :
    (points u v S k).image (merge (R := ℤ) a b) =
      points (collapse a b ∘ u) (collapse a b ∘ v) S k := by
  ext p; rw [mem_image, point_iff]; constructor
  · rintro ⟨q, hq, rfl⟩; obtain ⟨j, bound, rfl⟩ := point_iff.mp hq
    refine ⟨j, bound, ?_⟩; simp only [map_sum, map_nsmul, col, merge_col ne, comp_apply]
  · rintro ⟨j, bound, rfl⟩; refine ⟨_, point_iff.mpr ⟨j, bound, rfl⟩, ?_⟩
    simp only [map_sum, map_nsmul, col, merge_col ne, comp_apply]
private def proj {a b : V} : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  { merge a b with
    map_smul' := by
      intro r p; ext i; by_cases hb : i = b <;> by_cases ha : i = a <;> simp_all [merge, mul_add] }
private lemma cast_merge (a b : V) (p : V → ℤ) : castVec (merge a b p) = merge a b (castVec p) := by
  ext i; simp [castVec, merge, Int.cast_ite]
omit [DecidableEq E] in
private lemma project_zone (u v : E → V) (S : Finset E) (k) {a b} (ne : a ≠ b) {p}
    (hp : p ∈ zone u v S k) :
    merge a b p ∈ zone (collapse a b ∘ u) (collapse a b ∘ v) S k := by
  obtain ⟨j, bound, rfl⟩ := hp; refine ⟨j, bound, ?_⟩
  change proj (a := a) (b := b) (∑ e ∈ S, j e • col u v e) = _
  rw [map_sum]; apply sum_congr rfl; intro e _; rw [map_smul]
  exact congrArg (j e • ·) (merge_col ne _ _)
private lemma in_fiber {R : Type*} [CommRing R] {a b : V} (ne : a ≠ b) {p q : V → R}
    (eq : merge a b p = merge a b q) :
    p = q + (p b - q b) • edgeVec (R := R) a b := by
  funext i; have eqa := congrFun eq a; have eqi := congrFun eq i
  by_cases hi : i = b <;> by_cases ha : i = a <;>
    simp_all [merge, edgeVec, Pi.smul_apply, smul_eq_mul]; linear_combination eqa

omit [DecidableEq E] in
private lemma blend {u v : E → V} {S : Finset E} {k} {p q} (hp : p ∈ zone u v S k)
    (hq : q ∈ zone u v S k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a • p + b • q ∈ zone u v S k := by
  obtain ⟨j, hj, rfl⟩ := hp; obtain ⟨l, hl, rfl⟩ := hq
  refine ⟨fun e => a * j e + b * l e, ?_, ?_⟩
  · intro e he; have h₁ := hj e he; have h₂ := hl e he
    exact ⟨add_nonneg (mul_nonneg ha h₁.1) (mul_nonneg hb h₂.1), by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr h₁.2), mul_nonneg hb (sub_nonneg.mpr h₂.2)]⟩
  · simp only [Finset.smul_sum, smul_smul, add_smul, sum_add_distrib]
omit [DecidableEq E] in
private lemma line_segment {u v : E → V} {S : Finset E} {k} {q d : V → ℝ} {s t : ℝ}
    (zero : q ∈ zone u v S k) (extreme : q + s • d ∈ zone u v S k)
    (between : (0 ≤ t ∧ t ≤ s) ∨ (s ≤ t ∧ t ≤ 0)) :
    q + t • d ∈ zone u v S k := by
  by_cases eq : s = 0
  · have : t = 0 := by rcases between with h | h <;> linarith
    simpa [this] using zero
  have ratio : 0 ≤ t / s ∧ t / s ≤ 1 := by
    rcases between with h | h
    · have pos : 0 < s := lt_of_le_of_ne (h.1.trans h.2) (Ne.symm eq)
      exact ⟨div_nonneg h.1 pos.le, (div_le_one pos).mpr h.2⟩
    · have neg : s < 0 := lt_of_le_of_ne (h.1.trans h.2) eq
      exact ⟨div_nonneg_of_nonpos h.2 neg.le, (div_le_one_of_neg neg).mpr h.1⟩
  have z := blend zero extreme (sub_nonneg.mpr ratio.2) ratio.1 (sub_add_cancel 1 (t / s))
  convert z using 1; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp; ring
private lemma merge_self {R : Type*} [CommRing R] {a b : V} (ne : a ≠ b) :
    merge a b (edgeVec (R := R) a b) = 0 := by
  rw [merge_col ne]; funext i; simp [collapse, ne, edgeVec]
private lemma cast_shift (p : V → ℤ) (a b : V) (z : ℤ) :
    castVec (p + z • edgeVec a b) = castVec p + (z:ℝ) • edgeVec a b := by
  funext i; simp [castVec, edgeVec, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_ite]

/-- **Integer points are precisely integral orientations.** Every lattice point of the
real dilated incidence zonotope has a realization with integral edge coefficients in
$[0,k]$, and conversely every such realization is a lattice point. The projection that
contracts an edge merges its two vertex coordinates, leaving an interval in the edge
direction. In particular the finite orientation enumeration has no holes in these intervals.

Source: Bach, Beck and Rehberg, [§1, pp. 1–2](https://arxiv.org/pdf/2409.15227v1#page=2), for the graphical lattice zonotope, and Gioan, [§3, p. 1355](https://www.lirmm.fr/~gioan/telecharger/2007%20Gioan%20-%20Enumerating%20degree%20sequences%20in%20digraphs%20and%20a%20cycle-cocycle%20reversing%20system%20%5BEurop.J.Comb.%5D.pdf#page=5), for interval fibers under strong connectivity. The unrestricted lattice-point equality is proved here. -/
public theorem lattice_points [Fintype V] (u v : E → V) (S : Finset E) (k : ℕ) (p : V → ℤ) :
    (fun i => (p i : ℝ)) ∈ zone u v S k ↔ p ∈ points u v S k := by
  classical
  refine ⟨?_, inside⟩; change castVec p ∈ _ → _
  induction S using Finset.induction_on generalizing u v p with
  | empty =>
    rintro ⟨j, _, eq⟩
    have zp : p = 0 := by funext i; have e := congrFun eq i; simpa [castVec] using e
    exact point_iff.mpr ⟨0, by simp, by simp [zp]⟩
  | @insert e S fresh ih =>
    intro z; obtain ⟨x, hx, s, hs, hsk, hp⟩ := (insert_zone u v fresh k _).mp z
    rw [insert_point u v fresh]; let a := u e; let b := v e
    by_cases same : a = b
    · have zero : edgeVec (R := ℝ) a b = 0 := by funext i; simp [same, edgeVec]
      change castVec p = x + s • edgeVec a b at hp; rw [zero, smul_zero, add_zero] at hp
      exact ⟨p, ih u v p (hp ▸ hx), 0, Nat.zero_le _, by simp⟩
    · have m : merge a b (castVec p) = merge a b x := by
        change castVec p = x + s • edgeVec a b at hp; rw [hp]; change proj (a := a) (b := b) _ = _
        rw [map_add, map_smul]; change _ + s • merge a b (edgeVec a b : V → ℝ) = _
        rw [merge_self same, smul_zero, add_zero]; rfl
      have hp' : merge a b p ∈ points (collapse a b ∘ u) (collapse a b ∘ v) S k :=
        ih _ _ _ (by rw [cast_merge, m]; exact project_zone u v S k same hx)
      rw [← image_points u v S k same] at hp'; obtain ⟨q, hq, eq⟩ := mem_image.mp hp'
      let d := p b - q b; have delta : p = q + d • edgeVec a b := in_fiber same eq.symm
      have cd : castVec p = castVec q + (d : ℝ) • edgeVec a b := by
        conv_lhs => rw [delta]
        exact cast_shift ..
      have line : castVec q + ((d : ℝ) - s) • edgeVec a b ∈ zone u v S k := by
        convert hx using 1; rw [cd] at hp; change _ = x + s • edgeVec a b at hp
        rw [sub_smul]; exact (eq_sub_of_add_eq hp) |> fun h => by rw [h]; abel
      -- Clamp the integral coordinate to the new segment. The remainder lies between
      -- the old integral lift and the old real witness, so convexity fills that gap.
      let j : ℕ := min k d.toNat
      let y := p - (j : ℤ) • edgeVec a b
      have cy : castVec y = castVec q + ((d : ℝ) - j) • edgeVec a b := by
        have eq : y = q + (d - j) • edgeVec a b := by
          calc y = (q + d • edgeVec a b) - (j : ℤ) • edgeVec a b :=
                 congrArg (fun x : V → ℤ => x - (j : ℤ) • edgeVec a b) delta
               _ = _ := by rw [sub_smul (R := ℤ) d (j : ℤ), add_sub_assoc]
        rw [eq, cast_shift]; push_cast; rfl
      have mid : (0 ≤ (d : ℝ) - j ∧ (d : ℝ) - j ≤ d - s) ∨
          ((d : ℝ) - s ≤ d - j ∧ (d : ℝ) - j ≤ 0) := by
        by_cases low : d ≤ 0
        · have jj : j = 0 := by dsimp [j]; omega
          right; rw [jj]; push_cast; exact ⟨by linarith, by exact_mod_cast (by omega : d - 0 ≤ 0)⟩
        · by_cases high : (k : ℤ) ≤ d
          · have jj : j = k := by dsimp [j]; omega
            left; rw [jj]; exact ⟨by exact_mod_cast sub_nonneg.mpr high, by linarith⟩
          · have jj : (j : ℤ) = d := by dsimp [j]; omega
            have zz : (d : ℝ) - (j : ℝ) = 0 := by exact_mod_cast sub_eq_zero.mpr jj.symm
            rw [zz]; exact (le_total (d - s : ℝ) 0).elim (fun le => Or.inr ⟨le, le_rfl⟩)
              (fun le => Or.inl ⟨le_rfl, le⟩)
      refine ⟨y, ih _ _ _ (cy ▸ line_segment (inside hq) line mid), j, Nat.min_le_left .., ?_⟩
      change p = p - (j : ℤ) • edgeVec a b + j • edgeVec a b; simp

private lemma shift_merge {a b : V} (ne : a ≠ b) (p : V → ℤ) (m : ℤ) :
    merge a b (p + m • edgeVec a b) = merge a b p := by
  rw [map_add, map_zsmul, merge_self ne, smul_zero, add_zero]
private lemma shift_b {a b : V} (ne : a ≠ b) (p : V → ℤ) (m : ℤ) :
    (p + m • edgeVec (R := ℤ) a b : V → ℤ) b = p b + m := by
  simp [edgeVec, Ne.symm ne]
private lemma filled [Fintype V] {u v : E → V} {S : Finset E} {k} {a b : V} (ne : a ≠ b)
    {p q : V → ℤ}
    (hp : p ∈ points u v S k) (hq : q ∈ points u v S k) (eq : merge a b p = merge a b q)
    {m : ℤ} (hm : 0 ≤ m) (upper : m ≤ q b - p b) :
    p + m • edgeVec a b ∈ points u v S k := by
  have diff := in_fiber ne eq.symm
  have realq : castVec p + ((q b - p b : ℤ) : ℝ) • edgeVec a b ∈ zone u v S k := by
    rw [← cast_shift, ← diff]; exact inside hq
  apply (lattice_points ..).mp; change castVec _ ∈ _; rw [cast_shift]
  exact line_segment (inside hp) realq (Or.inl ⟨by exact_mod_cast hm, by exact_mod_cast upper⟩)

/-- **Deletion and contraction for distinct scores.** A nonloop edge of multiplicity $k$
adds exactly $k$ scores per realized contracted vector to the deletion count. Contraction
identifies its second endpoint with its first; the unused vertex is kept as a zero coordinate.
A loop has zero displacement, so deleting one does not change the set of points.

Source: Gioan, [§3, pp. 1355–1356](https://www.lirmm.fr/~gioan/telecharger/2007%20Gioan%20-%20Enumerating%20degree%20sequences%20in%20digraphs%20and%20a%20cycle-cocycle%20reversing%20system%20%5BEurop.J.Comb.%5D.pdf#page=5), for interval fibers of strongly connected orientations; the recurrence here is unrestricted. Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2), for the dilated graphical count. -/
public theorem delete_contract [Fintype V] (u v : E → V) {e : E} {S : Finset E}
    (fresh : e ∉ S) (k : ℕ) :
    (points u v (insert e S) k).card = (points u v S k).card + if u e = v e then 0 else
      k * (points ((fun x => if x = v e then u e else x) ∘ u)
        ((fun x => if x = v e then u e else x) ∘ v) S k).card := by
  classical
  let a := u e; let b := v e; let P := points u v S k; let N := points u v (insert e S) k
  have inc : P ⊆ N :=
    fun p hp => (insert_point u v fresh k p).mpr ⟨p, hp, 0, Nat.zero_le _, by simp⟩
  by_cases ne : a = b
  · rw [ite_eq_left ne, add_zero]; apply congrArg Finset.card; refine Subset.antisymm ?_ inc
    intro x hx; obtain ⟨p, hp, j, _, rfl⟩ := (insert_point u v fresh k _).mp hx
    have zero : col (R := ℤ) u v e = 0 := by funext i; simp [col, edgeVec, show u e = v e from ne]
    simpa [zero] using hp
  · rw [ite_eq_right ne]
    change N.card = P.card + k * (points (collapse a b ∘ u) (collapse a b ∘ v) S k).card
    rw [← image_points u v S k ne]
    let π := merge (R := ℤ) a b; let Q := P.image π
    have top (c : Q) : ∃ p ∈ P, π p = c.val ∧ ∀ q ∈ P, π q = c.val → q b ≤ p b := by
      obtain ⟨p, hp, id⟩ := mem_image.mp c.prop; let B := P.filter fun q => π q = c.val
      obtain ⟨q, hq, mx⟩ := B.exists_max_image (fun v => v b) ⟨p, mem_filter.mpr ⟨hp, id⟩⟩
      exact ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2,
        fun x h eq => mx x (mem_filter.mpr ⟨h, eq⟩)⟩
    choose hi hP hπ maxB using top
    -- The new points are precisely the next k integer heights above each old maximum.
    let extend (z : Fin k × ↥Q) : V → ℤ := hi z.2 + (z.1.val + 1 : ℤ) • edgeVec a b
    have ep (z) : π (extend z) = z.2.val := (shift_merge ne ..).trans (hπ _)
    have eb (z) : extend z b = hi z.2 b + (z.1.val + 1 : ℤ) := shift_b ne ..
    have inj : Injective extend := by
      rintro ⟨i, c⟩ ⟨j, d⟩ eq
      have keyEq := (ep (i, c)).symm.trans ((congrArg π eq).trans (ep (j, d)))
      obtain rfl : c = d := Subtype.ext keyEq
      have height := congrFun eq b; rw [eb, eb] at height
      apply congrArg (fun i : Fin k => (i, c)); apply Fin.ext; dsimp at height; omega
    have newpt (z : Fin k × ↥Q) : extend z ∈ N \ P := by
      refine mem_sdiff.mpr ⟨(insert_point u v fresh k _).mpr
        ⟨hi z.2, hP _, z.1.val + 1, z.1.isLt, ?_⟩, ?_⟩
      · rfl
      · intro old; have bound := maxB z.2 _ old (ep z); rw [eb] at bound; omega
    have cover : (univ.image extend) = N \ P := by
      ext x; constructor
      · intro hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact newpt z
      · intro hx; obtain ⟨inN, out⟩ := mem_sdiff.mp hx
        obtain ⟨p, hp, j, hj, hx⟩ := (insert_point u v fresh k _).mp inN
        have eq : x = p + (j : ℤ) • edgeVec a b := by simpa [col, a, b] using hx
        let c : Q := ⟨π p, mem_image_of_mem _ hp⟩
        have high := maxB c p hp rfl
        have px : π x = c.val := eq ▸ shift_merge ne p j
        have bh : x b = p b + j := eq ▸ shift_b ne p j
        have gt : hi c b < x b := by
          by_contra! le; apply out; rw [eq]
          exact filled ne hp (hP c) (hπ c).symm (by positivity) (by omega)
        have bound : x b - hi c b ≤ k := by omega
        let i : Fin k := ⟨(x b - hi c b - 1).toNat, by omega⟩
        have vi : (i.val + 1 : ℤ) = x b - hi c b := by dsimp [i]; omega
        exact mem_image.mpr ⟨(i, c), mem_univ _, by
          change hi c + (i.val + 1 : ℤ) • edgeVec a b = x; rw [vi]
          exact (in_fiber ne (px.trans (hπ c).symm)).symm⟩
    have card := congrArg Finset.card cover
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe, card_sdiff_of_subset inc] at card
    change N.card = P.card + k * Q.card; have le := card_le_card inc; omega

/-- **A forest of labeled edges.** Each retained edge is a bridge in the retained multigraph:
its endpoints are not connected using the other labels. Connectivity here uses the actual
endpoint maps and allows walking in either direction. Consequently loops are excluded and
a pair of parallel edges cannot both belong. There is no maximality or connectivity condition.

Source: Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2), for the forests indexed by the edge subsets of the graphical zonotope. -/
public def Forest (u v : E → V) (S : Finset E) : Prop := ∀ e ∈ S,
    ¬Relation.ReflTransGen (AdjacentUsing u v (S.erase e)) (u e) (v e)
private abbrev Lin (u v : E → V) (S : Finset E) := LinearIndepOn ℝ (col (R := ℝ) u v) (S : Set E)
omit [DecidableEq E] in
private lemma span_reach [Finite V] (u v : E → V) (S : Finset E) (a b : V) :
    edgeVec (R := ℝ) a b ∈ span ℝ (col (R := ℝ) u v '' (S : Set E)) ↔
      Relation.ReflTransGen (AdjacentUsing u v S) a b := by
  classical
  let _ := Fintype.ofFinite V
  let W := span ℝ (col (R := ℝ) u v '' (S : Set E))
  constructor
  · intro mem; by_contra no
    let X := univ.filter (fun i => Relation.ReflTransGen (AdjacentUsing u v S) a i)
    have left : a ∈ X := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
    have right : b ∉ X := fun h => no (mem_filter.mp h).2
    have value (x y : V) : ∑ i ∈ X, edgeVec (R := ℝ) x y i =
        (if y ∈ X then 1 else 0) - if x ∈ X then 1 else 0 := by
      simp [edgeVec, sum_sub_distrib]
    have flat {p : V → ℝ} (hp : p ∈ W) : ∑ i ∈ X, p i = 0 := by
      induction hp using span_induction with
      | mem y h =>
        obtain ⟨e, he, rfl⟩ := h; rw [col, value]; have iff : u e ∈ X ↔ v e ∈ X := by
          simp only [X, mem_filter, mem_univ, true_and]
          exact ⟨fun r => r.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩,
            fun r => r.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
        simp [iff]
      | zero => simp
      | add _ _ _ _ px py => simp [sum_add_distrib, px, py]
      | smul r _ _ px => simp [Pi.smul_apply, smul_eq_mul, ← mul_sum, px]
    have bad := flat mem; rw [value] at bad; simp [left, right] at bad
  · intro reach; induction reach with
    | refl => apply (show edgeVec (R := ℝ) a a = 0 by ext; simp [edgeVec]) ▸ zero_mem W
    | @tail b c r adj ih =>
      obtain ⟨e, he, way⟩ := adj; have hcol : col (R := ℝ) u v e ∈ W := subset_span ⟨e, he, rfl⟩
      have term : edgeVec (R := ℝ) b c ∈ W := by
        rcases way with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcol
        · convert W.neg_mem hcol using 1; ext; simp [col, edgeVec]
      have sum := W.add_mem ih term; convert sum using 1; ext; simp [edgeVec]

private lemma forest_iff_lin [Finite V] (u v : E → V) (S : Finset E) :
    Forest u v S ↔ Lin u v S := by
  unfold Lin; rw [linearIndepOn_iff_notMem_span]; unfold Forest
  apply forall_congr'; intro e; apply forall_congr'; intro he; apply not_congr
  rw [← span_reach, coe_erase]; rfl

/-- **Graphic independence is the forest condition.** Real signed incidence columns are
linearly independent exactly on the loopless, cycle-free edge subsets. This identifies
the independent-set polynomial with the unweighted spanning-forest enumerator. In the
endpoint-map incidence matrix the first endpoint has sign $+1$, so the matrix for
displacements toward the second endpoint takes the endpoint maps in reverse order.

Source: Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2), relating forests to independent graphical generators. -/
public theorem graphic_independence [Finite V] (u v : E → V) (S : Finset E) : Forest u v S ↔
    LinearIndepOn ℝ (fun e => (orientedIncidence v u).col e) (S : Set E) := by
  have eq : (fun e => (orientedIncidence v u).col e) = col (R := ℝ) u v := by
    funext e i; simp [Matrix.col, orientedIncidence_apply, col, edgeVec, eq_comm]
  rw [eq]; exact forest_iff_lin ..

private lemma lin_contract (u v : E → V) {S : Finset E} {e} (fresh : e ∉ S) :
    Lin u v (insert e S) ↔ u e ≠ v e ∧
      Lin (collapse (u e) (v e) ∘ u) (collapse (u e) (v e) ∘ v) S := by
  classical
  let a := u e; let b := v e
  by_cases ne : a = b
  · have zero : col (R := ℝ) u v e = 0 := by ext; simp [col, edgeVec, show u e = v e from ne]
    have impossible : ¬Lin u v (insert e S) := fun h => (h.ne_zero (mem_insert_self e S)) zero
    simp [impossible, show u e = v e from ne]
  · have mapSum (j : E → ℝ) : proj (a := a) (b := b) (∑ i ∈ S, j i • col u v i) =
        ∑ i ∈ S, j i • col (collapse a b ∘ u) (collapse a b ∘ v) i := by
      rw [map_sum]; apply sum_congr rfl; intro i _; rw [map_smul]
      exact congrArg (j i • ·) (merge_col ne _ _)
    have atB : col (R := ℝ) u v e b = 1 := by change edgeVec a b b = 1; simp [edgeVec, Ne.symm ne]
    constructor
    · intro lin; refine ⟨ne, linearIndepOn_finset_iff.mpr ?_⟩; intro j eq i hi
      let s := ∑ i ∈ S, j i • col (R := ℝ) u v i
      have m : merge a b s = merge a b 0 := by rw [map_zero]; exact (mapSum j).trans eq
      have shape : s = s b • edgeVec a b := by simpa using in_fiber ne m
      let j' := update j e (-(s b))
      apply (show j' i = j i from update_of_ne (ne_of_mem_of_not_mem hi fresh) ..) ▸
         (linearIndepOn_finset_iff.mp lin j' ?_ i (mem_insert_of_mem hi))
      rw [sum_insert fresh]
      have rest : ∑ i ∈ S, j' i • col (R := ℝ) u v i = s :=
        sum_congr rfl fun i hi => by simp [j', update_of_ne (ne_of_mem_of_not_mem hi fresh)]
      rw [rest]; change (update j e (-(s b)) e) • edgeVec a b + s = 0
      rw [update_self, neg_smul, ← shape, neg_add_cancel]
    · rintro ⟨_, lin⟩; apply linearIndepOn_finset_iff.mpr; intro j eq i hi
      rw [sum_insert fresh] at eq; have pr := congrArg (proj (a := a) (b := b)) eq
      rw [map_add, map_smul, mapSum, map_zero] at pr
      have z : proj (a := a) (b := b) (col u v e) = 0 := merge_self ne
      rw [z, smul_zero, zero_add] at pr; have zero := linearIndepOn_finset_iff.mp lin j pr
      rcases mem_insert.mp hi with rfl | hi
      · rw [sum_eq_zero (fun i hi => by rw [zero i hi, zero_smul]), add_zero] at eq
        have atb := congrFun eq b; simpa [Pi.smul_apply, smul_eq_mul, atB] using atb
      · exact zero i hi

open Classical in
/-- **Graphical-zonotope forest enumeration.** With $k$ copies per edge, the distinct
integral displacements (equivalently translated indegree vectors) are counted by the sum of
$k^{|F|}$ over all spanning forests. All vertices are retained, including isolates. At one
copy this counts all acyclic edge subsets once, not only maximal forests.

Source: R. P. Stanley's formula as presented by Bach, Beck and Rehberg, [§1, p. 2 and §2, Theorem 2.1, p. 5](https://arxiv.org/pdf/2409.15227v1#page=5); Gioan, [§3, p. 1355](https://www.lirmm.fr/~gioan/telecharger/2007%20Gioan%20-%20Enumerating%20degree%20sequences%20in%20digraphs%20and%20a%20cycle-cocycle%20reversing%20system%20%5BEurop.J.Comb.%5D.pdf#page=5), at one copy. -/
public theorem forest_sum [Fintype V] (u v : E → V) (S : Finset E) (k : ℕ) :
    (points u v S k).card = ∑ T ∈ S.powerset, if Forest u v T then k ^ T.card else 0 := by
  classical
  induction S using Finset.induction_on generalizing u v with
  | empty => simp [points, Forest]
  | @insert e S fresh ih =>
    rw [delete_contract u v fresh, sum_powerset_insert fresh, ih]
    congr 1; let f := collapse (u e) (v e)
    have step {T : Finset E} (hT : T ∈ S.powerset) : Forest u v (insert e T) ↔
        u e ≠ v e ∧ Forest (f ∘ u) (f ∘ v) T := by
      have he : e ∉ T := fun h => fresh ((mem_powerset.mp hT) h)
      exact (forest_iff_lin ..).trans ((lin_contract u v he).trans
        (and_congr_right (fun _ => (forest_iff_lin ..).symm)))
    by_cases ne : u e = v e
    · rw [ite_eq_left ne]; symm; apply sum_eq_zero; intro T hT
      rw [ite_eq_right (fun h => (step hT).mp h |>.1 ne)]
    · rw [ite_eq_right ne]; change k * (points (f ∘ u) (f ∘ v) S k).card = _
      rw [ih, mul_sum]; apply sum_congr rfl; intro T hT
      rw [step hT, card_insert_of_notMem (fun h => fresh ((mem_powerset.mp hT) h))]
      by_cases good : Forest (f ∘ u) (f ∘ v) T <;> simp [good, ne, pow_succ, mul_comm]

/-- **Indegree vector of labeled parallel copies.** At each vertex count the incoming
copies, retaining the vertex labels (not sorting the scores). For each original edge and
copy index a Boolean chooses the target: false for the first endpoint, true for the second.
A loop always contributes one to its vertex for each copy.

Source: Gioan, [§2, pp. 1352–1353 and §3, p. 1355](https://www.lirmm.fr/~gioan/telecharger/2007%20Gioan%20-%20Enumerating%20degree%20sequences%20in%20digraphs%20and%20a%20cycle-cocycle%20reversing%20system%20%5BEurop.J.Comb.%5D.pdf#page=5), for in-sequences of graph orientations. -/
@[expose] public def indegree (u v : E → V) (S : Finset E) (k : ℕ)
    (o : ↥S → Fin k → Bool) (i : V) : ℕ :=
  ∑ e : S, ((univ : Finset (Fin k)).filter (fun j => (if o e j then v e.val else u e.val) = i)).card
private def base (u : E → V) (S : Finset E) (k : ℕ) (i : V) : ℤ :=
  ∑ e : S, if u e.val = i then (k : ℤ) else 0
private lemma edge_count {k : ℕ} (o : Fin k → Bool) (a b i : V) :
    (((univ : Finset (Fin k)).filter (fun j => (if o j then b else a) = i)).card : ℤ) =
      (if a = i then (k : ℤ) else 0) + ((univ.filter (fun j => o j)).card : ℤ) * edgeVec a b i := by
  classical
  have total := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun j => o j = true)
  have rewrite' : (fun j => (if o j then b else a) = i) =
      fun j => (o j = true ∧ b = i) ∨ (o j ≠ true ∧ a = i) := by
    funext j; split_ifs <;> simp_all
  have filters := Finset.filter_congr (s := (univ : Finset (Fin k)))
    (fun j _ => Iff.of_eq (congrFun rewrite' j))
  rw [filters]; simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at total
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [edgeVec, ha, hb, Ne.symm]; omega
omit [DecidableEq E] in
private lemma translate (u v : E → V) (S : Finset E) (k : ℕ) (o : ↥S → Fin k → Bool) :
    (fun i => (indegree u v S k o i : ℤ)) =
      base u S k + ∑ e : S, (univ.filter (fun j => o e j)).card • col (R := ℤ) u v e.val := by
  funext i; simp only [indegree, Nat.cast_sum, edge_count, Pi.add_apply, base,
    sum_add_distrib, Finset.sum_apply, Pi.smul_apply, col]; simp
private lemma initial_card (k m : ℕ) (le : m ≤ k) :
    ((univ : Finset (Fin k)).filter fun i => i.val < m).card = m := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (show ↥((univ : Finset (Fin k)).filter fun i => i.val < m) ≃ Fin m from
    ⟨fun i => ⟨i.val.val, (mem_filter.mp i.prop).2⟩,
      fun i => ⟨⟨i.val, i.isLt.trans_le le⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩⟩,
      fun _ => rfl, fun _ => rfl⟩)).trans (Fintype.card_fin _)

/-- **Distinct indegree vectors as a translated lattice-point set.** The image of actual
orientations of the copies, with entries cast to integers, is obtained from the integer
zonotope points by adding the all-first-endpoint indegree vector. This counts neither
orientations with multiplicity nor degree vectors up to vertex permutation.

Source: Gioan, [§3, p. 1355](https://www.lirmm.fr/~gioan/telecharger/2007%20Gioan%20-%20Enumerating%20degree%20sequences%20in%20digraphs%20and%20a%20cycle-cocycle%20reversing%20system%20%5BEurop.J.Comb.%5D.pdf#page=5), for distinct in-sequences; Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2), for the lattice-point realization. -/
public theorem score_image [Fintype V] (u v : E → V) (S : Finset E) (k : ℕ) :
    univ.image (fun o : ↥S → Fin k → Bool => fun i => (indegree u v S k o i : ℤ)) =
      (points u v S k).image (fun p i => (∑ e : S, if u e.val = i then (k : ℤ) else 0) + p i) := by
  classical
  ext p; constructor
  · intro hp; obtain ⟨o, _, rfl⟩ := mem_image.mp hp
    let j (e : S) : Fin (k + 1) := ⟨(univ.filter (fun x => o e x)).card,
      Nat.lt_succ_of_le (by simpa using (univ.filter (fun x => o e x)).card_le_univ)⟩
    refine mem_image.mpr ⟨_, mem_image.mpr ⟨j, mem_univ _, rfl⟩, ?_⟩
    exact (translate u v S k o).symm
  · intro hp; obtain ⟨z, hz, rfl⟩ := mem_image.mp hp; obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    let o (e : S) (x : Fin k) := decide (x.val < (j e).val)
    have count (e : S) : (univ.filter (fun x => o e x)).card = (j e).val := by
      simpa [o] using initial_card k (j e).val (Nat.le_of_lt_succ (j e).isLt)
    exact mem_image.mpr ⟨o, mem_univ _, by rw [translate]; simp_rw [count]; rfl⟩

open Classical in
/-- **Enumeration of realizable indegree vectors.** The number of different vertex-labeled
indegree vectors of the $k$-fold parallel expansion is the sum of $k^{|F|}$ over the acyclic
edge subsets. In particular, one orientation per original edge gives as many *distinct
vectors* as there are spanning forests (including the empty forest).

Source: R. P. Stanley's graphical-zonotope enumeration in Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2), and Gioan, [§3, p. 1355](https://www.lirmm.fr/~gioan/telecharger/2007%20Gioan%20-%20Enumerating%20degree%20sequences%20in%20digraphs%20and%20a%20cycle-cocycle%20reversing%20system%20%5BEurop.J.Comb.%5D.pdf#page=5), for the undilated enumeration. -/
public theorem indegree_count [Fintype V] (u v : E → V) (S : Finset E) (k : ℕ) :
    (univ.image (indegree u v S k)).card =
      ∑ T ∈ S.powerset, if Forest u v T then k ^ T.card else 0 := by
  classical
  let embed (d : V → ℕ) (i : V) := (d i : ℤ)
  have inj : Injective embed := fun p q eq => funext fun i => Int.ofNat_inj.mp (congrFun eq i)
  rw [← card_image_of_injective _ inj, image_image]
  change (univ.image (fun o => fun i => (indegree u v S k o i : ℤ))).card = _
  rw [score_image, card_image_of_injective, forest_sum]
  intro p q eq; funext i; exact add_left_cancel (congrFun eq i)

open Classical in
/-- **Ehrhart polynomial of a graphical zonotope.** Each forest contributes the monomial
whose degree is its edge count. The coefficient of degree $r$ therefore counts all forests
with $r$ edges. No factorials or vertex-label symmetry factors enter.

Source: Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2), attributing the coefficient formula to Stanley. -/
public noncomputable def ehrhart (u v : E → V) (S : Finset E) : Polynomial ℕ :=
  ∑ T ∈ S.powerset, if Forest u v T then Polynomial.X ^ T.card else 0

/-- **Ehrhart evaluation counts lattice points.** At every natural dilation, including
zero, evaluation counts the integer points in the real sum of graphical segments. This is
an equality for the full lattice in vertex coordinates, not just the lattice generated by
some chosen basis for the column span.

Source: Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2). -/
public theorem ehrhart_eval [Finite V] (u v : E → V) (S : Finset E) (k : ℕ) :
    (ehrhart u v S).eval k = Nat.card {p : V → ℤ // (fun i => (p i : ℝ)) ∈ zone u v S k} := by
  classical
  let _ := Fintype.ofFinite V
  have eqv : {p : V → ℤ // (fun i => (p i : ℝ)) ∈ zone u v S k} ≃ ↥(points u v S k) :=
    Equiv.subtypeEquivRight (lattice_points u v S k)
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe, forest_sum]; unfold ehrhart
  rw [Polynomial.eval_finsetSum]; apply sum_congr rfl; intro T _; split_ifs <;> simp

omit [DecidableEq V] in
open Classical in
/-- **Ehrhart coefficient by forest size.** In degree $r$ the coefficient is the number of
acyclic subsets of exactly $r$ labeled edges, with all vertices retained.

Source: Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2). -/
public theorem coefficient (u v : E → V) (S : Finset E) (r : ℕ) : (ehrhart u v S).coeff r =
    (S.powerset.filter fun T => Forest u v T ∧ T.card = r).card := by
  rw [ehrhart, Polynomial.finsetSum_coeff, card_filter]; apply sum_congr rfl; intro T _
  split_ifs <;> simp_all [Polynomial.coeff_X_pow, eq_comm]

/-- **A forest certificate using vertex cuts.** Every selected edge must have a vertex
bipartition separating its endpoints but crossing no other selected edge. This finite test
keeps parallel labels distinct, and rejects all loops without a separate case.

Source: Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2), for the forests appearing in the coefficients; the private cut per edge is an equivalent finite check. -/
@[expose] public def checkForest [Fintype V] (u v : E → V) (T : Finset E) : Bool := decide
  (∀ e ∈ T, ∃ X : Finset V, u e ∈ X ∧ v e ∉ X ∧ ∀ f ∈ T.erase e, (u f ∈ X ↔ v f ∈ X))

/-- **Correctness of the labeled-forest check.** Success certifies that every retained edge
is a bridge after all the other retained edges are allowed. When disconnected after an
edge deletion, the component containing its first endpoint supplies the certifying cut.

Source: Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2), for cycle-free edge sets, with the finite check derived here. -/
public theorem checkForest_spec [Fintype V] (u v : E → V) (T : Finset E) :
    checkForest u v T = true ↔ Forest u v T := by
  classical
  simp only [checkForest, decide_eq_true_eq]; constructor
  · intro h e he path; obtain ⟨X, inX, out, closed⟩ := h e he
    have stay {a b} (r : Relation.ReflTransGen (AdjacentUsing u v (T.erase e)) a b) :
        a ∈ X → b ∈ X := by
      induction r with
      | refl => exact id
      | tail _ adj ih =>
        obtain ⟨f, hf, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj
        · exact (closed _ hf).mp ∘ ih
        · exact (closed _ hf).mpr ∘ ih
    exact out (stay path inX)
  · intro forest e he
    let X := univ.filter (fun i => Relation.ReflTransGen (AdjacentUsing u v (T.erase e)) (u e) i)
    refine ⟨X, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩,
      fun inside => forest e he (mem_filter.mp inside).2, ?_⟩
    intro f hf; simp only [X, mem_filter, mem_univ, true_and]
    exact ⟨fun r => r.tail ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩, fun r => r.tail ⟨f, hf, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- **Unit dilation counts forests, not orientations.** For one edge copy per retained
label, the number of distinct indegree vectors equals the cardinality of the finite forest
family. Both sides include the empty configuration on an edgeless graph.

Source: Gioan, [§3, p. 1355](https://www.lirmm.fr/~gioan/telecharger/2007%20Gioan%20-%20Enumerating%20degree%20sequences%20in%20digraphs%20and%20a%20cycle-cocycle%20reversing%20system%20%5BEurop.J.Comb.%5D.pdf#page=5), on $T_G(2,1)$; Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2). -/
public theorem unit_count [Fintype V] (u v : E → V) (S : Finset E) :
    (univ.image (indegree u v S 1)).card = (S.powerset.filter fun T => checkForest u v T).card := by
  classical rw [indegree_count, card_filter]; simp [checkForest_spec]

/-- **Computable forest coefficients.** Counting the passing subsets of size $r$ computes
the coefficient of $X^r$ in the graphical Ehrhart polynomial, without searching over real
edge weights or over all orientations of many parallel copies.

Source: Bach, Beck and Rehberg, [§1, p. 2](https://arxiv.org/pdf/2409.15227v1#page=2), for Stanley's forest coefficient formula. -/
public theorem coefficient_check [Fintype V] (u v : E → V) (S : Finset E) (r : ℕ) :
    (ehrhart u v S).coeff r =
      (S.powerset.filter fun T => checkForest u v T = true ∧ T.card = r).card := by
  classical rw [coefficient]; simp only [checkForest_spec]


/-- **Labeled multigraph orientation interpretation.** For a loopless edge-indexed graph,
a direction assignment in the one-copy model realizes exactly the same vertex functions
as varying the head map of the graph's edge orientations. The count uses actual incoming
edge labels and is independent of the chosen reference orientation.

Source: Gioan, [§§2–3, pp. 1352–1355](https://www.lirmm.fr/~gioan/telecharger/2007%20Gioan%20-%20Enumerating%20degree%20sequences%20in%20digraphs%20and%20a%20cycle-cocycle%20reversing%20system%20%5BEurop.J.Comb.%5D.pdf#page=5), for in-sequences with fixed labeled vertices. -/
public theorem orientation_iff [Fintype E] [Fintype V] (G : SimpleGraph.EdgeIndexedMultigraph V E)
    (r : G.EdgeOrientation) (d : V → ℕ) :
    d ∈ univ.image (indegree r.tail r.head univ 1) ↔
      ∃ o : G.EdgeOrientation, ∀ i, d i = (univ.filter fun e => o.head e = i).card := by
  classical
  have countHead (q : ↥(univ : Finset E) → Fin 1 → Bool) (i : V) :
      indegree r.tail r.head univ 1 q i = (univ.filter (fun e =>
        (if q ⟨e, mem_univ _⟩ 0 then r.head e else r.tail e) = i)).card := by
    unfold indegree; rw [card_filter, ← sum_coe_sort (univ : Finset E)]; apply sum_congr rfl
    intro e _; rw [show (univ : Finset (Fin 1)) = {0} from by decide]; simp only [filter_singleton]
    split_ifs <;> rfl
  constructor
  · intro hd; obtain ⟨q, _, rfl⟩ := mem_image.mp hd
    let o := r.reverseOn (univ.filter (fun e => q ⟨e, mem_univ _⟩ 0 = false))
    refine ⟨o, ?_⟩; intro i; rw [countHead]; apply congrArg Finset.card; apply filter_congr
    intro e _; cases h : q ⟨e, mem_univ _⟩ 0 <;>
      simp [o, SimpleGraph.EdgeIndexedMultigraph.EdgeOrientation.reverseOn, h]
  · rintro ⟨o, hd⟩
    let q (e : ↥(univ : Finset E)) (_ : Fin 1) := decide (o.head e.val = r.head e.val)
    refine mem_image.mpr ⟨q, mem_univ _, ?_⟩; funext i; rw [countHead, hd]
    apply congrArg Finset.card; apply filter_congr; intro e _
    have pair := Sym2.eq_iff.mp ((o.ends_eq e).symm.trans (r.ends_eq e))
    rcases pair with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [q, h]; grind

omit [DecidableEq E] in
/-- **Dilation of the real zonotope.** The segment description at $k$ is exactly a scalar
dilate of the segment description at one, including the case $k=0$. No independence of
columns or connectedness is necessary.

Source: Bach, Beck and Rehberg, [§1, pp. 1–2](https://arxiv.org/pdf/2409.15227v1#page=2), for the definition of the dilated lattice-point enumerator. -/
public theorem dilation (u v : E → V) (S : Finset E) (k : ℕ) :
    zone u v S k = (fun p : V → ℝ => (k : ℝ) • p) '' zone u v S 1 := by
  ext x; constructor
  · rintro ⟨j, h, rfl⟩; by_cases zero : k = 0
    · subst k; refine ⟨0, ⟨0, by simp, by simp⟩, ?_⟩; simp only [Nat.cast_zero, zero_smul]
      symm; apply sum_eq_zero; intro e he; have b := h e he
      rw [show j e = 0 from le_antisymm (by simpa using b.2) b.1, zero_smul]
    · have pos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
      refine ⟨_, ⟨fun e => j e / k, ?_, rfl⟩, ?_⟩
      · intro e he; simpa only [Nat.cast_one] using
          And.intro (div_nonneg (h e he).1 pos.le) ((div_le_one pos).mpr (h e he).2)
      · dsimp only; rw [Finset.smul_sum]; apply sum_congr rfl; intro e _
        rw [smul_smul]; congr 1; field_simp
  · rintro ⟨q, ⟨j, h, rfl⟩, rfl⟩; refine ⟨fun e => (k : ℝ) * j e, ?_, ?_⟩
    · intro e he; have b := h e he; simp only [Nat.cast_one] at b
      exact ⟨mul_nonneg (by positivity) b.1,
        (mul_le_mul_of_nonneg_left b.2 (by positivity)).trans_eq (mul_one _)⟩
    · simp [Finset.smul_sum, smul_smul]

end EndpointMapMultigraph.ScoreZonotope
