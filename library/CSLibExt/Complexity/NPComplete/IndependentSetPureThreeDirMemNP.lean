/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDirDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.IntegralWitness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Tactic.FinCases

/-!
# INDEPENDENT SET on PURE-3-DIR graphs belongs to NP

In affine coordinates with constant sum, each of three possible directions fixes one
coordinate. A segment then has three lower bounds, with equality in the fixed coordinate.
The intersection tests are linear once the order of each pair of bounds is known. Scaling,
rounding down and applying `IntegralWitness.small_equalities` give a short integer drawing.
Only edge endpoints need rows. A separate induced embedding of an edgeless graph certifies
the independent set, which can be exponentially large in the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity (isPolyTime_fst)
open Cslib.Complexity.IntegralWitness (small_equalities)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polyLengthLe polySize)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open PureKDirGraphRecognition (IsPureKDirGraph)
open SimpleGraph (Segment)

private abbrev Dir := Fin 3
private abbrev Point := ℝ × ℝ
private abbrev Triple (α : Type) := Dir → α

private def total {α : Type} [Add α] (a : Triple α) := a 0 + a 1 + a 2

private def Meet {α : Type} [LinearOrder α] [Add α] (T : α) (d e : Dir)
    (a b : Triple α) : Prop :=
  b d ≤ a d ∧ a e ≤ b e ∧ total (fun i => max (a i) (b i)) ≤ T

/-! ### Affine coordinates for the three directions -/

noncomputable section

private def weight (s : Triple ℝ) (i : Dir) := s (i + 1) - s (i + 2)

private def coord (s : Triple ℝ) (T : ℝ) (p : Point) (i : Dir) :=
  T / 3 + weight s i * (p.2 - s i * p.1)

private theorem coord_total (s : Triple ℝ) (T : ℝ) (p : Point) : total (coord s T p) = T := by
  simp only [total, coord, weight, show (0 : Dir) + 1 = 1 by decide,
    show (0 : Dir) + 2 = 2 by decide, show (1 : Dir) + 1 = 2 by decide,
    show (1 : Dir) + 2 = 0 by decide, show (2 : Dir) + 1 = 0 by decide,
    show (2 : Dir) + 2 = 1 by decide]
  ring

private theorem cycle (a : Triple ℝ) (i : Dir) :
    a i + a (i + 1) + a (i + 2) = total a := by
  fin_cases i <;> simp [total, Fin.reduceAdd] <;> ring

variable {s : Triple ℝ} {T : ℝ} {p q : Point} {d : Dir}

private theorem coord_eq (hs : Function.Injective s) (T : ℝ) (p q : Point) (i : Dir) :
    coord s T p i = coord s T q i ↔ q.2 - p.2 = s i * (q.1 - p.1) := by
  have h : weight s i ≠ 0 := sub_ne_zero.mpr (hs.ne (by fin_cases i <;> decide))
  rw [coord, coord, add_right_inj, mul_right_inj' h]
  constructor <;> intro he <;> linarith

private theorem coord_inj (hs : Function.Injective s) (hd : coord s T p d = coord s T q d)
    (he : coord s T p (d + 1) = coord s T q (d + 1)) : p = q := by
  rw [coord_eq hs] at hd he
  have hx := (mul_right_cancel₀ (show s d - s (d + 1) ≠ 0 from
    sub_ne_zero.mpr (hs.ne (by fin_cases d <;> decide)))
    (show (q.1 - p.1) * (s d - s (d + 1)) = 0 * (s d - s (d + 1)) by linarith))
  exact Prod.ext (by linarith) (by rw [hx, mul_zero] at hd; linarith)

private theorem coord_surj (hs : Function.Injective s) (z : Triple ℝ) (hz : total z = T) :
    ∃ p, coord s T p = z := by
  let u := fun i => (z i - T / 3) / weight s i
  let x := (u 0 - u 1) / (s 1 - s 0)
  let p : Point := (x, u 0 + s 0 * x)
  have hx : x * (s 1 - s 0) = u 0 - u 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr (hs.ne (by decide)))
  have h (i : Dir) (hi : p.2 - s i * p.1 = u i) : coord s T p i = z i := by
    rw [coord, hi, show u i = (z i - T / 3) / weight s i from rfl,
      mul_div_cancel₀ _ (show weight s i ≠ 0 from
        sub_ne_zero.mpr (hs.ne (by fin_cases i <;> decide)))]
    ring
  have h₀ := h 0 (by dsimp [p]; ring)
  have h₁ := h 1 (by dsimp only [p]; linarith)
  have ht := coord_total s T p
  unfold total at ht hz
  refine ⟨p, funext fun i => ?_⟩
  fin_cases i
  · exact h₀
  · exact h₁
  · change coord s T p 2 = z 2
    linarith

private def lower (s : Triple ℝ) (T : ℝ) (p q : Point) (i : Dir) :=
  min (coord s T p i) (coord s T q i)

private theorem interpolate (s : Triple ℝ) (T : ℝ) (p q : Point) (t : ℝ) (i : Dir) :
    coord s T (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) i =
      coord s T p i + t * (coord s T q i - coord s T p i) := by
  simp only [coord]
  ring

private theorem between_param {a b z : ℝ} (hab : a ≠ b) (h : min a b ≤ z) (k : z ≤ max a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = a + t * (b - a) := by
  refine ⟨(z - a) / (b - a), ?_, ?_, by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]; ring⟩
  · rcases lt_or_gt_of_ne hab with h' | h'
    · rw [min_eq_left h'.le] at h
      exact div_nonneg (by linarith) (by linarith)
    · rw [max_eq_left h'.le] at k
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases lt_or_gt_of_ne hab with h' | h'
    · rw [max_eq_right h'.le] at k
      rw [div_le_iff₀ (by linarith : 0 < b - a)]
      linarith
    · rw [min_eq_right h'.le] at h
      rw [div_le_iff_of_neg (by linarith : b - a < 0)]
      linarith

private def Along (s : Triple ℝ) (d : Dir) (p q : Point) : Prop :=
  p.1 < q.1 ∧ q.2 - p.2 = s d * (q.1 - p.1)

private theorem coord_varies (hs : Function.Injective s) (T : ℝ) (h : Along s d p q) :
    coord s T p (d + 1) ≠ coord s T q (d + 1) := by
  intro he
  have := coord_inj hs ((coord_eq hs T p q d).mpr h.2) he
  exact h.1.ne (congrArg Prod.fst this)

private theorem lower_lt (hs : Function.Injective s) (T : ℝ) (h : Along s d p q) :
    total (lower s T p q) < T := by
  rw [← cycle _ d]
  have hp := (cycle (coord s T p) d).trans (coord_total s T p)
  have hq := (cycle (coord s T q) d).trans (coord_total s T q)
  have ha (i) : lower s T p q i ≤ coord s T p i := min_le_left _ _
  have hb (i) : lower s T p q i ≤ coord s T q i := min_le_right _ _
  rcases lt_or_gt_of_ne (coord_varies hs T h) with h' | h'
  · linarith [hb d, ha (d + 1), hb (d + 2)]
  · linarith [ha d, hb (d + 1), ha (d + 2)]

private theorem segment_iff (hs : Function.Injective s) (T : ℝ) (h : Along s d p q) (r : Point) :
    r ∈ Segment p q ↔ coord s T r d = lower s T p q d ∧
      ∀ i, lower s T p q i ≤ coord s T r i := by
  have hd := (coord_eq hs T p q d).mpr h.2
  have hl : lower s T p q d = coord s T p d := min_eq_left hd.le
  rw [hl]
  constructor
  · rintro ⟨t, ht, ht', hx, hy⟩
    rw [show r = (_, _) from Prod.ext hx hy]
    constructor
    · rw [interpolate, hd, sub_self, mul_zero, add_zero]
    · intro i
      rw [interpolate]
      have ha : lower s T p q i ≤ coord s T p i := min_le_left _ _
      have hb : lower s T p q i ≤ coord s T q i := min_le_right _ _
      linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left hb ht]
  · rintro ⟨hr, hle⟩
    have hu : coord s T r (d + 1) ≤ max (coord s T p (d + 1)) (coord s T q (d + 1)) := by
      have hp := (cycle (coord s T p) d).trans (coord_total s T p)
      have hq := (cycle (coord s T q) d).trans (coord_total s T q)
      have ht := (cycle (coord s T r) d).trans (coord_total s T r)
      rcases min_le_iff.mp (hle (d + 2)) with le | le
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    obtain ⟨t, ht, ht', he⟩ := between_param (coord_varies hs T h) (hle (d + 1)) hu
    have eq : r = (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) := by
      apply coord_inj (d := d) (T := T) hs
      · rw [interpolate, hr, hd, sub_self, mul_zero, add_zero]
      · rw [interpolate, he]
    exact ⟨t, ht, ht', congrArg Prod.fst eq, congrArg Prod.snd eq⟩

-- The spare coordinate takes up the slack, even if the two fixed directions agree.
private theorem fill (z : Triple ℝ) (k : Dir) (h : total z ≤ T) :
    ∃ w : Triple ℝ, total w = T ∧ (∀ i, z i ≤ w i) ∧ ∀ i, i ≠ k → w i = z i := by
  refine ⟨fun i => z i + if i = k then T - total z else 0, ?_, ?_, ?_⟩
  · rw [← cycle _ k, ite_eq_left rfl, ite_eq_right (show k + 1 ≠ k by fin_cases k <;> decide),
      ite_eq_right (show k + 2 ≠ k by fin_cases k <;> decide)]
    linarith [cycle z k]
  · intro i
    dsimp
    split <;> linarith
  · intro i hi
    simp [hi]

private theorem intersect_iff {u v : Point} {e : Dir} (hs : Function.Injective s) (T : ℝ)
    (hp : Along s d p q) (hu : Along s e u v) :
    (Segment p q ∩ Segment u v).Nonempty ↔ Meet T d e (lower s T p q) (lower s T u v) := by
  let z := fun i => max (lower s T p q i) (lower s T u v i)
  constructor
  · rintro ⟨r, hr, hr'⟩
    obtain ⟨ha, hb⟩ := (segment_iff hs T hp r).mp hr
    obtain ⟨hc, hd⟩ := (segment_iff hs T hu r).mp hr'
    have h (i) : z i ≤ coord s T r i := max_le (hb i) (hd i)
    exact ⟨ha ▸ hd d, hc ▸ hb e, (add_le_add (add_le_add (h 0) (h 1)) (h 2)).trans
      (coord_total s T r).le⟩
  · rintro ⟨ha, hb, hc⟩
    obtain ⟨k, hk, hk'⟩ := (show ∀ d e : Dir, ∃ k, d ≠ k ∧ e ≠ k by decide) d e
    obtain ⟨w, ht, hz, he⟩ := fill z k hc
    obtain ⟨r, hr⟩ := coord_surj hs w ht
    refine ⟨r, (segment_iff hs T hp r).mpr ?_, (segment_iff hs T hu r).mpr ?_⟩
    · rw [hr, he d hk]
      exact ⟨max_eq_left ha, fun i => (le_max_left _ _).trans (hz i)⟩
    · rw [hr, he e hk']
      exact ⟨max_eq_right hb, fun i => (le_max_right _ _).trans (hz i)⟩

private theorem realize (hs : Function.Injective s) (d : Dir) (a : Triple ℝ) (ha : total a < T) :
    ∃ p q, Along s d p q ∧ lower s T p q = a := by
  obtain ⟨b, hb, hba, hb'⟩ := fill a (d + 1) ha.le
  obtain ⟨c, hc, hca, hc'⟩ := fill a (d + 2) ha.le
  obtain ⟨p, hp⟩ := coord_surj hs b hb
  obtain ⟨q, hq⟩ := coord_surj hs c hc
  have slope : q.2 - p.2 = s d * (q.1 - p.1) := by
    rw [← coord_eq hs T p q, hp, hq, hb' d (by fin_cases d <;> decide),
      hc' d (by fin_cases d <;> decide)]
  have lo : lower s T p q = a := by
    funext i
    rw [lower, hp, hq]
    by_cases hi : i = d + 1
    · rw [hc' i (by rw [hi]; fin_cases d <;> decide), min_eq_right (hba i)]
    · rw [hb' i hi, min_eq_left (hca i)]
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact ⟨p, q, ⟨h, slope⟩, lo⟩
  · have eq : p = q := Prod.ext h (by rw [h, sub_self, mul_zero] at slope; linarith)
    have : a = coord s T q := by rw [← lo, eq]; funext; simp [lower]
    rw [this, coord_total] at ha
    exact (lt_irrefl _ ha).elim
  · refine ⟨q, p, ⟨h, by linarith⟩, ?_⟩
    rw [← lo]
    funext i
    exact min_comm _ _

private def Drawing {V α : Type} [LinearOrder α] [Add α] (G : V → V → Prop) (T : α)
    (c : V → Dir) (a : V → Triple α) : Prop :=
  (∀ v, total (a v) < T) ∧ ∀ u v, u ≠ v →
    (G u v ↔ Meet T (c u) (c v) (a u) (a v)) ∧ (G u v → c u ≠ c v)

private theorem toDrawing {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsPureKDirGraph 3 G) :
    ∃ (T : ℕ) (c : Fin n → Dir) (a : Fin n → Triple ℝ),
      (∀ v i, 0 ≤ a v i) ∧ Drawing G.Adj (T : ℝ) c a := by
  classical
  obtain ⟨t, p, q, b, hseg, hpar, hadj⟩ := h
  obtain ⟨S, hsub, hcard⟩ := Infinite.exists_superset_card_eq (Finset.univ.image t) 3
    (Finset.card_image_le.trans (by simp))
  let s : Triple ℝ := S.orderEmbOfFin hcard
  have hs : Function.Injective s := (S.orderEmbOfFin hcard).injective
  have cov (v : Fin n) : ∃ i, s i = t (b v) := by
    change t (b v) ∈ Set.range (S.orderEmbOfFin hcard)
    rw [Finset.range_orderEmbOfFin]
    exact hsub (Finset.mem_image_of_mem t (Finset.mem_univ _))
  choose c hc using cov
  have h (v) : Along s (c v) (p v) (q v) := by rw [Along, hc]; exact hseg v
  obtain ⟨B, hB⟩ := Finite.bddAbove_range fun r : Fin n × Dir =>
    -3 * lower s 0 (p r.1) (q r.1) r.2
  obtain ⟨T, hT⟩ := exists_nat_ge B
  refine ⟨T, c, fun v => lower s T (p v) (q v), ?_, fun v => lower_lt hs T (h v), ?_⟩
  · intro v i
    have hm : -3 * lower s 0 (p v) (q v) i ≤ B := hB (Set.mem_range_self (v, i))
    change 0 ≤ lower s T (p v) (q v) i
    rw [lower, le_min_iff]
    have hp : lower s 0 (p v) (q v) i ≤ coord s 0 (p v) i := min_le_left _ _
    have hq : lower s 0 (p v) (q v) i ≤ coord s 0 (q v) i := min_le_right _ _
    unfold coord at hp hq ⊢
    constructor <;> linarith
  · intro u v huv
    refine ⟨(hadj u v huv).trans (intersect_iff hs T (h u) (h v)), fun he heq => ?_⟩
    exact ((hadj u v huv).mp he).ne_empty (hpar u v huv (by rw [← hc, ← hc, heq]))

private theorem ofDrawing {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Dir}
    {a : Fin n → Triple ℝ} (h : Drawing G.Adj T c a) : IsPureKDirGraph 3 G := by
  let s : Triple ℝ := fun i => i.val
  have hs : Function.Injective s := fun i j he => Fin.ext (Nat.cast_injective (R := ℝ) he)
  choose p q hseg hl using fun v => realize hs (c v) (a v) (h.1 v)
  have adj (u v) (hne : u ≠ v) : G.Adj u v ↔
      (Segment (p u) (q u) ∩ Segment (p v) (q v)).Nonempty := by
    rw [intersect_iff hs T (hseg u) (hseg v), hl, hl]
    exact (h.2 u v hne).1
  refine ⟨s, p, q, c, hseg, fun u v hne he => ?_, adj⟩
  rw [← Set.not_nonempty_iff_eq_empty, ← adj u v hne]
  exact fun ha => (h.2 u v hne).2 ha (hs he)

/-! ### Replacing real coordinates by integers -/

variable {V : Type} [Finite V] {G : V → V → Prop} {c : V → Dir}

-- One scale works even when the family of positive gaps is empty.
private theorem scale {I : Type} [Finite I] (g : I → ℝ) :
    ∃ M : ℕ, 0 < (M : ℝ) ∧ ∀ i, 0 < g i → 3 < (M : ℝ) * g i := by
  obtain ⟨B, hb⟩ := Finite.bddAbove_range (fun i => 3 / g i)
  obtain ⟨M, hm⟩ := exists_nat_gt (max B 0)
  exact ⟨M, (le_max_right _ _).trans_lt hm, fun i hi => (div_lt_iff₀ hi).mp
    ((hb (Set.mem_range_self i)).trans_lt ((le_max_left _ _).trans_lt hm))⟩

private theorem discretize {t : ℕ} {a : V → Triple ℝ} (ha : ∀ v i, 0 ≤ a v i)
    (h : Drawing G (t : ℝ) c a) : ∃ (T : ℕ) (b : V → Triple ℕ), Drawing G T c b := by
  let z := fun u v i => max (a u i) (a v i)
  let g : (V × V × Dir) ⊕ (V × V) → ℝ := Sum.elim
    (fun r => a r.1 r.2.2 - a r.2.1 r.2.2) (fun r => total (z r.1 r.2) - t)
  obtain ⟨M, hm, hg⟩ := scale g
  let f := fun x : ℝ => ⌊(M : ℝ) * x⌋₊
  have mono : Monotone f := fun _ _ hle => Nat.floor_mono (mul_le_mul_of_nonneg_left hle hm.le)
  have cmp (u v i) : f (a u i) ≤ f (a v i) ↔ a u i ≤ a v i := by
    refine ⟨fun he => ?_, fun h' => mono h'⟩
    by_contra! h'
    have gap : 3 < M * (a u i - a v i) := hg (.inl (u, v, i)) (sub_pos.mpr h')
    have hf : (f (a u i) : ℝ) ≤ f (a v i) := by exact_mod_cast he
    dsimp only [f] at hf
    linarith [Nat.floor_le (mul_nonneg hm.le (ha v i)), Nat.lt_floor_add_one ((M : ℝ) * a u i)]
  have upper (x : Triple ℝ) (hx : ∀ i, 0 ≤ x i) :
      (↑(total (fun i => f (x i)) : ℕ) : ℝ) ≤ M * total x := by
    have he (i) : (f (x i) : ℝ) ≤ M * x i := Nat.floor_le (mul_nonneg hm.le (hx i))
    simp only [total, Nat.cast_add, mul_add]
    exact add_le_add (add_le_add (he 0) (he 1)) (he 2)
  have sums (u v) : total (fun i => f (z u v i)) ≤ M * t ↔ total (z u v) ≤ (t : ℝ) := by
    constructor
    · intro he
      by_contra! h'
      have gap : 3 < M * (total (z u v) - t) := hg (.inr (u, v)) (sub_pos.mpr h')
      have hf : (↑(total (fun i => f (z u v i)) : ℕ) : ℝ) ≤ (M : ℝ) * t := by exact_mod_cast he
      simp only [total, f, Nat.cast_add] at hf gap
      linarith [Nat.lt_floor_add_one ((M : ℝ) * z u v 0),
        Nat.lt_floor_add_one ((M : ℝ) * z u v 1), Nat.lt_floor_add_one ((M : ℝ) * z u v 2)]
    · intro he
      have hf := (upper (z u v) (fun i => le_max_of_le_left (ha u i))).trans
        (mul_le_mul_of_nonneg_left he hm.le)
      exact_mod_cast hf
  refine ⟨M * t, fun v i => f (a v i), fun v => ?_, fun u v huv => ⟨?_, (h.2 u v huv).2⟩⟩
  · have hf := (upper (a v) (ha v)).trans_lt (mul_lt_mul_of_pos_left (h.1 v) hm)
    exact_mod_cast hf
  · rw [(h.2 u v huv).1]
    simp only [Meet, cmp, ← mono.map_max, ← sums u v, z]

end

/-! ### A polynomial bit bound for the thresholds -/

private def width (m n : ℕ) := (2 * ((n + m + 1) * 4) + 1) * m

private def dot {J : Type} [Fintype J] (a : J → ℤ) (x : J → ℕ) := ∑ j, a j * (x j : ℤ)

-- Freeze the truth value of every weak inequality. A false one gives a strict reverse
-- inequality. One nonnegative slack per test converts these to integer equalities.
private theorem freeze {I J : Type} [Fintype I] [Fintype J] (A : I → J → ℤ)
    (hA : ∀ i j, |A i j| ≤ 4) (x : J → ℕ) :
    ∃ y : J → ℕ, (∀ i, dot (A i) y ≤ 0 ↔ dot (A i) x ≤ 0) ∧
      ∀ j, (y j).size ≤ width (Fintype.card I) (Fintype.card J) := by
  classical
  let B := fun i j => if dot (A i) x ≤ 0 then A i j else -A i j
  let b : I → ℤ := fun i => if dot (A i) x ≤ 0 then 0 else -1
  let C : I → J ⊕ I → ℤ := fun i => Sum.elim (B i) (fun k => if i = k then 1 else 0)
  have ev (i) (z : J ⊕ I → ℕ) : dot (C i) z = dot (B i) (z ∘ Sum.inl) + z (.inr i) := by
    simp [dot, Fintype.sum_sum_type, C, ite_mul]
  have fixed (i) (y : J → ℕ) : dot (B i) y ≤ b i ↔ (dot (A i) y ≤ 0 ↔ dot (A i) x ≤ 0) := by
    by_cases h : dot (A i) x ≤ 0
    · simp [B, b, h]
    · have hn : dot (B i) y = -dot (A i) y := by
        have eq : B i = fun j => -A i j := by funext; simp [B, h]
        simp [eq, dot, Finset.sum_neg_distrib]
      rw [hn, show b i = -1 by simp [b, h]]
      omega
  have hC (i j) : |C i j| ≤ ((4 : ℕ) : ℤ) := by
    cases j with
    | inl j => simp only [C, Sum.elim_inl, B]; split <;> simpa using hA i j
    | inr k => simp only [C, Sum.elim_inr]; split <;> norm_num
  have hb (i) : |b i| ≤ ((4 : ℕ) : ℤ) := by unfold b; split <;> norm_num
  let z : J ⊕ I → ℕ := Sum.elim x fun i => (b i - dot (B i) x).toNat
  have hz (i) : dot (C i) z = b i := by
    rw [ev]
    change dot (B i) x + ↑(b i - dot (B i) x).toNat = b i
    have := (fixed i x).mpr Iff.rfl
    omega
  obtain ⟨w, hw, hsmall⟩ := small_equalities C b 4 hC hb ⟨z, hz⟩
  refine ⟨w ∘ Sum.inl, fun i => (fixed i _).mp ?_, fun j => Nat.size_le.mpr ?_⟩
  · have he := (ev i w).symm.trans (hw i)
    exact (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans he.le
  · have hj := hsmall (.inl j)
    rw [Fintype.card_sum] at hj
    unfold width
    rw [pow_mul]
    exact hj.trans_le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

private def bits (r : ℕ) := width (r * (r * 3) + (r * r + r)) (r * 3 + 1)

-- Test every ordered coordinate comparison, then the sum of the three selected maxima
-- against the cap. The last family tests the reverse of each row's strict slack condition.
-- There are at most four signed terms per test, so a uniform coefficient bound of four suffices.
private theorem compress {V : Type} [Fintype V] {G : V → V → Prop} {c : V → Dir}
    {t : ℕ} {a : V → Triple ℕ} (h : Drawing G t c a) :
    ∃ (T : ℕ) (b : V → Triple ℕ), Drawing G T c b ∧ T.size ≤ bits (Fintype.card V) ∧
      ∀ v i, (b v i).size ≤ bits (Fintype.card V) := by
  classical
  let I := (V × V × Dir) ⊕ (V × V) ⊕ V
  let J := Option (V × Dir)
  let x : J → ℕ := fun j => j.elim t fun r => a r.1 r.2
  let δ : J → J → ℤ := fun j k => if j = k then 1 else 0
  let col := fun u v i => if a u i ≤ a v i then v else u
  let row := fun (f : Dir → V) j =>
    δ (some (f 0, 0)) j + δ (some (f 1, 1)) j + δ (some (f 2, 2)) j - δ none j
  let A : I → J → ℤ := Sum.elim (fun r j => δ (some (r.1, r.2.2)) j - δ (some r.2) j)
    (Sum.elim (fun r => row (col r.1 r.2)) (fun v j => -row (fun _ => v) j))
  have hδ (j k) : 0 ≤ δ j k ∧ δ j k ≤ 1 := by unfold δ; split <;> omega
  have hr (f j) : |row f j| ≤ 4 := by
    unfold row
    have := hδ (some (f 0, 0)) j
    have := hδ (some (f 1, 1)) j
    have := hδ (some (f 2, 2)) j
    have := hδ none j
    rw [abs_le]
    omega
  have hA (i j) : |A i j| ≤ 4 := by
    rcases i with r | r | v
    · change |δ (some (r.1, r.2.2)) j - δ (some r.2) j| ≤ 4
      rw [abs_le]
      have := hδ (some (r.1, r.2.2)) j
      have := hδ (some r.2) j
      omega
    · exact hr (col r.1 r.2) j
    · change |-row (fun _ => v) j| ≤ 4
      rw [abs_neg]
      exact hr (fun _ => v) j
  have he (f : Dir → V) (y : J → ℕ) : dot (row f) y =
      ↑(total (fun i => y (some (f i, i))) : ℕ) - (y none : ℤ) := by
    simp only [row, dot, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [δ, ite_mul, total]
  obtain ⟨y, hy, hsize⟩ := freeze A hA x
  let b : V → Triple ℕ := fun v i => y (some (v, i))
  have size (j) : (y j).size ≤ bits (Fintype.card V) := by
    simpa [I, J, Dir, bits] using hsize j
  have cmp (u v i) : b u i ≤ b v i ↔ a u i ≤ a v i := by
    have hcmp := hy (.inl (u, v, i))
    simp only [A, Sum.elim_inl, dot, sub_mul, Finset.sum_sub_distrib, sub_nonpos,
      δ, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, Int.ofNat_le] at hcmp
    exact hcmp
  refine ⟨y none, b, ⟨fun v => ?_, fun u v huv => ⟨?_, (h.2 u v huv).2⟩⟩, size _, fun v i => size _⟩
  · have neg (z : J → ℕ) : dot (A (.inr (.inr v))) z = -dot (row (fun _ => v)) z := by
      simp [A, dot, Finset.sum_neg_distrib]
    have hv := hy (.inr (.inr v))
    rw [neg, neg, he (fun _ => v) y, he (fun _ => v) x, neg_nonpos, neg_nonpos,
      sub_nonneg, sub_nonneg, Int.ofNat_le, Int.ofNat_le] at hv
    exact lt_of_not_ge (mt hv.mp (not_le.mpr (h.1 v)))
  · have hmax (i) : b (col u v i) i = max (b u i) (b v i) := by
      unfold col
      split
      · exact (max_eq_right ((cmp _ _ _).mpr ‹_›)).symm
      · exact (max_eq_left (le_of_not_ge (mt (cmp _ _ _).mp ‹_›))).symm
    have hmax' (i) : a (col u v i) i = max (a u i) (a v i) := by
      unfold col
      split
      · exact (max_eq_right ‹_›).symm
      · exact (max_eq_left (le_of_not_ge ‹_›)).symm
    have hv := hy (.inr (.inl (u, v)))
    change dot (row (col u v)) y ≤ 0 ↔ dot (row (col u v)) x ≤ 0 at hv
    rw [he, he, sub_nonpos, sub_nonpos, Int.ofNat_le, Int.ofNat_le] at hv
    change total (fun i => b (col u v i) i) ≤ y none ↔ total (fun i => a (col u v i) i) ≤ t at hv
    simp only [hmax, hmax'] at hv
    rw [(h.2 u v huv).1, Meet, Meet, cmp, cmp, hv]

/-! ### Rows for the endpoints in the input -/

private abbrev Instance := TriangleFreeIndependentSetInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Bits := List Bool

private def dir (r : Row) : Dir := if r.2.1 = 0 then 0 else if r.2.1 = 1 then 1 else 2

private def bounds (r : Row) : Triple ℕ :=
  ![r.2.2.1, r.2.2.2.1, r.2.2.2.2]

private def Listed (rs : List Row) (v : ℕ) := ∃ r ∈ rs, v = r.1

private def Linked (i : Instance) (u v : ℕ) := (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1

private def Valid (i : Instance) (t : ℕ) (rs : List Row) : Prop :=
  (∀ e ∈ i.2.1, Listed rs e.1 ∧ Listed rs e.2) ∧
    ∀ r ∈ rs, r.1 < i.1 ∧ r.2.1 < 3 ∧ total (bounds r) < t ∧
      ∀ s ∈ rs, r.1 ≠ s.1 →
        (Linked i r.1 s.1 ↔ Meet t (dir r) (dir s) (bounds r) (bounds s)) ∧
        (Linked i r.1 s.1 → dir r ≠ dir s)

private theorem adj_iff {i : Instance} {u v : Fin i.1} (h : u ≠ v) :
    (Graph i).Adj u v ↔ Linked i u v := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, and_iff_right h]
  rfl

private theorem meet_cast (t : ℕ) (d e : Dir) (a b : Triple ℕ) :
    Meet (t : ℝ) d e (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ↔ Meet t d e a b := by
  simp only [Meet, total]
  norm_cast

-- Missing vertices are isolated. Give each a fresh level above every listed segment.
private def isolated (t v : ℕ) : Triple ℝ := ![(t : ℝ) + v + 1, -(t : ℝ) - v - 2, 0]

private theorem separated (t v : ℕ) (a : Triple ℕ) :
    ¬total (fun i => max (isolated t v i) (a i : ℝ)) ≤ (t : ℝ) := by
  intro h
  have h₀ := le_max_left (isolated t v 0) (a 0 : ℝ)
  have h₁ := le_max_right (isolated t v 1) (a 1 : ℝ)
  have h₂ := le_max_right (isolated t v 2) (a 2 : ℝ)
  unfold total at h
  change (t : ℝ) + v + 1 ≤ _ at h₀
  linarith [Nat.cast_nonneg (α := ℝ) v, Nat.cast_nonneg (α := ℝ) (a 1),
    Nat.cast_nonneg (α := ℝ) (a 2)]

private theorem sound {i : Instance} {t : ℕ} {rs : List Row} (h : Valid i t rs) :
    IsPureKDirGraph 3 (Graph i) := by
  classical
  let R (v : Fin i.1) (hv : Listed rs v) := Classical.choose hv
  have mem (v : Fin i.1) (hv : Listed rs v) : R v hv ∈ rs ∧ v.val = (R v hv).1 :=
    Classical.choose_spec hv
  let c := fun v : Fin i.1 => if hv : Listed rs v then dir (R v hv) else (0 : Dir)
  let a := fun v : Fin i.1 => if hv : Listed rs v then fun j => (bounds (R v hv) j : ℝ)
    else isolated t v
  refine ofDrawing (c := c) (a := a) (T := t) ⟨fun v => ?_, fun u v huv => ?_⟩
  · dsimp only [a]
    split
    · rename_i hv
      have ht := (h.2 _ (mem v hv).1).2.2.1
      simp only [total] at ht ⊢
      exact_mod_cast ht
    · change (t : ℝ) + v.val + 1 + (-(t : ℝ) - v.val - 2) + 0 < t
      linarith [Nat.cast_nonneg (α := ℝ) t]
  · rw [adj_iff huv]
    have both : Linked i u v → Listed rs u ∧ Listed rs v := by
      rintro (e | e)
      · exact h.1 _ e
      · exact (h.1 _ e).symm
    by_cases hu : Listed rs u <;> by_cases hv : Listed rs v
    · simp only [a, c, dite_eq_left hu, dite_eq_left hv, meet_cast]
      have hu' := mem u hu
      have hv' := mem v hv
      have ne : (R u hu).1 ≠ (R v hv).1 := by rw [← hu'.2, ← hv'.2]; exact Fin.val_ne_of_ne huv
      have hh := (h.2 _ hu'.1).2.2.2 _ hv'.1 ne
      rwa [← hu'.2, ← hv'.2] at hh
    · refine ⟨iff_of_false (fun e => hv (both e).2) (fun hm => ?_), fun e => (hv (both e).2).elim⟩
      have hs := hm.2.2
      simp only [a, dite_eq_left hu, dite_eq_right hv] at hs
      exact separated t v (bounds (R u hu)) (by simpa only [max_comm] using hs)
    · refine ⟨iff_of_false (fun e => hu (both e).1) (fun hm => ?_), fun e => (hu (both e).1).elim⟩
      have hs := hm.2.2
      simp only [a, dite_eq_right hu, dite_eq_left hv] at hs
      exact separated t u (bounds (R v hv)) hs
    · refine ⟨iff_of_false (fun e => hu (both e).1) (fun hm => ?_), fun e => (hu (both e).1).elim⟩
      simp only [Meet, c, a, dite_eq_right hu, dite_eq_right hv] at hm
      have eq := le_antisymm hm.2.1 hm.1
      change (t : ℝ) + u.val + 1 = (t : ℝ) + v.val + 1 at eq
      exact huv (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))

private def record (v : ℕ) (d : Dir) (a : Triple ℕ) : Row := (v, d.val, a 0, a 1, a 2)

private theorem dir_record (v : ℕ) (d : Dir) (a : Triple ℕ) : dir (record v d a) = d := by
  fin_cases d <;> rfl

private theorem bounds_record (v : ℕ) (d : Dir) (a : Triple ℕ) : bounds (record v d a) = a := by
  funext i
  fin_cases i <;> rfl

private def Small (n B : ℕ) (r : Row) :=
  r.1 < n ∧ r.2.1 < 3 ∧ ∀ j, (bounds r j).size ≤ B

private theorem complete {i : Instance} (h : WellFormed i) :
    ∃ (t : ℕ) (rs : List Row), Valid i t rs ∧ rs.length ≤ 2 * i.2.1.length ∧
      t.size ≤ bits rs.length ∧ ∀ r ∈ rs, Small i.1 (bits rs.length) r := by
  classical
  let ids := (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ ids
  have card : S.card ≤ 2 * i.2.1.length := by
    have hs : S.card ≤ ids.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ _ _ e => Fin.ext e)
    exact hs.trans (by simpa [ids, two_mul] using
      (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset_card_le)
  obtain ⟨T, c, a, ha, hd⟩ := toDrawing h.2.1
  have sub : Drawing (fun u v : S => (Graph i).Adj u v) (T : ℝ)
      (fun v => c v) (fun v => a v) :=
    ⟨fun v => hd.1 v, fun u v huv => hd.2 u v (fun he => huv (Subtype.ext he))⟩
  obtain ⟨t, b, hb⟩ := discretize (V := S) (a := fun v => a v) (fun v j => ha v j) sub
  obtain ⟨t', b', hb', ht, hs⟩ := compress hb
  let f := fun v : S => record v.val.val (c v) (b' v)
  let rs := S.attach.toList.map f
  have len : rs.length = Fintype.card S := by simp [rs]
  have present (v : ℕ) (hv : v < i.1) (hm : v ∈ ids) : Listed rs v := by
    let u : S := ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    exact ⟨f u, List.mem_map.mpr ⟨u, by simp, rfl⟩, rfl⟩
  refine ⟨t', rs, ⟨fun e he => ?_, fun r hr => ?_⟩, by simpa [rs] using card,
    by rwa [len], fun r hr => ?_⟩
  · obtain ⟨hu, hv, -⟩ := h.1.2 e he
    exact ⟨present _ hu (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem he))),
      present _ hv (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem he)))⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨u.val.isLt, (c u).isLt, ?_, fun s hmem hne => ?_⟩
    · simp only [f, bounds_record]
      exact hb'.1 u
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hmem
      have ne : u.val ≠ v.val := fun he => hne (congrArg Fin.val he)
      have hh := hb'.2 u v (fun he => ne (congrArg Subtype.val he))
      simp only [adj_iff ne] at hh
      simp only [f, dir_record, bounds_record]
      exact hh
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨v.val.isLt, (c v).isLt, ?_⟩
    simp only [len, f, bounds_record]
    exact hs v

/-! ### Framed scans for a drawing -/

private def row (x : Bits) : Row :=
  let y := afterFrame x
  let z := afterFrame y
  let w := afterFrame z
  (decodeNat (firstFrame x), decodeNat (firstFrame y), decodeNat (firstFrame z),
    decodeNat (firstFrame w), decodeNat (afterFrame w))

private def touches (t : ℕ) (r s : Row) :=
  !decide (bounds r (dir r) < bounds s (dir r)) &&
    !decide (bounds s (dir s) < bounds r (dir s)) &&
    !decide (t < total (fun j => max (bounds r j) (bounds s j)))

private def joins (c e : Bits) : Bool :=
  let u := (row (firstFrame c)).1
  let v := (row (afterFrame c)).1
  let p := decodeNat (firstFrame e)
  let q := decodeNat (afterFrame e)
  (decide (u = p) && decide (v = q)) || (decide (u = q) && decide (v = p))

-- The context consists of a row, the cap and the edge list.
private def checkPair (c b : Bits) : Bool :=
  let r := row (firstFrame c)
  let s := row b
  let t := decodeNat (firstFrame (afterFrame c))
  let linked := anyF joins (delimit (firstFrame c) ++ b) (afterFrame (afterFrame c))
  decide (r.1 = s.1) || ((linked == touches t r s) && (!linked || !decide (r.2.1 = s.2.1)))

-- Here the context consists of the instance and the drawing.
private def checkRow (c b : Bits) : Bool :=
  let n := firstFrame (firstFrame c)
  let es := firstFrame (afterFrame (firstFrame c))
  let t := firstFrame (afterFrame c)
  let r := row b
  decide (r.1 < decodeNat n) && decide (r.2.1 < 3) && decide (total (bounds r) < decodeNat t) &&
    allF checkPair (delimit b ++ (delimit t ++ es)) (afterFrame (afterFrame c))

private def present (u b : Bits) := decide (decodeNat u = (row b).1)

private def covered (w e : Bits) := anyF present (firstFrame e) w && anyF present (afterFrame e) w

private def check (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := Instance) x).isSome && !((afterFrame (afterFrame x)).isEmpty) &&
    (bitDecode (α := ℕ × List Row) w).isSome &&
    allF covered (afterFrame w) (firstFrame (afterFrame x)) &&
    allF checkRow (delimit x ++ w) (afterFrame w)

private theorem row_eq {b : Bits} {r : Row} (h : bitDecode b = some r) : row b = r := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  obtain ⟨h₇, h₈⟩ := decode_pair_fields h₆
  exact Prod.ext (Option.some.inj h₁) (Prod.ext (Option.some.inj h₃)
    (Prod.ext (Option.some.inj h₅) (Prod.ext (Option.some.inj h₇) (Option.some.inj h₈))))

private theorem dir_val {r : Row} (h : r.2.1 < 3) : (dir r).val = r.2.1 := by
  unfold dir
  split
  · exact (show r.2.1 = 0 by assumption).symm
  · split
    · exact (show r.2.1 = 1 by assumption).symm
    · change 2 = r.2.1
      omega

private theorem covered_iff {w b : Bits} {rs : List Row} {e : ℕ × ℕ}
    (hw : bitDecode w = some rs) (he : bitDecode b = some e) :
    covered w b = true ↔ Listed rs e.1 ∧ Listed rs e.2 := by
  have h (v : Bits) : anyF present v w = true ↔ Listed rs (decodeNat v) := by
    rw [anyF_decode hw (Q := fun r => decide (decodeNat v = r.1))
      (fun x r hx => by rw [present, row_eq hx])]
    simp only [List.any_eq_true, decide_eq_true_eq, Listed]
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  rw [covered, Bool.and_eq_true, h, h, (Option.some.inj h₁ : decodeNat (firstFrame b) = e.1),
    (Option.some.inj h₂ : decodeNat (afterFrame b) = e.2)]

private theorem joins_iff {es b d : Bits} {i : Instance} {r s : Row}
    (he : bitDecode es = some i.2.1) (hr : bitDecode b = some r) (hs : bitDecode d = some s) :
    anyF joins (delimit b ++ d) es = true ↔ Linked i r.1 s.1 := by
  rw [anyF_decode he (Q := fun e => (decide (r.1 = e.1) && decide (s.1 = e.2)) ||
    (decide (r.1 = e.2) && decide (s.1 = e.1))) (fun x e hx => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
      simp only [joins, firstFrame_delimit, afterFrame_delimit, row_eq hr, row_eq hs,
        (Option.some.inj h₁ : decodeNat (firstFrame x) = e.1),
        (Option.some.inj h₂ : decodeNat (afterFrame x) = e.2)])]
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Linked]
  constructor
  · rintro ⟨⟨u, v⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩

private def compatible (i : Instance) (t : ℕ) (r s : Row) : Prop :=
  r.1 ≠ s.1 → (Linked i r.1 s.1 ↔ Meet t (dir r) (dir s) (bounds r) (bounds s)) ∧
    (Linked i r.1 s.1 → r.2.1 ≠ s.2.1)

private theorem checkRow_iff {x w b : Bits} {i : Instance} {t : ℕ} {rs : List Row} {r : Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (t, rs)) (hr : bitDecode b = some r) :
    checkRow (delimit x ++ w) b = true ↔ r.1 < i.1 ∧ r.2.1 < 3 ∧ total (bounds r) < t ∧
      ∀ s ∈ rs, compatible i t r s := by
  classical
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, -⟩ := decode_pair_fields ht
  obtain ⟨ht, hrs⟩ := decode_pair_fields hw
  have hcap : decodeNat (firstFrame w) = t := Option.some.inj ht
  have hp (d : Bits) (s : Row) (hs : bitDecode d = some s) :
      checkPair (delimit b ++ (delimit (firstFrame w) ++ firstFrame (afterFrame x))) d =
        decide (compatible i t r s) := by
    have hlink := joins_iff (i := i) he hr hs
    have hmeet : touches t r s = true ↔ Meet t (dir r) (dir s) (bounds r) (bounds s) := by
      simp [touches, Meet, and_assoc]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [checkPair, firstFrame_delimit, afterFrame_delimit, row_eq hr, row_eq hs, hcap,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, compatible]
    rw [Bool.eq_iff_iff, ← Bool.not_eq_true, hlink, hmeet]
    simp only [ne_eq, imp_iff_not_or, not_not]
  simp only [checkRow, firstFrame_delimit, afterFrame_delimit, row_eq hr,
    (Option.some.inj hn : decodeNat (firstFrame x) = i.1), hcap, allF_decode hrs hp,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

private theorem check_iff {x w : Bits} {i : Instance} {t : ℕ} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (t, rs)) :
    check (x, w) = true ↔ 0 < i.2.2 ∧ Valid i t rs := by
  classical
  obtain ⟨he, hk⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hp : (!(afterFrame (afterFrame x)).isEmpty) = true ↔ 0 < i.2.2 := by
    rw [← (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = i.2.2),
      Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    simp
  have hc := allF_decode (P := covered) (c := afterFrame w) he
    (Q := fun e => decide (Listed rs e.1 ∧ Listed rs e.2)) fun b e hb => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, covered_iff (decode_pair_fields hw).2 hb]
  have hr := allF_decode (P := checkRow) (c := delimit x ++ w) (decode_pair_fields hw).2
    (Q := fun r => decide (r.1 < i.1 ∧ r.2.1 < 3 ∧ total (bounds r) < t ∧
      ∀ s ∈ rs, compatible i t r s)) fun b r hb => by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, checkRow_iff hx hw hb]
  simp only [check, hx, hw, Option.isSome_some, hc, hr, Bool.and_eq_true, true_and, and_true, hp,
    List.all_eq_true, decide_eq_true_eq, and_assoc, Valid]
  unfold compatible
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor <;> intro h r hmem <;>
    refine ⟨(h r hmem).1, (h r hmem).2.1, (h r hmem).2.2.1, fun s hs hn => ?_⟩ <;>
    simpa only [ne_eq, Fin.ext_iff, dir_val (h r hmem).2.1, dir_val (h s hs).2.1] using
      (h r hmem).2.2.2 s hs hn

/-! ### Polynomial running time on the actual encodings -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- Keep the decoded value in each expression. In particular the comparisons below do not
-- assume that two equal numbers arrived as identical bit strings.
private def Numeric (f : Bits → ℕ) := IsPolyTime fun x => encodeNat (f x)

private theorem numeric {f : Bits → Bits} (h : IsPolyTime f) :
    Numeric fun x => decodeNat (f x) := by
  unfold Numeric
  simp_rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact h.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

variable {f g : Bits → ℕ}

private theorem Numeric.add (hf : Numeric f) (hg : Numeric g) : Numeric fun x => f x + g x := by
  unfold Numeric at *
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem Numeric.lt (hf : Numeric f) (hg : Numeric g) :
    IsPolyTime fun x => decide (f x < g x) := by
  unfold Numeric at *
  simpa only [decode_encodeNat] using polyNatLt hf hg

private theorem Numeric.maximum (hf : Numeric f) (hg : Numeric g) :
    Numeric fun x => max (f x) (g x) := by
  have ht := hf.lt hg
  unfold Numeric at *
  have eq (x) : encodeNat (max (f x) (g x)) =
      (if decide (f x < g x) then encodeNat (g x) else encodeNat (f x)) := by
    split
    · rw [max_eq_right (le_of_lt (of_decide_eq_true ‹_›))]
    · rw [max_eq_left (le_of_not_gt (by simpa using ‹¬decide (f x < g x) = true›))]
  simp_rw [eq]
  exact polyIte ht hg hf

private theorem numericBounds {b : Bits → Bits} (hb : IsPolyTime b) (j : Dir) :
    Numeric fun x => bounds (row (b x)) j := by
  have h := (hb.comp polyAfterFrame).comp polyAfterFrame
  fin_cases j
  · exact numeric (h.comp polyFirstFrame)
  · exact numeric ((h.comp polyAfterFrame).comp polyFirstFrame)
  · exact numeric ((h.comp polyAfterFrame).comp polyAfterFrame)

private theorem numericSelect {b d : Bits → Bits} (hb : IsPolyTime b) (hd : IsPolyTime d) :
    Numeric fun x => bounds (row (b x)) (dir (row (d x))) := by
  have h := (hd.comp polyAfterFrame).comp polyFirstFrame
  have eq (x) : encodeNat (bounds (row (b x)) (dir (row (d x)))) =
      if decide ((row (d x)).2.1 = 0) then encodeNat (bounds (row (b x)) 0)
      else if decide ((row (d x)).2.1 = 1) then encodeNat (bounds (row (b x)) 1)
      else encodeNat (bounds (row (b x)) 2) := by
    simp only [dir, decide_eq_true_eq]
    split_ifs <;> rfl
  have hEq (n : ℕ) : IsPolyTime fun x => decide ((row (d x)).2.1 = n) := by
    simpa only [decode_encodeNat] using! polyNatEq h (polyConst (encodeNat n))
  unfold Numeric
  simp_rw [eq]
  exact polyIte (hEq 0) (numericBounds hb 0)
    (polyIte (hEq 1) (numericBounds hb 1) (numericBounds hb 2))

private theorem polyTouches {t r s : Bits → Bits} (ht : IsPolyTime t) (hr : IsPolyTime r)
    (hs : IsPolyTime s) :
    IsPolyTime fun x => touches (decodeNat (t x)) (row (r x)) (row (s x)) := by
  have m (j) := (numericBounds hr j).maximum (numericBounds hs j)
  exact combine Bool.and (combine Bool.and
    (polyNotB ((numericSelect hr hr).lt (numericSelect hs hr)))
    (polyNotB ((numericSelect hs hs).lt (numericSelect hr hs))))
    (polyNotB ((numeric ht).lt (((m 0).add (m 1)).add (m 2))))

private theorem polyCheckPair : IsPolyTime fun x => checkPair (firstFrame x) (afterFrame x) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hj : IsPolyTime fun x => joins (firstFrame x) (afterFrame x) := by
    have u := (F.comp F).comp F
    have v := (F.comp A).comp F
    exact combine Bool.or (combine Bool.and (polyNatEq u (A.comp F)) (polyNatEq v (A.comp A)))
      (combine Bool.and (polyNatEq u (A.comp A)) (polyNatEq v (A.comp F)))
  have r := F.comp F
  have h := polyAnyF hj (polyPack r A) ((F.comp A).comp A)
  exact combine Bool.or (polyNatEq (r.comp F) (A.comp F))
    (combine Bool.and (combine (· == ·) h (polyTouches ((F.comp A).comp F) r A))
      (combine Bool.or (polyNotB h) (polyNotB (polyNatEq ((r.comp A).comp F) ((A.comp A).comp F)))))

private theorem polyCheckRow : IsPolyTime fun x => checkRow (firstFrame x) (afterFrame x) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have d : IsPolyTime fun x => decide ((row (afterFrame x)).2.1 < 3) := by
    simpa only [decode_encodeNat] using! polyNatLt ((A.comp A).comp F) (polyConst (encodeNat 3))
  have m := numericBounds A
  have t := (F.comp A).comp F
  have es := ((F.comp F).comp A).comp F
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (A.comp F) ((F.comp F).comp F)) d) ((((m 0).add (m 1)).add (m 2)).lt (numeric t)))
    (polyAllF polyCheckPair (polyPack A (polyPack t es)) ((F.comp A).comp A))

private theorem polyCheck : IsPolyTime check := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hp : IsPolyTime fun x => present (firstFrame x) (afterFrame x) := polyNatEq F (A.comp F)
  have hc : IsPolyTime fun x => covered (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyAnyF hp (A.comp F) F) (polyAnyF hp (A.comp A) F)
  have hn := polyDecodable_nat
  have pair := polyDecodable_prod hn hn
  have hi := polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list pair) hn)
  have hr := polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn pair))
  have hw := polyDecodable_prod hn (polyDecodable_list hr)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := F.comp hu
  have w := A.comp hu
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (hi _ x)
    (polyNotB (((x.comp A).comp A).comp polyIsEmpty))) (hw _ w))
    (polyAllF hc (w.comp A) ((x.comp A).comp F))) (polyAllF polyCheckRow (polyPack x w) (w.comp A))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, check]

/-! ### Independent sets, including arbitrarily many isolated vertices -/

open InducedSubgraphIsomorphism (InducedSubgraphIsomorphismInstance
  InducedSubgraphIsomorphismFeasible inducedSubgraphIsomorphismDec)
open GraphColoring.Verification.Top (decode_delimit_append)

-- As for banner-free graphs, make the bound the vertex count of an edgeless pattern.
private def pattern (x : Bits) := delimit (firstFrame x) ++
  (delimit (firstFrame (afterFrame x)) ++ delimit (afterFrame (afterFrame x)))

private theorem polyPattern : IsPolyTime pattern :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp StreamScan.polyDelimit))

private theorem decode_pattern {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    bitDecode (α := InducedSubgraphIsomorphismInstance) (pattern x) =
      some (i.1, i.2.1, i.2.2, []) := by
  obtain ⟨hn, h⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields h
  have nil : bitDecode (α := List (ℕ × ℕ)) [] = some [] := rfl
  unfold pattern
  rw [← List.append_nil (delimit (afterFrame (afterFrame x)))]
  simp only [decode_delimit_append, hn, he, hk, nil, Option.bind_some, Option.map_some]

private theorem embedding (i : Instance) : TriangleFreeIndependentSetFeasible i ↔
    InducedSubgraphIsomorphismFeasible (i.1, i.2.1, i.2.2, []) := by
  have empty (a b : Fin i.2.2) :
      ¬(InducedSubgraphIsomorphism.GraphPattern (i.1, i.2.1, i.2.2, [])).Adj a b := by
    simp [InducedSubgraphIsomorphism.GraphPattern, Cslib.Complexity.Karp.edgeGraph]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨t, hsub, ht⟩ := Finset.exists_subset_card_eq hs
    refine ⟨t.orderEmbOfFin ht, (t.orderEmbOfFin ht).injective, fun a b =>
      iff_of_false (empty a b) fun e => ?_⟩
    exact h (hsub (t.orderEmbOfFin_mem ht a)) (hsub (t.orderEmbOfFin_mem ht b)) e.ne e
  · rintro ⟨f, hf, ha⟩
    refine ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf]; simp, ?_⟩
    intro u hu v hv _ e
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hv
    exact empty a b ((ha a b).mpr e)

private theorem restriction {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    independentSetPureThreeDirDec x = true ↔
      (inducedSubgraphIsomorphismDec ∘ pattern) x = true ∧ 0 < i.2.2 ∧
        IsPureKDirGraph 3 (Graph i) := by
  simp only [independentSetPureThreeDirDec, hx, decide_eq_true_eq, Function.comp_apply,
    inducedSubgraphIsomorphismDec, decode_pattern hx]
  rw [← embedding i]
  unfold InducedSubgraphIsomorphism.WellFormed
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, hg, hk, -⟩, h⟩
    exact ⟨⟨⟨h₁, h₂, List.nodup_nil, by simp⟩, h⟩, hk, hg⟩
  · rintro ⟨⟨⟨h₁, h₂, -⟩, h⟩, hk, hg⟩
    refine ⟨⟨⟨h₁, h₂⟩, hg, hk, ?_⟩, h⟩
    obtain ⟨s, hs, -⟩ := h
    simpa using hs.trans (Finset.card_le_univ s)

/-! ### Combining the two certificates -/

private noncomputable def budget (p : Polynomial ℕ) : Polynomial ℕ :=
  let r := 2 * Polynomial.X
  let m := r * (r * 3) + (r * r + r)
  let n := r * 3 + 1
  let B := (2 * ((n + m + 1) * 4) + 1) * m + Polynomial.X + 3
  2 * p + 1 + (2 * B + 1 + r * (18 * B + 9))

private theorem rowLength {n B : ℕ} {r : Row} (hr : Small n B r) :
    (bitEncode r).length ≤ 9 * (B + n.size + 2) + 4 := by
  obtain ⟨hv, hd, hs⟩ := hr
  have h₁ := Nat.size_le_size hv.le
  have h₂ : r.2.1.size ≤ 2 := Nat.size_le.mpr (by omega)
  have h₃ : r.2.2.1.size ≤ B := hs 0
  have h₄ : r.2.2.2.1.size ≤ B := hs 1
  have h₅ : r.2.2.2.2.size ≤ B := hs 2
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
    (delimit (bitEncode r.2.2.1) ++ (delimit (bitEncode r.2.2.2.1) ++
      bitEncode r.2.2.2.2)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem length_le {i : Instance} {x w : Bits} {p : Polynomial ℕ} {t : ℕ} {rs : List Row}
    (hx : bitDecode x = some i) (hw : w.length ≤ p.eval x.length)
    (hl : rs.length ≤ 2 * i.2.1.length) (ht : t.size ≤ bits rs.length)
    (hs : ∀ r ∈ rs, Small i.1 (bits rs.length) r) :
    (delimit w ++ bitEncode (t, rs)).length ≤ (budget p).eval x.length := by
  have hn : i.1.size ≤ x.length + 1 := by
    have he : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (by have := length_frames x; omega)
  have hlen := hl.trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
  have hbits : bits rs.length ≤ bits (2 * x.length) := by unfold bits width; gcongr
  let B := bits (2 * x.length) + x.length + 3
  have hlist (l : List Row) (h : ∀ r ∈ l, Small i.1 (bits rs.length) r) :
      (bitEncode l).length ≤ l.length * (18 * B + 9) := by
    induction l with
    | nil => simp only [List.length_nil, Nat.zero_mul]; exact le_rfl
    | cons r l ih =>
      have h₁ := rowLength (h r List.mem_cons_self)
      have h₂ := ih fun s hm => h s (List.mem_cons_of_mem _ hm)
      change (delimit (bitEncode r) ++ bitEncode l).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul l.length]
      dsimp only [B] at *
      omega
  have hl' := (hlist rs hs).trans (Nat.mul_le_mul_right _ hlen)
  have ht' : t.size ≤ B := by unfold B; omega
  change (delimit w ++ (delimit (bitEncode t) ++ bitEncode rs)).length ≤ _
  rw [List.length_append, length_delimit, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode]
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw) 1)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht') 1) hl')

-- Bound the first certificate separately: the induced embedding verifier only promises
-- soundness within its own witness bound.
private def verify (p : Polynomial ℕ) (R : Bits × Bits → Bool) (q : Bits × Bits) :=
  decide ((firstFrame q.2).length ≤ p.eval q.1.length) && R (q.1, firstFrame q.2) &&
    check (q.1, afterFrame q.2)

private theorem polyVerify (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (verify p R) := by
  have snd {f : Bits → Bits} (h : IsPolyTime f) : IsPolyTime fun q : Bits × Bits => (q.1, f q.2) :=
    (isPolyTime_swap.comp h.map_fst).comp isPolyTime_swap
  have hlen : IsPolyTime fun q : Bits × Bits =>
      decide ((firstFrame q.2).length ≤ p.eval q.1.length) := by
    have h := ((snd polyFirstFrame).comp (polySize p).map_fst).comp polyLengthLe
    simpa only [Function.comp_def, List.length_replicate] using h
  exact StreamScan.polyCombinePair (StreamScan.polyCombinePair hlen ((snd polyFirstFrame).comp hR))
    ((snd polyAfterFrame).comp polyCheck)

/-- **INDEPENDENT SET on PURE-3-DIR graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem independentSetPureThreeDir_mem_NP :
    independentSetPureThreeDirDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := comp_mem_NP
    InducedSubgraphIsomorphism.inducedSubgraphIsomorphism_mem_NP polyPattern
  refine ⟨budget p, verify p R, polyVerify p hR, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [independentSetPureThreeDirDec, hx, verify, check]
  | some i =>
    constructor
    · intro hy
      obtain ⟨he, hk, -⟩ := (restriction hx).mp hy
      obtain ⟨w, hw, hv⟩ := (hiff x).mp he
      simp only [independentSetPureThreeDirDec, hx, decide_eq_true_eq] at hy
      obtain ⟨t, rs, h, hl, ht, hs⟩ := complete hy.1
      refine ⟨delimit w ++ bitEncode (t, rs), length_le hx hw hl ht hs, ?_⟩
      simp only [verify, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        decide_eq_true_eq, check_iff hx (bitDecode_bitEncode (t, rs))]
      exact ⟨⟨hw, hv⟩, hk, h⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hd : (bitDecode (α := ℕ × List Row) (afterFrame w)).isSome := by
        have hc := hv.2
        simp only [check, Bool.and_eq_true] at hc
        exact hc.1.1.2
      obtain ⟨⟨t, rs⟩, h⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hk, hvalid⟩ := (check_iff hx h).mp hv.2
      exact (restriction hx).mpr ⟨(hiff x).mpr ⟨_, hv.1⟩, hk, sound hvalid⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir
