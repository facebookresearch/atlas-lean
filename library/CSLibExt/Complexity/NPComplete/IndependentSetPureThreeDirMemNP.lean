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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# INDEPENDENT SET on PURE-3-DIR graphs belongs to NP

In affine coordinates with constant sum, each of three possible directions fixes one
coordinate. A segment then has three lower bounds, with equality in the fixed coordinate.
The intersection tests are linear once the order of each pair of bounds is known. Scaling,
rounding down and applying `IntegralWitness.small_equalities` give an integer drawing. The
number of bits of each of its numbers is at most a polynomial in the number of drawn vertices.
Only edge endpoints need rows.

An independent set can be exponentially large in the input length. The certificate therefore
lists vertices to leave out: every edge has an endpoint in the list, and the bound `K` plus the
length of the list is at most the number of vertices. The verifier tests the edge list, `K`, the
drawing and this list on the decoded instance and certificate, and `mem_NP_of_polyRaw` gives
membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.IntegralWitness (small_equalities)
open Cslib.Complexity.PolynomialEncoding FrameLoop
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

private def dir (r : Row) : Dir := if r.2.1 = 0 then 0 else if r.2.1 = 1 then 1 else 2

private def bounds (r : Row) : Triple ℕ :=
  ![r.2.2.1, r.2.2.2.1, r.2.2.2.2]

private def Listed (rs : List Row) (v : ℕ) := ∃ r ∈ rs, v = r.1

private def Linked (i : Instance) (u v : ℕ) := (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1

private def Valid (i : Instance) (t : ℕ) (rs : List Row) : Prop :=
  (∀ e ∈ i.2.1, Listed rs e.1 ∧ Listed rs e.2) ∧
    ∀ r ∈ rs, r.2.1 < 3 ∧ total (bounds r) < t ∧
      ∀ s ∈ rs, r.1 ≠ s.1 →
        (Linked i r.1 s.1 ↔ Meet t (dir r) (dir s) (bounds r) (bounds s)) ∧
        (Linked i r.1 s.1 → r.2.1 ≠ s.2.1)

private theorem dir_val {r : Row} (h : r.2.1 < 3) : (dir r).val = r.2.1 := by
  unfold dir
  split_ifs <;> simp <;> omega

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
      have ht := (h.2 _ (mem v hv).1).2.1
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
      have hh := (h.2 _ hu'.1).2.2 _ hv'.1 ne
      rw [← hu'.2, ← hv'.2, ← dir_val (h.2 _ hu'.1).1, ← dir_val (h.2 _ hv'.1).1, ne_eq,
        Fin.val_inj] at hh
      exact hh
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

private def ends (i : Instance) := (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset

private theorem card_ends (i : Instance) : (ends i).card ≤ 2 * i.2.1.length := by
  simpa [ends, two_mul] using (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset_card_le

private theorem mem_ends {i : Instance} {e : ℕ × ℕ} (he : e ∈ i.2.1) :
    e.1 ∈ ends i ∧ e.2 ∈ ends i :=
  ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem he)),
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem he))⟩

private theorem length_record {n B v : ℕ} {d : Dir} {a : Triple ℕ} (hv : v < n)
    (ha : ∀ j, (a j).size ≤ B) :
    (bitEncode (record v d a)).length ≤ 9 * B + 2 * n.size + 8 := by
  have h₁ := Nat.size_le_size hv.le
  have h₂ : d.val.size ≤ 2 := Nat.size_le.mpr (by omega)
  have := ha 0
  have := ha 1
  have := ha 2
  simp only [record, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {i : Instance} (h : WellFormed i) :
    ∃ (t : ℕ) (rs : List Row), Valid i t rs ∧ rs.length ≤ 2 * i.2.1.length ∧
      t.size ≤ bits rs.length ∧
      ∀ r ∈ rs, (bitEncode r).length ≤ 9 * bits rs.length + 2 * i.1.size + 8 := by
  classical
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ ends i
  have card : S.card ≤ 2 * i.2.1.length := (Finset.card_le_card_of_injOn Fin.val
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ _ _ e => Fin.ext e)).trans (card_ends i)
  obtain ⟨T, c, a, ha, hd⟩ := toDrawing h.2.1
  have sub : Drawing (fun u v : S => (Graph i).Adj u v) (T : ℝ)
      (fun v => c v) (fun v => a v) :=
    ⟨fun v => hd.1 v, fun u v huv => hd.2 u v (fun he => huv (Subtype.ext he))⟩
  obtain ⟨t, b, hb⟩ := discretize (V := S) (a := fun v => a v) (fun v j => ha v j) sub
  obtain ⟨t', b', hb', ht, hs⟩ := compress hb
  let f := fun v : S => record v.val.val (c v) (b' v)
  let rs := S.attach.toList.map f
  have len : rs.length = Fintype.card S := by simp [rs]
  have present (v : ℕ) (hv : v < i.1) (hm : v ∈ ends i) : Listed rs v := by
    let u : S := ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    exact ⟨f u, List.mem_map.mpr ⟨u, by simp, rfl⟩, rfl⟩
  refine ⟨t', rs, ⟨fun e he => ?_, fun r hr => ?_⟩, by simpa [rs] using card,
    by rwa [len], fun r hr => ?_⟩
  · obtain ⟨hu, hv, -⟩ := h.1.2 e he
    exact ⟨present _ hu (mem_ends he).1, present _ hv (mem_ends he).2⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨(c u).isLt, ?_, fun s hmem hne => ?_⟩
    · simp only [f, bounds_record]
      exact hb'.1 u
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hmem
      have ne : u.val ≠ v.val := fun he => hne (congrArg Fin.val he)
      have hh := hb'.2 u v (fun he => ne (congrArg Subtype.val he))
      simp only [adj_iff ne] at hh
      simp only [f, dir_record, bounds_record]
      exact ⟨hh.1, fun hl he => hh.2 hl (Fin.ext he)⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    rw [len]
    exact length_record v.val.isLt (hs v)

/-! ### Independent sets, including arbitrarily many isolated vertices -/

private def Cover (i : Instance) (l : List ℕ) : Prop :=
  (∀ e ∈ i.2.1, e.1 ∈ l ∨ e.2 ∈ l) ∧ i.2.2 + l.length ≤ i.1

private theorem feasible_of_cover {i : Instance} {l : List ℕ} (h : Cover i l) :
    TriangleFreeIndependentSetFeasible i := by
  classical
  refine ⟨Finset.univ.filter fun v => v.val ∉ l, ?_, fun u hu v hv hne ha => ?_⟩
  · have hl : (Finset.univ.filter fun v : Fin i.1 => v.val ∈ l).card ≤ l.length :=
      (Finset.card_le_card_of_injOn Fin.val (t := l.toFinset) (fun v hv => by simpa using hv)
        (fun _ _ _ _ e => Fin.ext e)).trans l.toFinset_card_le
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin i.1)))
      (fun v => v.val ∈ l)
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have := h.2
    omega
  · have hu' : u.val ∉ l := by simpa using hu
    have hv' : v.val ∉ l := by simpa using hv
    rcases (adj_iff hne).mp ha with e | e
    · exact (h.1 _ e).elim hu' hv'
    · exact (h.1 _ e).elim hv' hu'

-- Leave out the edge endpoints outside the independent set.
private theorem exists_cover {i : Instance} (h : WellFormed i)
    (hf : TriangleFreeIndependentSetFeasible i) :
    ∃ l, Cover i l ∧ l.length ≤ 2 * i.2.1.length ∧ ∀ v ∈ l, v < i.1 := by
  obtain ⟨s, hs, hi⟩ := hf
  have lt (v : ℕ) (hv : v ∈ ends i) : v < i.1 := by
    simp only [ends, List.mem_toFinset, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (h.1.2 e he).1
    · exact (h.1.2 e he).2.1
  let l := ends i \ s.map Fin.valEmbedding
  refine ⟨l.toList, ⟨fun e he => ?_, ?_⟩, ?_, fun v hv =>
    lt v (Finset.mem_sdiff.mp (Finset.mem_toList.mp hv)).1⟩
  · by_contra hn
    simp only [l, Finset.mem_toList, Finset.mem_sdiff, mem_ends he, true_and, not_or, not_not,
      Finset.mem_map] at hn
    obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := hn
    have hne : u ≠ v := fun e' => (h.1.2 e he).2.2.1 (by rw [← hu', ← hv', e'])
    refine hi hu hv hne ((adj_iff hne).mpr (.inl ?_))
    change (Fin.valEmbedding u, Fin.valEmbedding v) ∈ i.2.1
    rwa [hu', hv']
  · have hc : (ends i ∪ s.map Fin.valEmbedding).card ≤ i.1 := by
      refine (Finset.card_le_card (t := Finset.range i.1) fun v hv => ?_).trans_eq
        (Finset.card_range _)
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_range.mpr (lt v hv)
      · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
        exact Finset.mem_range.mpr u.isLt
    have := Finset.card_sdiff_add_card (ends i) (s.map Fin.valEmbedding)
    rw [Finset.card_map] at this
    simp only [l, Finset.length_toList]
    omega
  · rw [Finset.length_toList]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (card_ends i)

/-! ### The verifier on decoded values -/

private abbrev Certificate := ℕ × List Row × List ℕ

private def linked (i : Instance) (r s : Row) : Bool :=
  decide ((r.1, s.1) ∈ i.2.1) || decide ((s.1, r.1) ∈ i.2.1)

private def touches (t : ℕ) (r s : Row) : Bool :=
  !decide (bounds r (dir r) < bounds s (dir r)) &&
    !decide (bounds s (dir s) < bounds r (dir s)) &&
    !decide (t < total (fun j => max (bounds r j) (bounds s j)))

-- Test the edge list, the bound and the list of vertices left out, then the drawing.
private def check (z : Instance × Certificate) : Bool :=
  decide (z.1.2.1.dedup = z.1.2.1) &&
  (z.1.2.1.all fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ z.1.2.1) && (decide (e.1 ∈ z.2.2.2) || decide (e.2 ∈ z.2.2.2)) &&
    (z.2.2.1.any fun r => decide (e.1 = r.1)) && z.2.2.1.any fun r => decide (e.2 = r.1)) &&
  decide (0 < z.1.2.2) && !decide (z.1.1 < z.1.2.2 + z.2.2.2.length) &&
  z.2.2.1.all fun r => decide (r.2.1 < 3) && decide (total (bounds r) < z.2.1) &&
    z.2.2.1.all fun s => decide (r.1 = s.1) ||
      (decide (linked z.1 r s = touches z.2.1 r s) &&
        (!linked z.1 r s || !decide (r.2.1 = s.2.1)))

private theorem bounds_dir (r s : Row) : bounds r (dir s) =
    if s.2.1 = 0 then r.2.2.1 else if s.2.1 = 1 then r.2.2.2.1 else r.2.2.2.2 := by
  unfold dir
  split_ifs <;> rfl

private theorem total_bounds (r : Row) :
    total (bounds r) = r.2.2.1 + r.2.2.2.1 + r.2.2.2.2 := rfl

private theorem total_max (r s : Row) : total (fun j => max (bounds r j) (bounds s j)) =
    (if r.2.2.1 < s.2.2.1 then s.2.2.1 else r.2.2.1) +
      (if r.2.2.2.1 < s.2.2.2.1 then s.2.2.2.1 else r.2.2.2.1) +
      (if r.2.2.2.2 < s.2.2.2.2 then s.2.2.2.2 else r.2.2.2.2) := by
  simp only [← max_def_lt]
  rfl

private theorem polyRaw_check : PolyRaw check := by
  unfold check linked touches
  simp only [bounds_dir, total_bounds, total_max]
  fun_prop

private theorem check_iff {i : Instance} {t : ℕ} {rs : List Row} {l : List ℕ} :
    check (i, t, rs, l) = true ↔
      (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
        0 < i.2.2 ∧ Cover i l ∧ Valid i t rs := by
  have hl (r s : Row) : linked i r s = true ↔ Linked i r.1 s.1 := by simp [linked, Linked]
  have ht (r s : Row) : touches t r s = true ↔ Meet t (dir r) (dir s) (bounds r) (bounds s) := by
    simp [touches, Meet, and_assoc]
  have hp (r s : Row) : (decide (r.1 = s.1) || (decide (linked i r s = touches t r s) &&
      (!linked i r s || !decide (r.2.1 = s.2.1)))) = true ↔
      (r.1 ≠ s.1 → (Linked i r.1 s.1 ↔ Meet t (dir r) (dir s) (bounds r) (bounds s)) ∧
        (Linked i r.1 s.1 → r.2.1 ≠ s.2.1)) := by
    rw [← hl, ← ht]
    by_cases h : r.1 = s.1 <;> cases linked i r s <;> cases touches t r s <;> simp [h]
  simp only [check, Bool.and_eq_true, List.all_eq_true, hp]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.any_eq_true, List.dedup_eq_self, not_lt, Cover, Valid, Listed, and_assoc]
  constructor
  · rintro ⟨hn, he, hk, hc, hr⟩
    exact ⟨hn, fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1, (he e h).2.2.2.1⟩, hk,
      fun e h => (he e h).2.2.2.2.1, hc, fun e h => (he e h).2.2.2.2.2, hr⟩
  · rintro ⟨hn, he, hk, hl, hc, hv, hr⟩
    exact ⟨hn, fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1, (he e h).2.2.2,
      hl e h, hv e h⟩, hk, hc, hr⟩

/-! ### Membership in NP -/

private theorem bits_le {r L : ℕ} (h : r ≤ 2 * L) : bits r ≤ 2304 * (L + 1) ^ 4 := by
  calc bits r ≤ bits (2 * L) := by unfold bits width; gcongr
    _ ≤ (144 * (L + 1) ^ 2) * (16 * (L + 1) ^ 2) := by
      unfold bits width
      gcongr <;> nlinarith
    _ = _ := by ring

private theorem exists_check {i : Instance} (h : WellFormed i)
    (hf : TriangleFreeIndependentSetFeasible i) : ∃ c : Certificate, check (i, c) = true ∧
      (bitEncode c).length ≤ 180000 * ((bitEncode i).length + 1) ^ 5 := by
  obtain ⟨t, rs, hv, hrs, ht, hr⟩ := complete h
  obtain ⟨l, hc, hl, hlt⟩ := exists_cover h hf
  refine ⟨(t, rs, l), check_iff.mpr ⟨h.1, h.2.2.1, hc, hv⟩, ?_⟩
  set L := (bitEncode i).length with hL
  have he := PolyRaw.length_le_encode_list i.2.1
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at hL
  have hb := bits_le (r := rs.length) (L := L) (by omega)
  have h₁ := PolyRaw.length_encode_list_le rs _ hr
  have h₂ := PolyRaw.length_encode_list_le l i.1.size fun v hv => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le_size (hlt v hv).le
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  have h₃ : (bitEncode rs).length ≤ 2 * L * (41518 * (L + 1) ^ 4) :=
    h₁.trans (Nat.mul_le_mul (by omega) (by
      have : L + 1 ≤ (L + 1) ^ 4 := Nat.le_self_pow (by decide) _
      omega))
  have h₄ : (bitEncode l).length ≤ 2 * L * (2 * L + 1) :=
    h₂.trans (Nat.mul_le_mul (by omega) (by omega))
  have h₅ : (L + 1) ^ 2 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₆ : (L + 1) ^ 4 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₇ : (L + 1) ^ 5 = L * (L + 1) ^ 4 + (L + 1) ^ 4 := by ring
  nlinarith

/-- **INDEPENDENT SET on PURE-3-DIR graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem independentSetPureThreeDir_mem_NP :
    independentSetPureThreeDirDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn
      (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn)))))
      (polyCanonical_list cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn)))))
      (polyDecodable_list dn)))
    (P := fun i => WellFormed i ∧ TriangleFreeIndependentSetFeasible i) (fun x => ?_)
    polyRaw_check (fun i c h => ?_) (Polynomial.C 180000 * (Polynomial.X + 1) ^ 5) fun i h => ?_
  · unfold independentSetPureThreeDirDec
    cases bitDecode (α := Instance) x <;> simp
  · obtain ⟨hs, hk, hc, hv⟩ := check_iff.mp h
    exact ⟨⟨hs, sound hv, hk, (Nat.le_add_right _ _).trans hc.2⟩, feasible_of_cover hc⟩
  · simpa using exists_check h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir
