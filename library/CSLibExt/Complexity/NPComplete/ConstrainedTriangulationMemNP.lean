/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationDefs
import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CONSTRAINED TRIANGULATION belongs to NP

The certificate lists the selected edges. The verifier checks that the instance is well formed,
that the selected edges are edges of the input graph, that their segments meet only at common
endpoints, and that every omitted segment between distinct input points is incompatible with at
least one selected segment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Algorithms.Lean.Geometry (direction cross Straddles onSegment
  onSegment_of_mem direction_eq_zero_of_mem mem_segment_of_direction_eq_zero
  straddles_or_endpoint_mem inter_nonempty_of_straddles)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Edge := ℕ × ℕ
private abbrev Coord := (ℕ × ℕ) × (ℕ × ℕ)

private theorem segment_eq (a b : ℝ × ℝ) : SimpleGraph.Segment a b = segment ℝ a b := by
  rw [segment_eq_image']
  ext z
  simp only [SimpleGraph.Segment, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul]
  aesop

private theorem outer_mem {a b d z : ℝ × ℝ} (hz : z ≠ a)
    (hb : z ∈ segment ℝ a b) (hd : z ∈ segment ℝ a d) :
    b ∈ segment ℝ a d ∨ d ∈ segment ℝ a b := by
  rw [segment_eq_image'] at hb hd
  obtain ⟨t, ht, ht_eq⟩ := hb
  obtain ⟨u, hu, hu_eq⟩ := hd
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => hz (by simpa [← h] using ht_eq.symm))
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (fun h => hz (by simpa [← h] using hu_eq.symm))
  have he : t • (b - a) = u • (d - a) := add_left_cancel (ht_eq.trans hu_eq.symm)
  have step (p q : ℝ × ℝ) (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (hle : s ≤ r)
      (h : r • (p - a) = s • (q - a)) : p ∈ segment ℝ a q := by
    rw [segment_eq_image']
    refine ⟨s / r, ⟨div_nonneg hs hr.le, (div_le_one hr).2 hle⟩, ?_⟩
    change a + (s / r) • (q - a) = p
    rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    abel
  rcases le_total u t with h | h
  · exact Or.inl (step b d t u ht0 hu.1 h he)
  · exact Or.inr (step d b u t hu0 ht.1 h he.symm)

private def EndOnly (a b c d : ℝ × ℝ) : Prop :=
  segment ℝ a b ∩ segment ℝ c d ⊆ ({a, b} : Set (ℝ × ℝ)) ∩ {c, d}

private theorem endOnly_iff {a b c d : ℝ × ℝ} (hne : s(a, b) ≠ s(c, d)) :
    EndOnly a b c d ↔
      ¬ (Straddles (direction c d a) (direction c d b) ∧
        Straddles (direction a b c) (direction a b d)) ∧
      (a ∈ segment ℝ c d → a = c ∨ a = d) ∧
      (b ∈ segment ℝ c d → b = c ∨ b = d) ∧
      (c ∈ segment ℝ a b → c = a ∨ c = b) ∧
      (d ∈ segment ℝ a b → d = a ∨ d = b) := by
  have nz {x y : ℝ} (h : Straddles x y) : x ≠ 0 ∧ y ≠ 0 := by
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨hx.ne', hy.ne⟩
    · exact ⟨hx.ne, hy.ne'⟩
  constructor
  · intro h
    refine ⟨?_, fun ha => ?_, fun hb => ?_, fun hc => ?_, fun hd => ?_⟩
    · rintro ⟨hab, hcd⟩
      obtain ⟨z, hz⟩ := inter_nonempty_of_straddles hab hcd
      rcases (show z = a ∨ z = b from by simpa using (h hz).1) with rfl | rfl
      · exact (nz hab).1 (direction_eq_zero_of_mem hz.2)
      · exact (nz hab).2 (direction_eq_zero_of_mem hz.2)
    · simpa using (h ⟨left_mem_segment _ _ _, ha⟩).2
    · simpa using (h ⟨right_mem_segment _ _ _, hb⟩).2
    · simpa using (h ⟨hc, left_mem_segment _ _ _⟩).1
    · simpa using (h ⟨hd, right_mem_segment _ _ _⟩).1
  · rintro ⟨hs, ha, hb, hc, hd⟩ z ⟨hza, hzc⟩
    have share {o p q : ℝ × ℝ} (hpq : p ≠ q)
        (hp : p ∈ segment ℝ o q → p = o ∨ p = q)
        (hq : q ∈ segment ℝ o p → q = o ∨ q = p)
        (hzp : z ∈ segment ℝ o p) (hzq : z ∈ segment ℝ o q) : z = o := by
      by_contra hz
      rcases outer_mem hz hzp hzq with h | h
      · rcases hp h with he | he
        · exact hz (by simpa [he] using hzp)
        · exact hpq he
      · rcases hq h with he | he
        · exact hz (by simpa [he] using hzq)
        · exact hpq he.symm
    have shared : a = c ∨ a = d ∨ b = c ∨ b = d := by
      rcases straddles_or_endpoint_mem hza hzc with h | h | h | h | h
      · exact (hs h).elim
      · exact (ha h).elim Or.inl (fun he => Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (hb h))
      · exact (hc h).elim (fun he => Or.inl he.symm) (fun he => Or.inr (Or.inr (Or.inl he.symm)))
      · exact (hd h).elim (fun he => Or.inr (Or.inl he.symm))
          (fun he => Or.inr (Or.inr (Or.inr he.symm)))
    rcases shared with rfl | rfl | rfl | rfl
    · have hz := share (show b ≠ d from fun h => hne (by rw [h])) hb hd hza hzc
      simp [hz]
    · rw [segment_symm ℝ c a] at hzc hb
      have hz := share (show b ≠ c from fun h => hne (by rw [h, Sym2.eq_swap]))
        (fun h => (hb h).symm) hc hza hzc
      simp [hz]
    · rw [segment_symm ℝ a b] at hza hd
      have hz := share (show a ≠ d from fun h => hne (by rw [h, Sym2.eq_swap])) ha
        (fun h => (hd h).symm) hza hzc
      simp [hz]
    · rw [segment_symm ℝ a b] at hza hc
      rw [segment_symm ℝ c b] at hzc ha
      have hz := share (show a ≠ c from fun h => hne (by rw [h])) (fun h => (ha h).symm)
        (fun h => (hc h).symm) hza hzc
      simp [hz]

/-! ### Integer arithmetic on pairs of natural numbers -/

/-- The integer `p - q` that a pair `(p, q)` stands for, as a real number. -/
private def val (z : ℕ × ℕ) : ℝ := (z.1 : ℝ) - z.2

/-- The point of the real plane that a pair of coordinates stands for. -/
private def pt (p : Coord) : ℝ × ℝ := (val p.1, val p.2)

private def sub (y z : ℕ × ℕ) : ℕ × ℕ := (y.1 + z.2, y.2 + z.1)

private def mul (y z : ℕ × ℕ) : ℕ × ℕ := (y.1 * z.1 + y.2 * z.2, y.1 * z.2 + y.2 * z.1)

private theorem val_sub (y z : ℕ × ℕ) : val (sub y z) = val y - val z := by
  simp only [val, sub, Nat.cast_add]
  ring

private theorem val_mul (y z : ℕ × ℕ) : val (mul y z) = val y * val z := by
  simp only [val, mul, Nat.cast_add, Nat.cast_mul]
  ring

private theorem val_neg_iff (z : ℕ × ℕ) : z.1 < z.2 ↔ val z < 0 := by simp [val]

private theorem val_pos_iff (z : ℕ × ℕ) : z.2 < z.1 ↔ 0 < val z := by simp [val]

private theorem val_eq_zero_iff (z : ℕ × ℕ) : z.1 = z.2 ↔ val z = 0 := by
  simp [val, sub_eq_zero]

private def dir (a b c : Coord) : ℕ × ℕ :=
  sub (mul (sub c.1 a.1) (sub b.2 a.2)) (mul (sub b.1 a.1) (sub c.2 a.2))

private theorem val_dir (a b c : Coord) : val (dir a b c) = direction (pt a) (pt b) (pt c) := by
  simp [dir, val_sub, val_mul, direction, cross, pt]

/-! ### The segment tests -/

private def same (a b : Coord) : Bool :=
  decide ((sub a.1 b.1).1 = (sub a.1 b.1).2) && decide ((sub a.2 b.2).1 = (sub a.2 b.2).2)

private theorem same_iff (a b : Coord) : same a b = true ↔ pt a = pt b := by
  simp [same, val_eq_zero_iff, val_sub, sub_eq_zero, pt]

-- `(t - x) * (t - y)` is not positive exactly when `t` lies between `x` and `y`.
private def onClosed (a b z : Coord) : Bool :=
  decide ((dir a b z).1 = (dir a b z).2) &&
    !decide ((mul (sub z.1 a.1) (sub z.1 b.1)).2 < (mul (sub z.1 a.1) (sub z.1 b.1)).1) &&
    !decide ((mul (sub z.2 a.2) (sub z.2 b.2)).2 < (mul (sub z.2 a.2) (sub z.2 b.2)).1)

private theorem onClosed_iff (a b z : Coord) :
    onClosed a b z = true ↔ pt z ∈ segment ℝ (pt a) (pt b) := by
  have hbox (x y t : ℝ) : ¬ 0 < (t - x) * (t - y) ↔ min x y ≤ t ∧ t ≤ max x y := by
    rw [not_lt, mul_nonpos_iff, min_le_iff, le_max_iff]
    simp only [sub_nonneg, sub_nonpos]
    have := le_total x t
    have := le_total y t
    tauto
  have h : onClosed a b z = true ↔
      direction (pt a) (pt b) (pt z) = 0 ∧ onSegment (pt a) (pt b) (pt z) = true := by
    simp only [onSegment, decide_eq_true_eq]
    simp only [onClosed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, val_eq_zero_iff, val_pos_iff, val_dir, val_mul, val_sub, hbox, pt]
    tauto
  exact h.trans ⟨fun h => mem_segment_of_direction_eq_zero h.1 h.2,
    fun h => ⟨direction_eq_zero_of_mem h, onSegment_of_mem h⟩⟩

private def avoidsEndpoint (a b z : Coord) : Bool := !onClosed a b z || same z a || same z b

private def straddles (a b c d : Coord) : Bool :=
  decide ((mul (dir a b c) (dir a b d)).1 < (mul (dir a b c) (dir a b d)).2)

private theorem straddles_iff (a b c d : Coord) : straddles a b c d = true ↔
    Straddles (direction (pt a) (pt b) (pt c)) (direction (pt a) (pt b) (pt d)) := by
  simp only [straddles, decide_eq_true_eq, val_neg_iff, val_mul, val_dir, mul_neg_iff, Straddles]

/-- The segment test for the segments `ab` and `cd`, given as `((a, b), (c, d))`. -/
private def compat (q : (Coord × Coord) × (Coord × Coord)) : Bool :=
  same q.1.1 q.2.1 && same q.1.2 q.2.2 || same q.1.1 q.2.2 && same q.1.2 q.2.1 ||
    !(straddles q.2.1 q.2.2 q.1.1 q.1.2 && straddles q.1.1 q.1.2 q.2.1 q.2.2) &&
      (avoidsEndpoint q.2.1 q.2.2 q.1.1 && avoidsEndpoint q.2.1 q.2.2 q.1.2 &&
        avoidsEndpoint q.1.1 q.1.2 q.2.1 && avoidsEndpoint q.1.1 q.1.2 q.2.2)

private theorem compat_iff (a b c d : Coord) : compat ((a, b), (c, d)) = true ↔
    s(pt a, pt b) = s(pt c, pt d) ∨ EndOnly (pt a) (pt b) (pt c) (pt d) := by
  have hn (p q z : Coord) : avoidsEndpoint p q z = true ↔
      (pt z ∈ segment ℝ (pt p) (pt q) → pt z = pt p ∨ pt z = pt q) := by
    simp only [avoidsEndpoint, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      onClosed_iff, same_iff]
    tauto
  by_cases hne : s(pt a, pt b) = s(pt c, pt d)
  · simp only [hne, true_or, iff_true]
    simp [compat, same_iff, Sym2.eq_iff.mp hne]
  · simp only [hne, false_or, endOnly_iff hne]
    rw [Sym2.eq_iff] at hne
    simp only [compat, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      same_iff, straddles_iff, hn, hne, false_or, and_assoc]

/-! ### The certificate verifier -/

private def vertex (i : ConstrainedTriangulationInstance) (j : ℕ) : Coord :=
  i.2.2.getD j ((0, 0), (0, 0))

/-- Every entry of `L` in both orientations. -/
private def bothWays (L : List Edge) : List Edge := L ++ L.map fun e => (e.2, e.1)

private def compatAt (i : ConstrainedTriangulationInstance) (e f : Edge) : Bool :=
  compat ((vertex i e.1, vertex i e.2), (vertex i f.1, vertex i f.2))

/-- The verifier on a decoded instance and a list of selected edges. -/
private def check (q : ConstrainedTriangulationInstance × List Edge) : Bool :=
  let V := List.range q.1.2.2.length
  decide (q.1.2.1.dedup = q.1.2.1) &&
    q.1.2.1.all (fun e => decide (e.1 < q.1.1) && decide (e.2 < q.1.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ q.1.2.1)) &&
    decide (q.1.2.2.length = q.1.1) &&
    V.all (fun a => V.all fun b => decide (a = b) || !same (vertex q.1 a) (vertex q.1 b)) &&
    q.2.all (fun e => decide (e ∈ q.1.2.1)) &&
    (bothWays q.2).all (fun e => (bothWays q.2).all (compatAt q.1 e)) &&
    V.all fun a => V.all fun b => decide (a = b) || decide ((a, b) ∈ bothWays q.2) ||
      !(bothWays q.2).all (compatAt q.1 (a, b))

private theorem polyRaw_same : PolyRaw fun q : Coord × Coord => same q.1 q.2 := by
  unfold same sub
  fun_prop

private theorem polyRaw_compat : PolyRaw compat := by
  unfold compat straddles avoidsEndpoint onClosed same dir mul sub
  fun_prop

attribute [local fun_prop] polyRaw_same polyRaw_compat in
private theorem polyRaw_check : PolyRaw check := by
  unfold check compatAt bothWays vertex
  fun_prop

/-! ### Correctness -/

/-- The segments `ab` and `cd` are the same or meet only at common endpoints. -/
private def Compatible (i : ConstrainedTriangulationInstance) (a b c d : Fin i.1) : Prop :=
  s(a, b) = s(c, d) ∨ EndOnly (point i a) (point i b) (point i c) (point i d)

private theorem compatible_comm {i : ConstrainedTriangulationInstance} {a b c d : Fin i.1} :
    Compatible i a b c d ↔ Compatible i c d a b := by
  simp only [Compatible, EndOnly]
  rw [eq_comm, Set.inter_comm (segment ℝ (point i a) (point i b)),
    Set.inter_comm ({point i a, point i b} : Set (ℝ × ℝ))]

private theorem compatible_swap {i : ConstrainedTriangulationInstance} {a b c d : Fin i.1} :
    Compatible i b a c d ↔ Compatible i a b c d := by
  simp only [Compatible, EndOnly]
  rw [segment_symm ℝ (point i b), Set.pair_comm (point i b), Sym2.eq_swap (a := b)]

private theorem segments_iff {i : ConstrainedTriangulationInstance} {T : SimpleGraph (Fin i.1)} :
    SegmentsMeetAtEndpoints i T ↔ ∀ a b, T.Adj a b → ∀ c d, T.Adj c d → Compatible i a b c d := by
  simp only [SegmentsMeetAtEndpoints, Compatible, EndOnly, ← segment_eq]
  exact ⟨fun h a b hab c d hcd => or_iff_not_imp_left.mpr (h hab hcd),
    fun h a b c d hab hcd => (h a b hab c d hcd).resolve_left⟩

private theorem maximal_iff {i : ConstrainedTriangulationInstance} {T : SimpleGraph (Fin i.1)} :
    Maximal (SegmentsMeetAtEndpoints i) T ↔ SegmentsMeetAtEndpoints i T ∧
      ∀ a b, a ≠ b → (∀ c d, T.Adj c d → Compatible i a b c d) → T.Adj a b := by
  constructor
  · intro h
    refine ⟨h.1, fun a b hab good => ?_⟩
    let U : SimpleGraph (Fin i.1) := T ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
    have adj {c d} (hc : U.Adj c d) : T.Adj c d ∨ s(c, d) = s(a, b) := by
      simp only [U, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_singleton_iff] at hc
      exact hc.imp id And.left
    have step {x y c d : Fin i.1} (he : s(x, y) = s(a, b)) (hc : T.Adj c d) :
        Compatible i x y c d := by
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact good c d hc
      · exact compatible_swap.mpr (good c d hc)
    have hU : SegmentsMeetAtEndpoints i U := segments_iff.mpr fun x y hx c d hc => by
      rcases adj hx with hx | hx <;> rcases adj hc with hc | hc
      · exact segments_iff.mp h.1 x y hx c d hc
      · exact compatible_comm.mpr (step hc hx)
      · exact step hx hc
      · exact Or.inl (hx.trans hc.symm)
    exact h.2 hU le_sup_left (Or.inr ⟨rfl, hab⟩)
  · rintro ⟨hT, hsat⟩
    refine ⟨hT, fun U hU hle a b hab => ?_⟩
    exact hsat a b hab.ne fun c d hc => segments_iff.mp hU a b hab c d (hle hc)

private theorem graph_adj_iff {n : ℕ} {L : List Edge} {a b : Fin n} :
    (edgeGraph n L).Adj a b ↔ a ≠ b ∧ ((a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L) := Iff.rfl

-- For a loop-free edge list on `Fin n`, the entries in both orientations are the adjacencies.
private theorem forall_edges_iff {n : ℕ} {L : List Edge}
    (hL : ∀ e ∈ L, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (P : Edge → Prop) :
    (∀ e ∈ bothWays L, P e) ↔
      ∀ a b : Fin n, (edgeGraph n L).Adj a b → P (a.val, b.val) := by
  constructor
  · intro h a b hab
    exact h _ (by simpa [bothWays] using (graph_adj_iff.mp hab).2)
  · intro h e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h₁, h₂, h₃⟩ := hL e he
      exact h ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ (graph_adj_iff.mpr ⟨mt (congrArg Fin.val) h₃, Or.inl he⟩)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      obtain ⟨h₁, h₂, h₃⟩ := hL f hf
      exact h ⟨f.2, h₂⟩ ⟨f.1, h₁⟩
        (graph_adj_iff.mpr ⟨mt (congrArg Fin.val) h₃.symm, Or.inr hf⟩)

private theorem check_iff {i : ConstrainedTriangulationInstance} {L : List Edge} :
    check (i, L) = true ↔
      WellFormed i ∧ L ⊆ i.2.1 ∧ Maximal (SegmentsMeetAtEndpoints i) (edgeGraph i.1 L) := by
  have hpoint (a : Fin i.1) : pt (vertex i a.val) = point i a := by
    simp [pt, val, vertex, point, coord]
  have hinj : Function.Injective (point i) ↔ Function.Injective (coord i) :=
    ⟨fun h a b hab => h (by simp [point, hab]),
      fun h a b hab => h (by simpa [point, Prod.ext_iff] using hab)⟩
  have hall (R : ℕ → ℕ → Prop) :
      (∀ a < i.1, ∀ b < i.1, R a b) ↔ ∀ a b : Fin i.1, R a.val b.val :=
    ⟨fun h a b => h a a.2 b b.2, fun h a ha b hb => h ⟨a, ha⟩ ⟨b, hb⟩⟩
  have hdist : (∀ a < i.1, ∀ b < i.1, a = b ∨ ¬ pt (vertex i a) = pt (vertex i b)) ↔
      Function.Injective (coord i) := by
    rw [← hinj, hall]
    simp only [hpoint, ← Fin.ext_iff, or_iff_not_imp_right, not_not]
    rfl
  have hcompat (hw : WellFormed i) (a b c d : Fin i.1) :
      compatAt i (a.val, b.val) (c.val, d.val) = true ↔ Compatible i a b c d := by
    have hs : s(point i a, point i b) = s(point i c, point i d) ↔ s(a, b) = s(c, d) := by
      simp only [Sym2.eq_iff, (hinj.mpr hw.2.2).eq_iff]
    rw [compatAt, compat_iff, hpoint, hpoint, hpoint, hpoint, hs, Compatible]
  have bridge (hw : WellFormed i) (hsub : L ⊆ i.2.1) :
      ((∀ e ∈ bothWays L, ∀ f ∈ bothWays L, compatAt i e f = true) ∧
        ∀ a < i.1, ∀ b < i.1, (a = b ∨ (a, b) ∈ bothWays L) ∨
          ¬ ∀ f ∈ bothWays L, compatAt i (a, b) f = true) ↔
        Maximal (SegmentsMeetAtEndpoints i) (edgeGraph i.1 L) := by
    have hL : ∀ e ∈ L, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 := fun e he =>
      have h := hw.1.2 e (hsub he)
      ⟨h.1, h.2.1, h.2.2.1⟩
    rw [maximal_iff, segments_iff, hall]
    simp only [forall_edges_iff hL, hcompat hw]
    refine and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun b => ?_)
    have hm : (a.val, b.val) ∈ bothWays L ↔ (a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L := by
      simp [bothWays]
    rw [hm, graph_adj_iff, ← Fin.ext_iff]
    tauto
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.mem_range, same_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hd, he⟩, hn⟩, hp⟩, hsub⟩, hgood⟩, hsat⟩
    rw [hn] at hp hsat
    have hw : WellFormed i :=
      ⟨⟨hd, fun e h => by simpa only [and_assoc] using he e h⟩, hn, hdist.mp hp⟩
    exact ⟨hw, hsub, (bridge hw hsub).mp ⟨hgood, hsat⟩⟩
  · rintro ⟨hw, hsub, hm⟩
    obtain ⟨hgood, hsat⟩ := (bridge hw hsub).mpr hm
    rw [hw.2.1]
    exact ⟨⟨⟨⟨⟨⟨hw.1.1, fun e h => by simpa only [and_assoc] using hw.1.2 e h⟩, rfl⟩,
      hdist.mpr hw.2.2⟩, hsub⟩, hgood⟩, hsat⟩

private theorem certificate {i : ConstrainedTriangulationInstance}
    {T : SimpleGraph (Fin i.1)} (hT : T ≤ Graph i) :
    ∃ L : List Edge, L.Sublist i.2.1 ∧ edgeGraph i.1 L = T := by
  classical
  let pick (e : Edge) := if ha : e.1 < i.1 then
    if hb : e.2 < i.1 then decide (T.Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩) else false else false
  let L := i.2.1.filter pick
  refine ⟨L, List.filter_sublist, ?_⟩
  ext a b
  have mf (a b : Fin i.1) : (a.val, b.val) ∈ L ↔ (a.val, b.val) ∈ i.2.1 ∧ T.Adj a b := by
    simp [L, pick, a.isLt, b.isLt]
  rw [graph_adj_iff, mf, mf]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    rcases (graph_adj_iff.mp (hT h)).2 with he | he
    · exact ⟨h.ne, Or.inl ⟨he, h⟩⟩
    · exact ⟨h.ne, Or.inr ⟨he, h.symm⟩⟩

/-- **CONSTRAINED TRIANGULATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem constrainedTriangulation_mem_NP :
    constrainedTriangulationDec ∈ Cslib.Complexity.NP := by
  have cn : PolyCanonical (ℕ × ℕ) := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dn : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list (polyCanonical_prod cn cn))))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list (polyDecodable_prod dn dn))))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ ConstrainedTriangulationFeasible i) (fun x => ?_) polyRaw_check
    (fun i L h => ?_) Polynomial.X fun i ⟨hw, T, hT, hm⟩ => ?_
  · unfold constrainedTriangulationDec
    cases bitDecode (α := ConstrainedTriangulationInstance) x <;> simp
  · obtain ⟨hw, hsub, hm⟩ := check_iff.mp h
    exact ⟨hw, edgeGraph i.1 L, fun a b hab => graph_adj_iff.mpr
      ((graph_adj_iff.mp hab).imp_right (Or.imp (@hsub _) (@hsub _))), hm⟩
  · obtain ⟨L, hL, he⟩ := certificate hT
    refine ⟨L, check_iff.mpr ⟨hw, hL.subset, he.symm ▸ hm⟩, ?_⟩
    rw [Polynomial.eval_X]
    exact (Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist hL).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
