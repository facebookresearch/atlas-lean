/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarBipartiteSubcubicDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Hamiltonian circuits in planar bipartite graphs of maximum degree three

`hamiltonianCircuitPlanarBipartiteSubcubic_mem_NP` proves membership in NP. The certificate
lists the vertices in circuit order, with a bipartition colour and a side for each vertex.
The degree bound makes the chords a matching. In a planar drawing, the parity of the
circuit's vertical ray count at each chord midpoint assigns alternating chords opposite
sides. Bipartiteness lets us rotate the circuit so the first and last sides agree.

Conversely, place the vertices in circuit order along the horizontal axis, raising the
first and last vertices above the others. For each remaining chord endpoint, use the
chord's horizontal span as its height, with sign determined by the side. The conditions
on chords ensure that the resulting straight segments meet only at shared endpoints.

The verifier checks the conditions by bounded scans over the edge list and the certificate.
Every vertex of a circuit occurs in the edge list, giving a quadratic certificate bound
even though the vertex count is encoded in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarBipartiteSubcubic

open SimpleGraph FiveColor
open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)

section RayCounts

variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

private def OpenSpan (a b : V) (x : ℝ) : Prop :=
  min (D.x a) (D.x b) < x ∧ x < max (D.x a) (D.x b)

private theorem openSpan_ne {a b : V} {x : ℝ} (h : OpenSpan D a b x) :
    x ≠ D.x a ∧ x ≠ D.x b := by
  rcases le_total (D.x a) (D.x b) with hab | hab
  · simp only [OpenSpan, min_eq_left hab, max_eq_right hab] at h
    exact ⟨h.1.ne', h.2.ne⟩
  · simp only [OpenSpan, min_eq_right hab, max_eq_left hab] at h
    exact ⟨h.2.ne, h.1.ne'⟩

private noncomputable def edgeRay (e : V × V) (p : ℝ × ℝ) : ℤ :=
  rayEdge D e.1 e.2 p.1 p.2

private noncomputable def raySum (L : List (V × V)) (p : ℝ × ℝ) : ℤ :=
  (L.map fun e => edgeRay D e p).sum

private noncomputable def along (a b : V) (x : ℝ) : ℝ × ℝ := (x, D.height a b x)

private theorem chord_separation {a b u v : V} {s t : ℝ}
    (he : G.Adj a b) (hp : G.Adj u v)
    (hd : ({a, b} : Set V) ≠ {u, v})
    (hs : Span D u v s) (ht : Span D u v t)
    (ha : a = u ∨ a = v → ¬(s ≤ D.x a ∧ D.x a ≤ t))
    (hb : b = u ∨ b = v → ¬(s ≤ D.x b ∧ D.x b ≤ t)) :
    ∀ z, s ≤ z → z ≤ t → Span D a b z → D.height u v z ≠ D.height a b z := by
  intro z hsz hzt hz heq
  obtain ⟨w, hw, hw', rfl⟩ :=
    shared_of_equal D he hp hd hz ⟨hs.1.trans hsz, hzt.trans ht.2⟩ heq.symm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
  rcases hw with rfl | rfl
  · exact ha hw' ⟨hsz, hzt⟩
  · exact hb hw' ⟨hsz, hzt⟩

private theorem raySum_change (L : List (V × V)) {u v : V} {s t : ℝ}
    (hst : s ≤ t)
    (hL : ∀ e ∈ L, e.1 ≠ e.2 ∧ ∀ z, s ≤ z → z ≤ t →
      Span D e.1 e.2 z → D.height u v z ≠ D.height e.1 e.2 z) :
    raySum D L (along D u v t) - raySum D L (along D u v s) =
      (L.map fun e => cut D u v s t e.1 - cut D u v s t e.2).sum := by
  induction L with
  | nil => simp [raySum]
  | cons e L ih =>
    have he := hL e (by simp)
    have htail := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    have hd := edge_diff D he.1 hst he.2
    simp only [raySum, edgeRay, along, List.map_cons, List.sum_cons] at htail ⊢
    omega

private def Balanced (L : List (V × V)) : Prop :=
  ∀ F : V → ℤ, (L.map fun e => F e.1 - F e.2).sum = 0

private theorem raySum_const {L : List (V × V)} (hL : Balanced L)
    {u v : V} (hp : G.Adj u v) {s t : ℝ}
    (hs : Span D u v s) (ht : Span D u v t)
    (h : ∀ e ∈ L, G.Adj e.1 e.2 ∧ ({e.1, e.2} : Set V) ≠ {u, v} ∧
      ∀ w ∈ ({e.1, e.2} : Set V), w ∈ ({u, v} : Set V) →
        D.x w ≠ s ∧ D.x w ≠ t) :
    raySum D L (along D u v s) = raySum D L (along D u v t) := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (fun e he => ⟨(h e he).1, (h e he).2.1, fun w hw hw' =>
      ((h e he).2.2 w hw hw').symm⟩) (le_of_not_ge hst)).symm
  suffices hr : raySum D L (along D u v t) - raySum D L (along D u v s) = 0 by omega
  rw [raySum_change D L hst, hL]
  intro e he
  obtain ⟨ha, hd, hu⟩ := h e he
  have ex {w : V} (hw : w ∈ ({e.1, e.2} : Set V)) (hw' : w ∈ ({u, v} : Set V)) :
      ¬(s ≤ D.x w ∧ D.x w ≤ t) := by
    obtain ⟨hws, hwt⟩ := hu w hw hw'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw'
    rcases le_total (D.x u) (D.x v) with huv | huv
    · simp only [Span, min_eq_left huv, max_eq_right huv] at hs ht
      rcases hw' with rfl | rfl
      · exact fun hh => hws (le_antisymm hs.1 hh.1)
      · exact fun hh => hwt (le_antisymm hh.2 ht.2)
    · simp only [Span, min_eq_right huv, max_eq_left huv] at hs ht
      rcases hw' with rfl | rfl
      · exact fun hh => hwt (le_antisymm hh.2 ht.2)
      · exact fun hh => hws (le_antisymm hs.1 hh.1)
  exact ⟨ha.ne, chord_separation D ha hp hd hs ht
    (fun h => ex (by simp) (by simpa using h))
    (fun h => ex (by simp) (by simpa using h))⟩

private theorem raySum_append (L M : List (V × V)) (p : ℝ × ℝ) :
    raySum D (L ++ M) p = raySum D L p + raySum D M p := by
  simp [raySum]

private theorem edgeRay_rev {a b : V} (h : a ≠ b) (p : ℝ × ℝ) :
    edgeRay D (b, a) p = -edgeRay D (a, b) p :=
  rayEdge_rev D h _ _

private theorem exists_neighborhood [Finite V] (a : V) :
    ∃ r > (0 : ℝ), ∀ b, b ≠ a → r < |D.x b - D.x a| := by
  classical
  let instVertices : Fintype V := Fintype.ofFinite V
  let T := Finset.univ.erase a
  by_cases h : T.Nonempty
  · obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image T (fun b => |D.x b - D.x a|) h
    have hpos := abs_pos.mpr (sub_ne_zero.mpr (D.xinj.ne (Finset.mem_erase.mp hb).1))
    exact ⟨_, half_pos hpos, fun c hc => (half_lt_self hpos).trans_le (hmin c (by simp [T, hc]))⟩
  · exact ⟨1, zero_lt_one, fun b hb => (h ⟨b, by simp [T, hb]⟩).elim⟩

private noncomputable def sample (a b : V) (r : ℝ) : ℝ :=
  if D.x a < D.x b then D.x a + r else D.x a - r

private theorem sample_span {a b : V} {r : ℝ} (h : a ≠ b) (hr : 0 < r)
    (hsmall : r < |D.x b - D.x a|) : OpenSpan D a b (sample D a b r) := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with hx | hx
  · rw [OpenSpan, min_eq_left hx.le, max_eq_right hx.le, sample, ite_eq_left hx]
    rw [abs_of_pos (sub_pos.mpr hx)] at hsmall
    constructor <;> linarith
  · rw [OpenSpan, min_eq_right hx.le, max_eq_left hx.le, sample, ite_eq_right hx.not_gt]
    rw [abs_of_neg (sub_neg.mpr hx)] at hsmall
    constructor <;> linarith

private theorem sample_order {a b c : V} {r : ℝ} (hc : c ≠ a)
    (hr : 0 < r) (hsmall : r < |D.x c - D.x a|) :
    (D.x c < min (D.x a) (sample D a b r)) ∨
    (max (D.x a) (sample D a b r) < D.x c) := by
  rcases lt_or_gt_of_ne (D.xinj.ne hc) with h | h
  · left
    rw [abs_of_neg (sub_neg.mpr h)] at hsmall
    rw [lt_min_iff]
    exact ⟨h, by unfold sample; split <;> linarith⟩
  · right
    rw [abs_of_pos (sub_pos.mpr h)] at hsmall
    rw [max_lt_iff]
    exact ⟨h, by unfold sample; split <;> linarith⟩

private theorem local_edge_constant {a b c d : V} {r : ℝ}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hc : c ≠ a) (hd : d ≠ a)
    (hr : 0 < r) (hn : ∀ w, w ≠ a → r < |D.x w - D.x a|) :
    edgeRay D (c, d) (along D a b (sample D a b r)) =
      edgeRay D (c, d) (D.point a) := by
  let x := sample D a b r
  have hx := sample_span D hab.ne hr (hn b hab.ne')
  have hc' := sample_order (b := b) D hc hr (hn c hc)
  have hd' := sample_order (b := b) D hd hr (hn d hd)
  have pairNe : ({c, d} : Set V) ≠ {a, b} := by
    intro he
    have : a ∈ ({c, d} : Set V) := by rw [he]; simp
    simp [hc.symm, hd.symm] at this
  have go (s t : ℝ) (hst : s ≤ t) (hs : Span D a b s) (ht : Span D a b t)
      (hlo : min (D.x a) x ≤ s) (hhi : t ≤ max (D.x a) x) :
      rayEdge D c d t (D.height a b t) = rayEdge D c d s (D.height a b s) := by
    have outside {w : V} (hw : D.x w < min (D.x a) x ∨ max (D.x a) x < D.x w) :
        ¬(s ≤ D.x w ∧ D.x w ≤ t) := by
      rcases hw with hw | hw
      · exact fun he => hw.not_ge (hlo.trans he.1)
      · exact fun he => hw.not_ge (he.2.trans hhi)
    have diff := edge_diff D hcd.ne hst (chord_separation D hcd hab pairNe hs ht
      (fun _ => outside hc') (fun _ => outside hd'))
    have zero {w : V} (hw : ¬(s ≤ D.x w ∧ D.x w ≤ t)) : cut D a b s t w = 0 := by
      simp [cut, tick, show ¬ (s < D.x w ∧ D.x w ≤ t ∧ D.height a b (D.x w) < D.y w)
        from fun h => hw ⟨h.1.le, h.2.1⟩]
    rw [zero (outside hc'), zero (outside hd')] at diff
    omega
  have ha : Span D a b (D.x a) := ⟨min_le_left .., le_max_left ..⟩
  have hx' : Span D a b x := ⟨hx.1.le, hx.2.le⟩
  change rayEdge D c d x (D.height a b x) = rayEdge D c d (D.x a) (D.y a)
  rw [← D.height_left a b]
  rcases le_total (D.x a) x with h | h
  · exact go _ _ h ha hx' (min_le_left ..) (le_max_right ..)
  · exact (go _ _ h hx' ha (min_le_right ..) (le_max_left ..)).symm

private theorem local_sum_constant {a b : V} {r : ℝ} (hab : G.Adj a b)
    (hr : 0 < r) (hn : ∀ w, w ≠ a → r < |D.x w - D.x a|)
    (L : List (V × V)) (hL : ∀ e ∈ L, G.Adj e.1 e.2 ∧ e.1 ≠ a ∧ e.2 ≠ a) :
    raySum D L (along D a b (sample D a b r)) = raySum D L (D.point a) := by
  unfold raySum
  congr 1
  exact List.map_congr_left fun e he => local_edge_constant D hab (hL e he).1
    (hL e he).2.1 (hL e he).2.2 hr hn

private noncomputable def spokeRay (a u v : V) (r : ℝ) : ℤ :=
  edgeRay D (a, v) (along D a u (sample D a u r))

private theorem spoke_pair {a u v : V} {r : ℝ} (hu : G.Adj a u) (hv : G.Adj a v)
    (huv : u ≠ v) (hr : 0 < r) (hn : ∀ w, w ≠ a → r < |D.x w - D.x a|) :
    (spokeRay D a u v r + spokeRay D a v u r) % 2 =
      tick ((D.x a < D.x u) ↔ (D.x a < D.x v)) := by
  let right (w : V) := D.x a < D.x w
  have formulas {b c : V} (hc : c ≠ a) :
      spokeRay D a b c r =
        if right b ∧ right c then tick (D.slope a b < D.slope a c)
        else if ¬right b ∧ ¬right c then -tick (D.slope a c < D.slope a b) else 0 := by
    unfold spokeRay edgeRay along rayEdge sample right
    dsimp
    have hgap := hn c hc
    rcases lt_or_gt_of_ne (D.xinj.ne hc.symm) with hx | hx
    · rw [abs_of_pos (sub_pos.mpr hx)] at hgap
      by_cases hb : D.x a < D.x b
      · simp only [hb, hx, ite_true, and_self, tick, ite_eq_left (by linarith : D.x a ≤ D.x a + r),
          ite_eq_right (by linarith : ¬D.x c ≤ D.x a + r), sub_zero, mul_one,
          D.height_lt_iff_slope (by linarith : D.x a < D.x a + r)]
      · simp [hb, hx, tick, show ¬D.x a ≤ D.x a - r by linarith,
          show ¬D.x c ≤ D.x a - r by linarith]
    · rw [abs_of_neg (sub_neg.mpr hx)] at hgap
      by_cases hb : D.x a < D.x b
      · simp [hb, hx.not_gt, tick, show D.x a ≤ D.x a + r by linarith,
          show D.x c ≤ D.x a + r by linarith]
      · have cmp : D.height a b (D.x a - r) < D.height a c (D.x a - r) ↔
            D.slope a c < D.slope a b := by
          rw [Drawing.height, Drawing.height, add_lt_add_iff_left,
            show D.x a - r - D.x a = -r by ring, neg_mul, neg_mul, neg_lt_neg_iff,
            mul_lt_mul_iff_right₀ hr]
        simp [hb, hx.not_gt, tick, cmp, show ¬D.x a ≤ D.x a - r by linarith,
          show D.x c ≤ D.x a - r by linarith]
  have diff {x : ℝ} (hx : OpenSpan D a u x) (hy : OpenSpan D a v x) :
      D.slope a u ≠ D.slope a v := by
    intro h
    have hpair : ({a, u} : Set V) ≠ {a, v} := by
      intro h'
      have : u ∈ ({a, v} : Set V) := h' ▸ (by simp : u ∈ ({a, u} : Set V))
      simp [hu.ne', huv] at this
    obtain ⟨w, hw, _, hwx⟩ := shared_of_equal D hu hv hpair
      ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ (by simp [Drawing.height, h])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    exact hw.elim (fun e => (openSpan_ne D hx).1 (hwx.symm.trans (congrArg D.x e)))
      (fun e => (openSpan_ne D hx).2 (hwx.symm.trans (congrArg D.x e)))
  rw [formulas hv.ne', formulas hu.ne']
  change _ = tick (right u ↔ right v)
  by_cases h₁ : right u <;> by_cases h₂ : right v
  · have hx : sample D a u r = sample D a v r := by
      rw [sample, sample, ite_eq_left h₁, ite_eq_left h₂]
    have h := diff (sample_span D hu.ne hr (hn u hu.ne'))
      (hx ▸ sample_span D hv.ne hr (hn v hv.ne'))
    rcases lt_or_gt_of_ne h with hl | hl <;> simp [h₁, h₂, tick, hl, hl.not_gt]
  · simp [h₁, h₂, tick]
  · simp [h₁, h₂, tick]
  · have hx : sample D a u r = sample D a v r := by
      rw [sample, sample, ite_eq_right h₁, ite_eq_right h₂]
    have h := diff (sample_span D hu.ne hr (hn u hu.ne'))
      (hx ▸ sample_span D hv.ne hr (hn v hv.ne'))
    rcases lt_or_gt_of_ne h with hl | hl <;> simp [h₁, h₂, tick, hl, hl.not_gt]

private noncomputable def nearSpoke (a b : V) (r : ℝ) : ℝ × ℝ :=
  along D a b (sample D a b r)

-- At the common vertex of three spokes, each pair of spokes lying on the same side of
-- the vertical line contributes one to the change of parity.
private theorem local_parity {a u v w : V} (hu : G.Adj a u) (hv : G.Adj a v) (hw : G.Adj a w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {r : ℝ} (hr : 0 < r)
    (hn : ∀ b, b ≠ a → r < |D.x b - D.x a|)
    (L M : List (V × V))
    (hL : ∀ e ∈ L, G.Adj e.1 e.2 ∧ e.1 ≠ a ∧ e.2 ≠ a)
    (hM : ∀ e ∈ M, G.Adj e.1 e.2 ∧ e.1 ≠ a ∧ e.2 ≠ a) :
    (raySum D ((a, u) :: L ++ M ++ [(v, a)]) (nearSpoke D a w r) -
      raySum D ((a, u) :: L ++ [(w, a)]) (nearSpoke D a v r) -
      raySum D ((a, w) :: M ++ [(v, a)]) (nearSpoke D a u r)) % 2 = 1 := by
  have hLU := local_sum_constant D hv hr hn L hL
  have hLW := local_sum_constant D hw hr hn L hL
  have hMU := local_sum_constant D hu hr hn M hM
  have hMW := local_sum_constant D hw hr hn M hM
  have huv' := spoke_pair D hu hv huv hr hn
  have huw' := spoke_pair D hu hw huw hr hn
  have hvw' := spoke_pair D hv hw hvw hr hn
  have par :
      tick ((D.x a < D.x u) ↔ (D.x a < D.x v)) +
      tick ((D.x a < D.x u) ↔ (D.x a < D.x w)) +
      tick ((D.x a < D.x v) ↔ (D.x a < D.x w)) = 1 ∨
      tick ((D.x a < D.x u) ↔ (D.x a < D.x v)) +
      tick ((D.x a < D.x u) ↔ (D.x a < D.x w)) +
      tick ((D.x a < D.x v) ↔ (D.x a < D.x w)) = 3 := by
    by_cases h₁ : D.x a < D.x u <;> by_cases h₂ : D.x a < D.x v <;>
      by_cases h₃ : D.x a < D.x w <;> simp [tick, h₁, h₂, h₃]
  have cons (e : V × V) (A : List (V × V)) (p : ℝ × ℝ) :
      raySum D (e :: A) p = edgeRay D e p + raySum D A p := rfl
  unfold raySum at hLU hLW hMU hMW
  simp only [cons, raySum_append, edgeRay_rev D hv.ne, edgeRay_rev D hw.ne,
    show ∀ p, raySum D [] p = 0 from fun _ => rfl, add_zero]
  simp only [nearSpoke, spokeRay] at *
  unfold raySum
  omega

private def trace (w : ℕ → V) (a : ℕ) : ℕ → List (V × V)
  | 0 => []
  | k + 1 => (w a, w (a + 1)) :: trace w (a + 1) k

private theorem trace_append (w : ℕ → V) (a k l : ℕ) :
    trace w a (k + l) = trace w a k ++ trace w (a + k) l := by
  induction k generalizing a with
  | zero => simp [trace]
  | succ k ih =>
    rw [show k + 1 + l = k + l + 1 by omega, trace, trace, List.cons_append, ih]
    rw [show a + 1 + k = a + (k + 1) by omega]

private theorem mem_trace {w : ℕ → V} {a k : ℕ} {e : V × V} :
    e ∈ trace w a k ↔ ∃ i, a ≤ i ∧ i < a + k ∧ e = (w i, w (i + 1)) := by
  induction k generalizing a with
  | zero =>
    constructor
    · intro h
      cases h
    · rintro ⟨i, hi, hj, _⟩
      omega
  | succ k ih =>
    rw [trace, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hj, he⟩)
      · exact ⟨a, le_rfl, by omega, rfl⟩
      · exact ⟨i, by omega, by omega, he⟩
    · rintro ⟨i, hi, hj, he⟩
      by_cases h : i = a
      · exact .inl (h ▸ he)
      · exact .inr ⟨i, by omega, by omega, he⟩

private theorem trace_telescope (w : ℕ → V) (F : V → ℤ) (a k : ℕ) :
    ((trace w a k).map fun e => F e.1 - F e.2).sum = F (w a) - F (w (a + k)) := by
  induction k generalizing a with
  | zero => simp [trace]
  | succ k ih =>
    simp only [trace, List.map_cons, List.sum_cons, ih]
    rw [show a + 1 + k = a + (k + 1) by omega]
    omega

private theorem balanced_closed (w : ℕ → V) {a k : ℕ} (h : w (a + k) = w a) :
    Balanced (trace w a k) := by
  intro F
  rw [trace_telescope, h, sub_self]

private theorem balanced_arc (w : ℕ → V) (a k : ℕ) :
    Balanced (trace w a k ++ [(w (a + k), w a)]) := by
  intro F
  simp [trace_telescope]

private theorem balanced_cons_arc (w : ℕ → V) (a k : ℕ) :
    Balanced ((w (a + k), w a) :: trace w a k) := by
  intro F
  simp [trace_telescope]

private def Avoids (L : List (V × V)) (u : V) : Prop :=
  ∀ e ∈ L, u ≠ e.1 ∧ u ≠ e.2

private theorem distinct_edges {a b c d : V}
    (h : c ≠ a ∧ c ≠ b) : ({a, b} : Set V) ≠ {c, d} := by
  intro he
  have : c ∈ ({a, b} : Set V) := he.symm ▸ (by simp : c ∈ ({c, d} : Set V))
  simp [h.1, h.2] at this

private theorem raySum_to_vertex {L : List (V × V)} (hL : Balanced L)
    (hEdges : ∀ e ∈ L, G.Adj e.1 e.2)
    {u v : V} (hp : G.Adj u v) (hv : Avoids L v)
    {s : ℝ} (hs : Span D u v s) (hstart : s ≠ D.x u ∨ Avoids L u) :
    raySum D L (along D u v s) = raySum D L (D.point v) := by
  have h := raySum_const D hL hp hs ⟨min_le_right .., le_max_right ..⟩ ?_
  · unfold along at h
    rw [D.height_right hp.ne] at h
    exact h
  intro e he
  refine ⟨hEdges e he, ?_, ?_⟩
  · simpa only [Set.pair_comm v u] using distinct_edges (c := v) (d := u) (hv e he)
  intro z hz hpz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hpz
  rcases hpz with rfl | rfl
  · refine ⟨?_, D.xinj.ne hp.ne⟩
    rcases hstart with h | h
    · exact h.symm
    · exact (hz.elim (h e he).1 (h e he).2).elim
  · exact (hz.elim (hv e he).1 (hv e he).2).elim

private theorem raySum_interior {L : List (V × V)} (hL : Balanced L)
    {u v : V} (hp : G.Adj u v) {s t : ℝ} (hs : OpenSpan D u v s) (ht : OpenSpan D u v t)
    (h : ∀ e ∈ L, G.Adj e.1 e.2 ∧ ({e.1, e.2} : Set V) ≠ {u, v}) :
    raySum D L (along D u v s) = raySum D L (along D u v t) := by
  apply raySum_const D hL hp ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩
  intro e he
  refine ⟨(h e he).1, (h e he).2, ?_⟩
  intro z _ hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact ⟨(openSpan_ne D hs).1.symm, (openSpan_ne D ht).1.symm⟩
  · exact ⟨(openSpan_ne D hs).2.symm, (openSpan_ne D ht).2.symm⟩

private theorem raySum_between {L : List (V × V)} (hL : Balanced L)
    (hadj : ∀ e ∈ L, G.Adj e.1 e.2) {w : ℕ → V} {i j : ℕ} (hij : i ≤ j)
    (hstep : ∀ k, i ≤ k → k < j → G.Adj (w k) (w (k + 1)))
    (hfree : ∀ k, i ≤ k → k ≤ j → Avoids L (w k)) :
    raySum D L (D.point (w i)) = raySum D L (D.point (w j)) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · rw [h]
    refine (ih (by omega) (fun k h₁ h₂ => hstep k h₁ (by omega))
      (fun k h₁ h₂ => hfree k h₁ (by omega))).trans ?_
    simpa [along] using raySum_to_vertex D hL hadj (hstep j (by omega) (by omega))
      (hfree (j + 1) hij le_rfl) ⟨min_le_left .., le_max_left ..⟩
      (.inr (hfree j (by omega) (by omega)))

private noncomputable def midpoint (a b : V) : ℝ := (D.x a + D.x b) / 2

private theorem midpoint_span {a b : V} (hne : a ≠ b) : OpenSpan D a b (midpoint D a b) := by
  rcases lt_or_gt_of_ne (D.xinj.ne hne) with h | h
  · rw [OpenSpan, min_eq_left h.le, max_eq_right h.le, midpoint]
    constructor <;> linarith
  · rw [OpenSpan, min_eq_right h.le, max_eq_left h.le, midpoint]
    constructor <;> linarith

private theorem symm_midpoint {a b : V} (hne : a ≠ b) :
    along D a b (midpoint D a b) = along D b a (midpoint D b a) := by
  simp [along, midpoint, add_comm, D.height_symm hne]

-- Cut the circuit at the first endpoint of one chord. Its two complementary arcs,
-- closed by that chord, give two balanced traces whose ray counts add to the original.
private theorem alternating_parity [Finite V] {w : ℕ → V} {n b c d : ℕ}
    (hbc : 0 < b ∧ b < c ∧ c < d ∧ d < n)
    (hinj : ∀ ⦃i j⦄, i < n → j < n → w i = w j → i = j)
    (hclose : w n = w 0)
    (hstep : ∀ i < n, G.Adj (w i) (w (i + 1)))
    (he : G.Adj (w 0) (w c)) (hf : G.Adj (w b) (w d)) :
    (raySum D (trace w 0 n) (along D (w 0) (w c) (midpoint D (w 0) (w c))) -
      raySum D (trace w 0 n) (along D (w b) (w d) (midpoint D (w b) (w d)))) % 2 = 1 := by
  let A := trace w 0 c ++ [(w c, w 0)]
  let B := (w 0, w c) :: trace w c (n - c)
  have hA : Balanced A := by simpa [A] using balanced_arc w 0 c
  have hB : Balanced B := by
    simpa [B, Nat.add_sub_of_le (show c ≤ n by omega), hclose] using
      balanced_cons_arc w c (n - c)
  have hT : Balanced (trace w 0 n) := balanced_closed w (by simpa)
  have hab : ∀ e ∈ A, G.Adj e.1 e.2 := by
    simp only [A, List.mem_append, List.mem_singleton, mem_trace]
    rintro p (⟨i, _, hi, rfl⟩ | rfl)
    · exact hstep i (by omega)
    · exact he.symm
  have hbb : ∀ e ∈ B, G.Adj e.1 e.2 := by
    simp only [B, List.mem_cons, mem_trace]
    rintro p (rfl | ⟨i, _, hi, rfl⟩)
    · exact he
    · exact hstep i (by omega)
  have ne {i j : ℕ} (hi : i < n) (hj : j < n) (h : i ≠ j) : w i ≠ w j :=
    fun e => h (hinj hi hj e)
  have freeA (i : ℕ) (hi : c < i) (hj : i < n) : Avoids A (w i) := by
    simp only [Avoids, A, List.mem_append, List.mem_singleton, mem_trace]
    rintro p (⟨k, _, hk, rfl⟩ | rfl)
    all_goals exact ⟨ne hj (by omega) (by omega), ne hj (by omega) (by omega)⟩
  have freeB (i : ℕ) (hi : 0 < i) (hj : i < c) : Avoids B (w i) := by
    simp only [Avoids, B, List.mem_cons, mem_trace]
    rintro p (rfl | ⟨k, hk, hl, rfl⟩)
    · exact ⟨ne (by omega) (by omega) (by omega), ne (by omega) (by omega) (by omega)⟩
    refine ⟨ne (by omega) (by omega) (by omega), ?_⟩
    by_cases h : k + 1 = n
    · rw [h, hclose]
      exact ne (by omega) (by omega) (by omega)
    · exact ne (by omega) (by omega) (by omega)
  obtain ⟨r, hr, hsmall⟩ := exists_neighborhood D (w 0)
  have hfirst : G.Adj (w 0) (w 1) := hstep 0 (by omega)
  have hlast : G.Adj (w 0) (w (n - 1)) := by
    have hh := (hstep (n - 1) (by omega)).symm
    rwa [show n - 1 + 1 = n by omega, hclose] at hh
  have sweepA :
      raySum D A (nearSpoke D (w 0) (w (n - 1)) r) =
        raySum D A (along D (w b) (w d) (midpoint D (w b) (w d))) := by
    have hx := sample_span D hlast.ne hr (hsmall _ hlast.ne')
    have hm := midpoint_span D hf.ne
    have hs := raySum_to_vertex D hA hab hlast (freeA (n - 1) (by omega) (by omega))
      ⟨hx.1.le, hx.2.le⟩ (.inl (openSpan_ne D hx).1)
    have ht := raySum_to_vertex D hA hab hf (freeA d (by omega) (by omega))
      ⟨hm.1.le, hm.2.le⟩ (.inl (openSpan_ne D hm).1)
    exact hs.trans ((raySum_between D hA hab (w := w) (i := d) (j := n - 1) (by omega)
      (fun k _ hk => hstep k (by omega)) (fun k h₁ h₂ => freeA k (by omega) (by omega))).symm.trans
      ht.symm)
  have sweepB :
      raySum D B (nearSpoke D (w 0) (w 1) r) =
        raySum D B (along D (w b) (w d) (midpoint D (w b) (w d))) := by
    have hx := sample_span D hfirst.ne hr (hsmall _ hfirst.ne')
    have hm := midpoint_span D hf.symm.ne
    have hs := raySum_to_vertex D hB hbb hfirst (freeB 1 (by omega) (by omega))
      ⟨hx.1.le, hx.2.le⟩ (.inl (openSpan_ne D hx).1)
    have ht := raySum_to_vertex D hB hbb hf.symm (freeB b (by omega) (by omega))
      ⟨hm.1.le, hm.2.le⟩ (.inl (openSpan_ne D hm).1)
    rw [symm_midpoint D hf.ne]
    exact hs.trans ((raySum_between D hB hbb (w := w) (i := 1) (j := b) (by omega)
      (fun k _ hk => hstep k (by omega)) (fun k h₁ h₂ => freeB k (by omega) (by omega))).trans
      ht.symm)
  have sweepT :
      raySum D (trace w 0 n) (nearSpoke D (w 0) (w c) r) =
        raySum D (trace w 0 n) (along D (w 0) (w c) (midpoint D (w 0) (w c))) := by
    apply raySum_interior D hT he (sample_span D he.ne hr (hsmall _ he.ne'))
      (midpoint_span D he.ne)
    simp only [mem_trace, Nat.zero_le, true_and, zero_add]
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨hstep i hi, ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [Set.pair_comm (w 0) (w c)]
      exact distinct_edges ⟨he.ne', ne (by omega) (by omega) (by omega)⟩
    by_cases hend : i + 1 = n
    · rw [hend, hclose, Set.pair_comm (w 0) (w c)]
      exact distinct_edges ⟨ne (by omega) (by omega) (by omega), he.ne'⟩
    · exact distinct_edges ⟨ne (by omega) hi (by omega), ne (by omega) (by omega) (by omega)⟩
  have join (p : ℝ × ℝ) : raySum D (trace w 0 n) p = raySum D A p + raySum D B p := by
    have hsplit : trace w 0 n = trace w 0 c ++ trace w c (n - c) := by
      simpa [Nat.add_sub_of_le (show c ≤ n by omega)] using trace_append w 0 c (n - c)
    rw [hsplit]
    simp [A, B, raySum, edgeRay_rev D he.ne]
  have expandA : trace w 0 c = (w 0, w 1) :: trace w 1 (c - 1) := by
    nth_rw 1 [show c = (c - 1) + 1 by omega]
    rfl
  have expandB : trace w c (n - c) = trace w c (n - 1 - c) ++ [(w (n - 1), w 0)] := by
    have hsplit := trace_append w c (n - 1 - c) 1
    rw [show n - 1 - c + 1 = n - c by omega,
      show c + (n - 1 - c) = n - 1 by omega] at hsplit
    simpa only [trace, show n - 1 + 1 = n by omega, hclose] using hsplit
  have expandT : trace w 0 n =
      (w 0, w 1) :: trace w 1 (c - 1) ++ trace w c (n - 1 - c) ++ [(w (n - 1), w 0)] := by
    have hsplit : trace w 0 n = trace w 0 c ++ trace w c (n - c) := by
      simpa [Nat.add_sub_of_le (show c ≤ n by omega)] using trace_append w 0 c (n - c)
    simp [hsplit, expandA, expandB, List.append_assoc]
  have hlocal := local_parity D hfirst hlast he
    (ne (by omega) (by omega) (by omega)) (ne (by omega) (by omega) (by omega))
    (ne (by omega) (by omega) (by omega)) hr hsmall
    (trace w 1 (c - 1)) (trace w c (n - 1 - c))
    (by
      simp only [mem_trace]
      rintro _ ⟨i, hi, hj, rfl⟩
      exact ⟨hstep i (by omega), ne (by omega) (by omega) (by omega),
        ne (by omega) (by omega) (by omega)⟩)
    (by
      simp only [mem_trace]
      rintro _ ⟨i, hi, hj, rfl⟩
      exact ⟨hstep i (by omega), ne (by omega) (by omega) (by omega),
        ne (by omega) (by omega) (by omega)⟩)
  rw [← expandT] at hlocal
  have h₁ : A = (w 0, w 1) :: trace w 1 (c - 1) ++ [(w c, w 0)] := by simp [A, expandA]
  have h₂ : B = (w 0, w c) :: trace w c (n - 1 - c) ++ [(w (n - 1), w 0)] := by simp [B, expandB]
  rw [← h₁, ← h₂, sweepT, sweepA, sweepB] at hlocal
  rw [join (along D (w b) (w d) (midpoint D (w b) (w d)))]
  omega

end RayCounts

section Circuit

variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

private def Circuit (f : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, G.Adj (f i) (f (i + 1))

private def Chord (f : Fin n ≃ V) (i j : Fin n) : Prop :=
  G.Adj (f i) (f j) ∧ i + 1 ≠ j ∧ j + 1 ≠ i

private theorem chord_symm {f : Fin n ≃ V} {i j : Fin n} (h : Chord (G := G) f i j) :
    Chord (G := G) f j i := ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem add_one_val (hn : 3 ≤ n) (i : Fin n) :
    (i + 1).val = (i.val + 1) % n := by
  simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega)]

private theorem next_iff (hn : 3 ≤ n) {i j : Fin n} :
    i + 1 = j ↔ i.val + 1 = j.val ∨ i.val + 1 = n ∧ j.val = 0 := by
  rw [← Fin.val_inj, add_one_val hn]
  have hi := i.isLt
  by_cases he : i.val + 1 = n
  · rw [he, Nat.mod_self]
    have hj := j.isLt
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [he]

private theorem hamiltonian_circuit {G : SimpleGraph (Fin n)} (hn : 3 ≤ n) :
    G.IsHamiltonian ↔ ∃ f : Equiv.Perm (Fin n), Circuit (G := G) f := by
  rw [isHamiltonian_iff_cycleGraph_isContained (by simpa using hn), Fintype.card_fin]
  constructor
  · rintro ⟨c⟩
    let f := Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective')
    refine ⟨f, fun i => c.toHom.map_rel' (cycleGraph_adj'.mpr (.inr ?_))⟩
    simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
  · rintro ⟨f, hf⟩
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro i j hij
    have one : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
    rcases cycleGraph_adj'.mp hij with h | h
    · have eq : i - j = 1 := Fin.ext (h.trans one.symm)
      rw [sub_eq_iff_eq_add.mp eq, add_comm]
      exact (hf j).symm
    · have eq : j - i = 1 := Fin.ext (h.trans one.symm)
      rw [sub_eq_iff_eq_add.mp eq, add_comm]
      exact hf i

private noncomputable def circuitRay (D : Drawing G) (f : Fin n ≃ V) (p : ℝ × ℝ) : ℤ :=
  ∑ i : Fin n, edgeRay D (f i, f (i + 1)) p

private noncomputable def chordPage (D : Drawing G) (f : Fin n ≃ V) (u v : V) : Bool :=
  decide (circuitRay D f (along D u v (midpoint D u v)) % 2 = 1)

private theorem chordPage_symm (D : Drawing G) (f : Fin n ≃ V) {u v : V} (h : u ≠ v) :
    chordPage D f u v = chordPage D f v u := by
  unfold chordPage
  rw [symm_midpoint D h]

private def cyclic (f : Fin n ≃ V) (i : ℕ) : V := f (Fin.ofNat n i)

private theorem ofNat_succ (hn : 3 ≤ n) (i : ℕ) :
    Fin.ofNat n (i + 1) = Fin.ofNat n i + 1 := by
  apply Fin.ext
  rw [add_one_val hn, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_add_mod]

private theorem trace_ray_eq (D : Drawing G) (w : ℕ → V) (a k : ℕ) (p : ℝ × ℝ) :
    raySum D (trace w a k) p =
      ∑ i : Fin k, edgeRay D (w (a + i.val), w (a + i.val + 1)) p := by
  induction k generalizing a with
  | zero => simp [trace, raySum]
  | succ k ih =>
    rw [Fin.sum_univ_succ, trace, show ∀ e L, raySum D (e :: L) p =
      edgeRay D e p + raySum D L p from fun _ _ => rfl, ih]
    simp [Nat.add_left_comm, Nat.add_comm]

private theorem trace_circuitRay (D : Drawing G) (hn : 3 ≤ n) (f : Fin n ≃ V) (p : ℝ × ℝ) :
    raySum D (trace (cyclic f) 0 n) p = circuitRay D f p := by
  rw [trace_ray_eq, circuitRay]
  congr 1
  funext i
  simp only [Nat.zero_add, cyclic, ofNat_succ hn, show Fin.ofNat n i.val = i from
    Fin.ext (Nat.mod_eq_of_lt i.isLt)]

private def rotated (f : Fin n ≃ V) (s : Fin n) : Fin n ≃ V :=
  (Equiv.addLeft s).trans f

private theorem rotated_circuit (f : Fin n ≃ V) (s : Fin n) (hf : Circuit (G := G) f) :
    Circuit (G := G) (rotated f s) := by
  intro i
  simpa [rotated, add_assoc] using hf (s + i)

private theorem rotated_ray (D : Drawing G) (f : Fin n ≃ V) (s : Fin n) (p : ℝ × ℝ) :
    circuitRay D (rotated f s) p = circuitRay D f p := by
  unfold circuitRay
  simpa [rotated, add_assoc] using Equiv.sum_comp (Equiv.addLeft s)
    (fun i => edgeRay D (f i, f (i + 1)) p)

private theorem rotated_page (D : Drawing G) (f : Fin n ≃ V) (s : Fin n) (u v : V) :
    chordPage D (rotated f s) u v = chordPage D f u v := by
  simp [chordPage, rotated_ray]

private theorem interlaced_pages [Finite V] (D : Drawing G)
    (hn : 3 ≤ n) (f : Fin n ≃ V) (hf : Circuit (G := G) f) {a b c d : Fin n}
    (h : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val)
    (he : G.Adj (f a) (f c)) (hh : G.Adj (f b) (f d)) :
    chordPage D f (f a) (f c) ≠ chordPage D f (f b) (f d) := by
  let g := rotated f a
  have w0 : cyclic g 0 = f a := by simp [g, cyclic, rotated, Fin.ofNat]
  have shift (i : Fin n) (hi : a.val ≤ i.val) : cyclic g (i.val - a.val) = f i := by
    unfold cyclic g rotated
    apply congrArg f
    apply Fin.ext
    change (a + Fin.ofNat n (i.val - a.val)).val = i.val
    rw [Fin.val_add, Fin.val_ofNat]
    have hil := i.isLt
    have hgap : i.val - a.val < n := by omega
    rw [Nat.mod_eq_of_lt hgap, Nat.add_sub_of_le hi, Nat.mod_eq_of_lt hil]
  have par := alternating_parity D (w := cyclic g) (n := n) (b := b.val - a.val)
    (c := c.val - a.val) (d := d.val - a.val)
    (by have := d.isLt; omega)
    (by
      intro i j hi hj hij
      have heq := congrArg Fin.val (g.injective hij)
      simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using heq)
    (by
      unfold cyclic
      exact congrArg g (Fin.ext (by simp)))
    (by
      intro i _
      simpa only [cyclic, ofNat_succ hn] using rotated_circuit f a hf (Fin.ofNat n i))
    (by rwa [w0, shift c (by omega)])
    (by rwa [shift b (by omega), shift d (by omega)])
  rw [w0, shift b (by omega), shift c (by omega), shift d (by omega),
    trace_circuitRay D hn, trace_circuitRay D hn, rotated_ray, rotated_ray] at par
  intro hp
  unfold chordPage at hp
  have hb := Bool.eq_iff_iff.mp hp
  simp only [decide_eq_true_eq] at hb
  omega

end Circuit

section StraightLine

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

private def rank (a : Fin n) : ℝ := a.val

private theorem rank_lt {a b : Fin n} (h : a.val < b.val) : rank a < rank b := by
  exact Nat.cast_lt.mpr h

private theorem rank_injective : Function.Injective (rank (n := n)) := by
  intro a b h
  exact Fin.ext (Nat.cast_injective h)

private def pointAt (height : Fin n → ℝ) (i : Fin n) : ℝ × ℝ :=
  (rank i, height i)

private noncomputable def lineAt (height : Fin n → ℝ) (a b : Fin n) (x : ℝ) : ℝ :=
  height a + (x - rank a) * ((height b - height a) / (rank b - rank a))

private theorem line_left (y : Fin n → ℝ) (a b : Fin n) :
    lineAt y a b (rank a) = y a := by simp [lineAt]

private theorem line_right (y : Fin n → ℝ) {a b : Fin n} (h : a.val < b.val) :
    lineAt y a b (rank b) = y b := by
  unfold lineAt
  rw [mul_comm (rank b - rank a), div_mul_cancel₀ _ (sub_ne_zero.mpr (rank_lt h).ne')]
  ring

private theorem line_interp (y : Fin n → ℝ) (a b : Fin n) (x z t : ℝ) :
    lineAt y a b ((1 - t) * x + t * z) =
      (1 - t) * lineAt y a b x + t * lineAt y a b z := by
  unfold lineAt
  ring

private theorem line_between (y : Fin n → ℝ) {a b : Fin n} (hab : a.val < b.val)
    {x : ℝ} (h₀ : rank a ≤ x) (h₁ : x ≤ rank b) :
    min (y a) (y b) ≤ lineAt y a b x ∧ lineAt y a b x ≤ max (y a) (y b) := by
  have hd := sub_pos.mpr (rank_lt hab)
  let t := (x - rank a) / (rank b - rank a)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₀) hd.le
  have ht₁ : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ht : t * (rank b - rank a) = x - rank a := div_mul_cancel₀ _ hd.ne'
  have hx : (1 - t) * rank a + t * rank b = x := by linear_combination ht
  rw [← hx, line_interp, line_left, line_right y hab]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr (min_le_left (y a) (y b))),
      mul_nonneg ht₀ (sub_nonneg.mpr (min_le_right (y a) (y b)))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr (le_max_left (y a) (y b))),
      mul_nonneg ht₀ (sub_nonneg.mpr (le_max_right (y a) (y b)))]

private theorem line_of_segment {y : Fin n → ℝ} {a b : Fin n} (hab : a.val < b.val)
    {p : ℝ × ℝ} (hp : p ∈ Segment (pointAt y a) (pointAt y b)) :
    rank a ≤ p.1 ∧ p.1 ≤ rank b ∧ p.2 = lineAt y a b p.1 := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := hp
  change p.1 = rank a + t * (rank b - rank a) at hx
  change p.2 = y a + t * (y b - y a) at hy
  have hab' := sub_pos.mpr (rank_lt hab)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have h : p.1 = (1 - t) * rank a + t * rank b := by linear_combination hx
  rw [h, line_interp, line_left, line_right y hab]
  linear_combination hy

private theorem endpoint_at {y : Fin n → ℝ} {a b : Fin n} (hab : a.val < b.val)
    {p : ℝ × ℝ} (hp : p ∈ Segment (pointAt y a) (pointAt y b)) :
    (p.1 = rank a → p = pointAt y a) ∧ (p.1 = rank b → p = pointAt y b) := by
  have h := (line_of_segment hab hp).2.2
  exact ⟨fun he => Prod.ext he (by rw [h, he, line_left]; rfl),
    fun he => Prod.ext he (by rw [h, he, line_right y hab]; rfl)⟩

-- If every strict interior vertex of an edge lies below its line, no enclosed edge
-- can meet it except at a common endpoint. Multiplication by -1 handles the other side.
private theorem enclosed_meeting {y : Fin n → ℝ} {a b c d : Fin n}
    (hab : a.val < b.val) (hcd : c.val < d.val) (hac : a.val ≤ c.val) (hdb : d.val ≤ b.val)
    (hne : a ≠ c ∨ b ≠ d) (s : ℝ)
    (hbelow : ∀ i : Fin n, a.val < i.val → i.val < b.val →
      s * y i < s * lineAt y a b (rank i))
    {p : ℝ × ℝ} (hp : p ∈ Segment (pointAt y a) (pointAt y b))
    (hq : p ∈ Segment (pointAt y c) (pointAt y d)) :
    (p = pointAt y a ∧ p = pointAt y c) ∨ (p = pointAt y b ∧ p = pointAt y d) := by
  have lim (i : Fin n) (hi₁ : a.val ≤ i.val) (hi₂ : i.val ≤ b.val) :
      0 ≤ s * (lineAt y a b (rank i) - y i) := by
    rcases lt_or_eq_of_le hi₁ with h | h
    · rcases lt_or_eq_of_le hi₂ with h' | h'
      · have := hbelow i h h'
        nlinarith only [this]
      · obtain rfl := Fin.ext h'
        simp [line_right y hab]
    · obtain rfl := Fin.ext h.symm
      simp [line_left]
  have hc := lim c hac (by omega)
  have hd := lim d (by omega) hdb
  have hq' := hq
  obtain ⟨t, ht₀, ht₁, hx, hy⟩ := hq'
  change p.1 = rank c + t * (rank d - rank c) at hx
  change p.2 = y c + t * (y d - y c) at hy
  have hxl : p.1 = (1 - t) * rank c + t * rank d := by
    rw [hx]
    ring
  have he := (line_of_segment hab hp).2.2
  rw [hxl, line_interp] at he
  have sum : (1 - t) * (s * (lineAt y a b (rank c) - y c)) +
      t * (s * (lineAt y a b (rank d) - y d)) = 0 := by
    linear_combination s * (hy - he)
  have cstrict (h : a ≠ c) : 0 < s * (lineAt y a b (rank c) - y c) := by
    have hn : a.val ≠ c.val := fun he => h (Fin.ext he)
    have := hbelow c (by omega) (by omega)
    nlinarith only [this]
  have dstrict (h : b ≠ d) : 0 < s * (lineAt y a b (rank d) - y d) := by
    have hn : b.val ≠ d.val := fun he => h (Fin.ext he)
    have := hbelow d (by omega) (by omega)
    nlinarith only [this]
  rcases hne with h | h
  · have hz : t = 1 := by
      by_contra ht
      have hh := mul_pos (sub_pos.mpr (lt_of_le_of_ne ht₁ ht)) (cstrict h)
      have hhd := mul_nonneg ht₀ hd
      linarith
    have hd' : b = d := by
      by_contra hd'
      rw [hz, sub_self, zero_mul, zero_add, one_mul] at sum
      exact (dstrict hd').ne' sum
    subst d
    right
    have hpx : p.1 = rank b := by rw [hx, hz]; ring
    exact ⟨(endpoint_at hab hp).2 hpx, (endpoint_at hcd hq).2 hpx⟩
  · have hz : t = 0 := by
      by_contra ht
      have hh := mul_pos (lt_of_le_of_ne ht₀ (Ne.symm ht)) (dstrict h)
      have hhc := mul_nonneg (sub_nonneg.mpr ht₁) hc
      linarith
    have hc' : a = c := by
      by_contra hc'
      rw [hz, sub_zero, one_mul, zero_mul, add_zero] at sum
      exact (cstrict hc').ne' sum
    subst c
    left
    have hpx : p.1 = rank a := by rw [hx, hz]; ring
    exact ⟨(endpoint_at hab hp).1 hpx, (endpoint_at hcd hq).1 hpx⟩

variable [NeZero n]

private def ChordsMatch (f : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k⦄, Chord (G := G) f i j → Chord (G := G) f i k → j = k

private def SideAssignment (f : Fin n ≃ V) (side : Fin n → Bool) : Prop :=
  (∀ ⦃i j⦄, Chord (G := G) f i j → side i = side j) ∧
  (∀ ⦃a b c d⦄, a.val < b.val → b.val < c.val → c.val < d.val →
    Chord (G := G) f a c → Chord (G := G) f b d → side a ≠ side b) ∧
  ∀ i, i.val = 0 ∨ i.val + 1 = n → side i = true

private def endOfOrder (i : Fin n) : Prop := i.val = 0 ∨ i.val + 1 = n

private noncomputable def pageHeight (f : Fin n ≃ V) (side : Fin n → Bool) (i : Fin n) : ℝ :=
  open Classical in
  if endOfOrder i then n
  else if h : ∃ j, Chord (G := G) f i j then
    if side i then |rank h.choose - rank i| else -|rank h.choose - rank i|
  else 0

private theorem pageHeight_chord {f : Fin n ≃ V} {side : Fin n → Bool} {i j : Fin n}
    (hm : ChordsMatch (G := G) f) (h : Chord (G := G) f i j) (hi : ¬ endOfOrder i) :
    pageHeight (G := G) f side i =
      if side i then |rank j - rank i| else -|rank j - rank i| := by
  have he : ∃ j, Chord (G := G) f i j := ⟨j, h⟩
  rw [pageHeight, ite_eq_right hi, dite_eq_left he, hm he.choose_spec h]

omit [NeZero n] in
private theorem rank_gap_lt (i j : Fin n) : |rank i - rank j| < (n : ℝ) := by
  have nonneg (k : Fin n) : 0 ≤ rank k := Nat.cast_nonneg _
  have lt (k : Fin n) : rank k < (n : ℝ) := Nat.cast_lt.mpr k.isLt
  exact abs_lt.mpr ⟨by linarith [nonneg i, lt j], by linarith [nonneg j, lt i]⟩

private theorem pageHeight_lt {f : Fin n ≃ V} {side : Fin n → Bool} {i : Fin n}
    (hn : 3 ≤ n) (hi : ¬ endOfOrder i) : pageHeight (G := G) f side i < (n : ℝ) := by
  classical
  rw [pageHeight, ite_eq_right hi]
  split
  · rename_i h
    have hgap := rank_gap_lt h.choose i
    have hnonneg : 0 ≤ |rank h.choose - rank i| := abs_nonneg _
    split <;> linarith
  · exact_mod_cast (show 0 < n by omega)

private theorem chord_endpoint_height {f : Fin n ≃ V} {side : Fin n → Bool} {i j : Fin n}
    (hm : ChordsMatch (G := G) f) (hs : SideAssignment (G := G) f side)
    (h : Chord (G := G) f i j) :
    if side i then |rank j - rank i| ≤ pageHeight (G := G) f side i
    else pageHeight (G := G) f side i ≤ - |rank j - rank i| := by
  by_cases hi : endOfOrder i
  · rw [pageHeight, ite_eq_left hi, hs.2.2 i hi, ite_eq_left rfl]
    exact (rank_gap_lt j i).le
  · rw [pageHeight_chord hm h hi]
    split <;> simp_all

private theorem nested_chord {f : Fin n ≃ V} {side : Fin n → Bool} {a b i j : Fin n}
    (hm : ChordsMatch (G := G) f) (hs : SideAssignment (G := G) f side)
    (hab : Chord (G := G) f a b) (hij : Chord (G := G) f i j)
    (hai : a.val < i.val) (hib : i.val < b.val) (hside : side a = side i) :
    a.val < j.val ∧ j.val < b.val := by
  have hj := j.isLt
  have hja : j ≠ a := by
    rintro rfl
    have := hm hab (chord_symm hij)
    have := congrArg Fin.val this
    omega
  have hjb : j ≠ b := by
    rintro rfl
    have := hm (chord_symm hab) (chord_symm hij)
    have := congrArg Fin.val this
    omega
  have hl : ¬ j.val < a.val := fun h =>
    hs.2.1 h hai hib (chord_symm hij) hab ((hs.1 hij).symm.trans hside.symm)
  have hr : ¬ b.val < j.val := fun h =>
    hs.2.1 hai hib h hab hij hside
  have := fun h => hja (Fin.ext h)
  have := fun h => hjb (Fin.ext h)
  omega

private theorem page_inside {f : Fin n ≃ V} {side : Fin n → Bool} {a b i : Fin n}
    (hm : ChordsMatch (G := G) f) (hs : SideAssignment (G := G) f side)
    (h : Chord (G := G) f a b) (hai : a.val < i.val) (hib : i.val < b.val) :
    let y := pageHeight (G := G) f side
    if side a then y i < lineAt y a b (rank i) else lineAt y a b (rank i) < y i := by
  classical
  dsimp only
  let y := pageHeight (G := G) f side
  let span := rank b - rank a
  have hspan : 0 < span := sub_pos.mpr (rank_lt (hai.trans hib))
  have ha := chord_endpoint_height hm hs h
  have hb := chord_endpoint_height hm hs (chord_symm h)
  have hmin := line_between y (hai.trans hib) (rank_lt hai).le (rank_lt hib).le
  have hnp : ¬ endOfOrder i := by
    have := b.isLt
    unfold endOfOrder
    omega
  have lower : if side a then span ≤ lineAt y a b (rank i)
      else lineAt y a b (rank i) ≤ -span := by
    rw [← hs.1 h, abs_sub_comm (rank a) (rank b), abs_of_pos hspan] at hb
    rw [abs_of_pos hspan] at ha
    change (if side a then span ≤ y a else y a ≤ -span) at ha
    change (if side a then span ≤ y b else y b ≤ -span) at hb
    split_ifs at ha hb ⊢ with hbit
    · exact (le_min ha hb).trans hmin.1
    · exact hmin.2.trans (max_le ha hb)
  have ordinate : if side a then y i < span else -span < y i := by
    by_cases hi : ∃ j, Chord (G := G) f i j
    · obtain ⟨j, hj⟩ := hi
      change (if side a then pageHeight (G := G) f side i < span
        else -span < pageHeight (G := G) f side i)
      rw [pageHeight_chord hm hj hnp]
      by_cases he : side a = side i
      · obtain ⟨haj, hjb⟩ := nested_chord hm hs h hj hai hib he
        have hg : |rank j - rank i| < span := abs_lt.mpr ⟨
          by dsimp [span]; linarith only [rank_lt haj, rank_lt hib],
          by dsimp [span]; linarith only [rank_lt hai, rank_lt hjb]⟩
        rw [← he]
        split <;> linarith
      · cases ha' : side a <;> cases hi' : side i <;>
          simp_all <;> linarith [abs_nonneg (rank j - rank i)]
    · change (if side a then pageHeight (G := G) f side i < span
        else -span < pageHeight (G := G) f side i)
      rw [pageHeight, ite_eq_right hnp, dite_eq_right hi]
      split <;> linarith
  split_ifs at lower ordinate ⊢ with hb'
  · exact ordinate.trans_le lower
  · exact lower.trans_lt ordinate

private theorem ordered_edge_kind {f : Fin n ≃ V} (hn : 3 ≤ n) {a b : Fin n}
    (ha : a.val < b.val) (he : G.Adj (f a) (f b)) :
    a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val + 1 = n) ∨ Chord (G := G) f a b := by
  by_cases h : Chord (G := G) f a b
  · exact .inr (.inr h)
  · simp only [Chord, he, true_and, not_and_or, not_not] at h
    rcases h with h | h
    · rcases (next_iff hn).mp h with h | h
      · exact .inl h
      · omega
    · rcases (next_iff hn).mp h with h | h
      · omega
      · exact .inr (.inl ⟨h.2, h.1⟩)

private theorem drawing_from_pages {f : Fin n ≃ V} {side : Fin n → Bool}
    (hn : 3 ≤ n) (hm : ChordsMatch (G := G) f) (hs : SideAssignment (G := G) f side) :
    G.IsPlanar := by
  classical
  let y := pageHeight (G := G) f side
  let pt := pointAt y
  have hp : Function.Injective pt := fun _ _ h => rank_injective (congrArg Prod.fst h)
  have enclosed {a b c d : Fin n} (hab : a.val < b.val) (hcd : c.val < d.val)
      (hac : a.val ≤ c.val) (hdb : d.val ≤ b.val) (hne : a ≠ c ∨ b ≠ d)
      (he : G.Adj (f a) (f b)) {p : ℝ × ℝ}
      (hp : p ∈ Segment (pt a) (pt b)) (hq : p ∈ Segment (pt c) (pt d)) :
      (p = pt a ∨ p = pt b) ∧ (p = pt c ∨ p = pt d) := by
    have meet : (p = pt a ∧ p = pt c) ∨ (p = pt b ∧ p = pt d) := by
      rcases ordered_edge_kind hn hab he with h | h | h
      · have eq₁ : a = c := Fin.ext (by omega)
        have eq₂ : b = d := Fin.ext (by omega)
        exact (hne.elim (fun h => h eq₁) (fun h => h eq₂)).elim
      · apply enclosed_meeting hab hcd hac hdb hne 1 _ hp hq
        intro i h₁ h₂
        have ha : y a = n := by simp [y, pageHeight, endOfOrder, h.1]
        have hb : y b = n := by simp [y, pageHeight, endOfOrder, h.2]
        have hi : ¬endOfOrder i := by unfold endOfOrder; omega
        have hi' := pageHeight_lt (G := G) (f := f) (side := side) hn hi
        simpa [lineAt, ha, hb] using hi'
      · cases hside : side a
        · apply enclosed_meeting hab hcd hac hdb hne (-1) _ hp hq
          intro i hi hj
          simpa [hside, y] using page_inside hm hs h hi hj
        · apply enclosed_meeting hab hcd hac hdb hne 1 _ hp hq
          intro i hi hj
          simpa [hside, y] using page_inside hm hs h hi hj
    exact meet.elim (fun h => ⟨.inl h.1, .inl h.2⟩) (fun h => ⟨.inr h.1, .inr h.2⟩)
  have ordered {a b c d : Fin n} (hab : a.val < b.val) (hcd : c.val < d.val)
      (h₁ : G.Adj (f a) (f b)) (h₂ : G.Adj (f c) (f d))
      (hne : a ≠ c ∨ b ≠ d) {p : ℝ × ℝ}
      (hp : p ∈ Segment (pt a) (pt b)) (hq : p ∈ Segment (pt c) (pt d)) :
      (p = pt a ∨ p = pt b) ∧ (p = pt c ∨ p = pt d) := by
    wlog hac : a.val ≤ c.val generalizing a b c d
    · exact (this hcd hab h₂ h₁ (hne.imp Ne.symm Ne.symm) hq hp (by omega)).symm
    by_cases hdb : d.val ≤ b.val
    · exact enclosed hab hcd hac hdb hne h₁ hp hq
    by_cases hca : c.val ≤ a.val
    · exact (enclosed hcd hab hca (by omega) (hne.imp Ne.symm Ne.symm) h₂ hq hp).symm
    have hpx := line_of_segment hab hp
    have hqx := line_of_segment hcd hq
    by_cases hbc : b.val ≤ c.val
    · have heq : p.1 = rank b ∧ p.1 = rank c := by
        have hb : rank b ≤ rank c := Nat.cast_le.mpr hbc
        exact ⟨by linarith, by linarith⟩
      exact ⟨.inr ((endpoint_at hab hp).2 heq.1), .inl ((endpoint_at hcd hq).1 heq.2)⟩
    have ch₁ : Chord (G := G) f a b := by
      rcases ordered_edge_kind hn hab h₁ with h | h | h
      · omega
      · have := d.isLt
        omega
      · exact h
    have ch₂ : Chord (G := G) f c d := by
      rcases ordered_edge_kind hn hcd h₂ with h | h | h
      · omega
      · omega
      · exact h
    have diff := hs.2.1 (by omega) (by omega) (by omega) ch₁ ch₂
    have sign {u v : Fin n} (huv : Chord (G := G) f u v) (hu : u.val < v.val)
        (hz : p ∈ Segment (pt u) (pt v)) :
        if side u then 0 < p.2 else p.2 < 0 := by
      have ha := chord_endpoint_height hm hs huv
      have hb := chord_endpoint_height hm hs (chord_symm huv)
      rw [← hs.1 huv] at hb
      have dz := line_of_segment hu hz
      have hbnd := line_between y hu dz.1 dz.2.1
      have hne := abs_pos.mpr (sub_ne_zero.mpr (rank_lt hu).ne')
      rw [abs_sub_comm (rank u) (rank v)] at hb
      rw [dz.2.2]
      split_ifs at ha hb ⊢ with hpage
      · exact hne.trans_le ((le_min ha hb).trans hbnd.1)
      · exact (hbnd.2.trans (max_le ha hb)).trans_lt (neg_lt_zero.mpr hne)
    have s₁ := sign ch₁ hab hp
    have s₂ := sign ch₂ hcd hq
    cases ha : side a <;> cases hc : side c <;> simp_all <;> linarith
  refine .inr ⟨pt ∘ f.symm, hp.comp f.symm.injective,
    fun _ _ h => (hp.comp f.symm.injective).ne h.ne, ?_⟩
  intro u v w z huv hwz heq p hmem
  obtain ⟨a, rfl⟩ := f.surjective u
  obtain ⟨b, rfl⟩ := f.surjective v
  obtain ⟨c, rfl⟩ := f.surjective w
  obtain ⟨d, rfl⟩ := f.surjective z
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Set.mem_inter_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  have handling (a b c d : Fin n) (h₁ : G.Adj (f a) (f b)) (h₂ : G.Adj (f c) (f d))
      (hne : ({f a, f b} : Set V) ≠ {f c, f d})
      (hp : p ∈ Segment (pt a) (pt b)) (hq : p ∈ Segment (pt c) (pt d)) :
      (p = pt a ∨ p = pt b) ∧ (p = pt c ∨ p = pt d) := by
    wlog hab : a.val < b.val generalizing a b c d
    · have hlt : b.val < a.val := by
        have hne' : a.val ≠ b.val := fun h => h₁.ne (congrArg f (Fin.ext h))
        omega
      have hp : p ∈ Segment (pt b) (pt a) := by
        rcases hp with ⟨t, h0, h1, hx, hy⟩
        exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩
      exact (this b a c d h₁.symm h₂ (by simpa only [Set.pair_comm (f b) (f a)] using hne) hp hq
        hlt).imp Or.symm id
    rcases lt_or_gt_of_ne (fun h => h₂.ne (congrArg f (Fin.ext h))) with hcd | hdc
    · apply ordered hab hcd h₁ h₂ _ hp hq
      by_contra! h
      exact hne (by rw [h.1, h.2])
    · have hq : p ∈ Segment (pt d) (pt c) := by
        rcases hq with ⟨t, h0, h1, hx, hy⟩
        exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩
      apply And.imp id Or.symm (ordered hab hdc h₁ h₂.symm _ hp hq)
      by_contra! h
      exact hne (by rw [h.1, h.2, Set.pair_comm])
  exact handling a b c d huv hwz heq hmem.1 hmem.2

end StraightLine

section Pages

variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

private theorem chord_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {f : Fin n ≃ V}
    (hn : 3 ≤ n) (hf : Circuit (G := G) f) :
    ChordsMatch (G := G) f ↔ ∀ v, G.degree v ≤ 3 := by
  classical
  have pred_succ (i : Fin n) : i - 1 + 1 = i := sub_add_cancel _ _
  have next_ne_prev (i : Fin n) : f (i + 1) ≠ f (i - 1) := by
    intro h
    have he := f.injective h
    have he' : i + 1 + 1 = i := by rw [he, pred_succ]
    have := (next_iff hn).mp he'
    have := (next_iff hn).mp (rfl : i + 1 = i + 1)
    have := i.isLt
    omega
  have hnext (i : Fin n) :
      f (i + 1) ∈ G.neighborFinset (f i) :=
    (G.mem_neighborFinset _ _).mpr (hf i)
  have hprev (i : Fin n) :
      f (i - 1) ∈ G.neighborFinset (f i) := by
    have h := hf (i - 1)
    rw [pred_succ] at h
    exact (G.mem_neighborFinset _ _).mpr h.symm
  have extra {i j : Fin n} (h : Chord (G := G) f i j) :
      f j ≠ f (i + 1) ∧ f j ≠ f (i - 1) :=
    ⟨fun he => h.2.1 (f.injective he).symm,
      fun he => h.2.2 (by rw [f.injective he, pred_succ])⟩
  constructor
  · intro hm v
    obtain ⟨i, rfl⟩ := f.surjective v
    rw [← card_neighborFinset_eq_degree]
    have base (j : Fin n) (hh : G.Adj (f i) (f j)) :
        j = i + 1 ∨ j = i - 1 ∨ Chord (G := G) f i j := by
      by_cases h₁ : j = i + 1
      · exact .inl h₁
      by_cases h₂ : j + 1 = i
      · exact .inr (.inl (eq_sub_of_add_eq h₂))
      exact .inr (.inr ⟨hh, Ne.symm h₁, h₂⟩)
    by_cases hc : ∃ j, Chord (G := G) f i j
    · obtain ⟨j, hj⟩ := hc
      have few : G.neighborFinset (f i) ⊆ {f (i + 1), f (i - 1), f j} := by
        intro w hw
        obtain ⟨k, rfl⟩ := f.surjective w
        rcases base k ((G.mem_neighborFinset _ _).mp hw) with rfl | rfl | hk
        · simp
        · simp
        · simp [hm hk hj]
      exact (Finset.card_le_card few).trans (by
        simp [(extra hj).1.symm, (extra hj).2.symm, next_ne_prev i])
    · have few : G.neighborFinset (f i) ⊆ {f (i + 1), f (i - 1)} := by
        intro w hw
        obtain ⟨k, rfl⟩ := f.surjective w
        rcases base k ((G.mem_neighborFinset _ _).mp hw) with rfl | rfl | hk
        · simp
        · simp
        · exact (hc ⟨_, hk⟩).elim
      exact (Finset.card_le_card few).trans (by simp [next_ne_prev i])
  · intro hd i j k hj hk
    by_contra hn'
    have hset : ({f j, f k, f (i + 1), f (i - 1)} : Finset V) ⊆ G.neighborFinset (f i) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hj.1
      · exact (G.mem_neighborFinset _ _).mpr hk.1
      · exact hnext i
      · exact hprev i
    have hl := Finset.card_le_card hset
    have hcard :
        ({f j, f k, f (i + 1), f (i - 1)} : Finset V).card = 4 := by
      simp [f.injective.ne hn', (extra hj).1, (extra hj).2, (extra hk).1, (extra hk).2,
        next_ne_prev i]
    have hh := hd (f i)
    rw [hcard, card_neighborFinset_eq_degree] at hl
    omega

private theorem rotated_chord (f : Fin n ≃ V) (s : Fin n) (i j : Fin n) :
    Chord (G := G) (rotated f s) i j ↔ Chord (G := G) f (s + i) (s + j) := by
  simp [Chord, rotated, add_assoc]

private theorem equal_consecutive {T C : Fin n → Bool} (hn : 3 ≤ n)
    (hC : ∀ i, C i ≠ C (i + 1)) (hc : ∀ i, T i = true → ∃ j, T i = T j ∧ C i ≠ C j) :
    ∃ i, T i = T (i + 1) := by
  by_contra! hh
  have step (i : Fin n) : (T i = C i) ↔ (T (i + 1) = C (i + 1)) := by
    have ht := hh i
    have hc := hC i
    cases e₁ : T i <;> cases e₂ : T (i + 1) <;> cases e₃ : C i <;>
      cases e₄ : C (i + 1) <;> simp_all
  have constant : ∀ i : Fin n, (T 0 = C 0) ↔ (T i = C i) := by
    have go (k : ℕ) : (T 0 = C 0) ↔ (T (Fin.ofNat n k) = C (Fin.ofNat n k)) := by
      induction k with
      | zero => simp [Fin.ofNat]
      | succ k ih => exact ih.trans (by simpa only [ofNat_succ hn] using step (Fin.ofNat n k))
    intro i
    simpa only [show Fin.ofNat n i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] using go i.val
  have ⟨i, hi⟩ : ∃ i, T i = true := by
    cases h : T 0
    · exact ⟨0 + 1, by simpa [h] using hh 0⟩
    · exact ⟨0, h⟩
  obtain ⟨j, he, hne⟩ := hc i hi
  have hiff := (constant i).symm.trans (constant j)
  have hj := he.symm.trans hi
  rw [hi, hj] at hiff
  exact hne (Bool.eq_iff_iff.mpr ⟨fun h => (hiff.mp h.symm).symm,
    fun h => (hiff.mpr h.symm).symm⟩)

private theorem pages_of_planar [Finite V] {f : Fin n ≃ V} (hn : 3 ≤ n) (hf : Circuit (G := G) f)
    (hm : ChordsMatch (G := G) f) (hp : G.IsPlanar) (C : V → Bool)
    (hC : ∀ ⦃v w⦄, G.Adj v w → C v ≠ C w) :
    ∃ g : Fin n ≃ V, ∃ side : Fin n → Bool,
      Circuit (G := G) g ∧ ChordsMatch (G := G) g ∧ SideAssignment (G := G) g side := by
  classical
  let instNonempty : Nonempty V := ⟨f 0⟩
  obtain ⟨D⟩ := drawing_of_planar hp
  let T : Fin n → Bool := fun i =>
    if h : ∃ j, Chord (G := G) f i j then chordPage D f (f i) (f h.choose) else false
  have eq {i j : Fin n} (h : Chord (G := G) f i j) : T i = chordPage D f (f i) (f j) := by
    have hex : ∃ j, Chord (G := G) f i j := ⟨j, h⟩
    simp only [T, dite_eq_left hex, hm hex.choose_spec h]
  have paired {i j : Fin n} (h : Chord (G := G) f i j) : T i = T j := by
    rw [eq h, eq (chord_symm h), chordPage_symm D f h.1.ne]
  have active (i : Fin n) (h : T i = true) : ∃ j, T i = T j ∧ C (f i) ≠ C (f j) := by
    by_cases hr : ∃ j, Chord (G := G) f i j
    · obtain ⟨j, hj⟩ := hr
      exact ⟨j, paired hj, hC hj.1⟩
    · simp [T, hr] at h
  obtain ⟨k, hk⟩ := equal_consecutive (T := T) (C := C ∘ f) hn
    (fun i => hC (hf i)) active
  let s := k + 1
  let g := rotated f s
  let side : Fin n → Bool := fun i => T (s + i) == T s
  have pull {a b : Fin n} (h : Chord (G := G) g a b) :
      Chord (G := G) f (s + a) (s + b) := (rotated_chord f s a b).mp h
  refine ⟨g, side, rotated_circuit f s hf, ?_, ?_, ?_, ?_⟩
  · intro i j l h₁ h₂
    exact add_left_cancel (hm (pull h₁) (pull h₂))
  · intro i j h
    simp [side, paired (pull h)]
  · intro a b c d hab hbc hcd h₁ h₂ heq
    have he : T (s + a) = T (s + b) := by
      dsimp [side] at heq
      cases hr : T s <;> simpa [hr] using heq
    rw [eq (pull h₁), eq (pull h₂)] at he
    have hsep := interlaced_pages D hn g (rotated_circuit f s hf) ⟨hab, hbc, hcd⟩ h₁.1 h₂.1
    change chordPage D (rotated f s) (f (s + a)) (f (s + c)) ≠
      chordPage D (rotated f s) (f (s + b)) (f (s + d)) at hsep
    rw [rotated_page, rotated_page] at hsep
    exact hsep he
  · intro i hi
    rcases hi with h | h
    · obtain rfl : i = 0 := Fin.ext (by simpa using h)
      simp [side]
    · have hnext : i + 1 = 0 := (next_iff hn).mpr (.inr ⟨h, by simp⟩)
      have he : s + i = k := by
        change k + 1 + i = k
        rw [add_assoc, add_comm (1 : Fin n), hnext, add_zero]
      simpa [side, he, s] using hk

end Pages

section Verifier

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Record := ℕ × Bool × Bool
private abbrev Certificate := List Record
private abbrev Entry := Record × ℕ

private def forward (n a b : ℕ) : Prop := a + 1 = b ∨ a + 1 = n ∧ b = 0

private theorem forward_index {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    forward n a.val b.val ↔ a + 1 = b := (next_iff hn).symm

private def edgeListed (es : List (ℕ × ℕ)) (v w : ℕ) : Prop :=
  v ≠ w ∧ ∃ e ∈ es, (e.1 = v ∧ e.2 = w) ∨ (e.1 = w ∧ e.2 = v)

private def chordListed (n : ℕ) (es : List (ℕ × ℕ)) (a b : Entry) : Prop :=
  edgeListed es a.1.1 b.1.1 ∧ ¬forward n a.2 b.2 ∧ ¬forward n b.2 a.2

private def validEdges (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
  ∀ e ∈ es.zipIdx, ∀ d ∈ es.zipIdx, e.2 ≠ d.2 →
    ¬(e.1.1 = d.1.1 ∧ e.1.2 = d.1.2) ∧ ¬(e.1.1 = d.1.2 ∧ e.1.2 = d.1.1)

private def validCircuit (n : ℕ) (es : List (ℕ × ℕ)) (l : Certificate) : Prop :=
  let rows := l.zipIdx
  (∀ a ∈ rows, a.1.1 < n) ∧
  (∀ a ∈ rows, ∀ b ∈ rows, a.1.1 = b.1.1 → a.2 = b.2) ∧
  (∀ a ∈ rows, ∀ b ∈ rows, forward n a.2 b.2 → edgeListed es a.1.1 b.1.1) ∧
  (∀ a ∈ rows, ∀ b ∈ rows, edgeListed es a.1.1 b.1.1 → a.1.2.1 ≠ b.1.2.1) ∧
  (∀ a ∈ rows, ∀ b ∈ rows, ∀ c ∈ rows,
    chordListed n es a b → chordListed n es a c → b.2 = c.2) ∧
  (∀ a ∈ rows, ∀ b ∈ rows, chordListed n es a b → a.1.2.2 = b.1.2.2) ∧
  (∀ a ∈ rows, ∀ b ∈ rows, ∀ c ∈ rows, ∀ d ∈ rows,
    a.2 < b.2 → b.2 < c.2 → c.2 < d.2 →
    chordListed n es a c → chordListed n es b d → a.1.2.2 ≠ b.1.2.2) ∧
  (∀ a ∈ rows, (a.2 = 0 ∨ a.2 + 1 = n) → a.1.2.2 = true)

private def Accepts (i : HamiltonianCycleUndirectedInstance) (l : Certificate) : Prop :=
  ¬ i.1 < 3 ∧ l.length = i.1 ∧ validEdges i.1 i.2 ∧ validCircuit i.1 i.2 l

private abbrev PolyTest {A : Type} [BitstringEncoding A] (p : A → Prop) :=
  PolyRaw (fun a => @decide (p a) (Classical.propDecidable _))

private theorem polyTest_and {A : Type} [BitstringEncoding A] {p q : A → Prop}
    (hp : PolyTest p) (hq : PolyTest q) : PolyTest (fun a => p a ∧ q a) :=
  (PolyRaw.boolOp Bool.and hp hq).congr fun a => by
    rw [Bool.eq_iff_iff]; simp

private theorem polyTest_or {A : Type} [BitstringEncoding A] {p q : A → Prop}
    (hp : PolyTest p) (hq : PolyTest q) : PolyTest (fun a => p a ∨ q a) :=
  (PolyRaw.boolOp Bool.or hp hq).congr fun a => by
    rw [Bool.eq_iff_iff]; simp

private theorem polyTest_not {A : Type} [BitstringEncoding A] {p : A → Prop}
    (hp : PolyTest p) : PolyTest (fun a => ¬p a) :=
  (PolyRaw.boolOp (fun x _ => !x) hp (PolyRaw.const false)).congr fun a => by
    rw [Bool.eq_iff_iff]; simp

private theorem polyTest_imp {A : Type} [BitstringEncoding A] {p q : A → Prop}
    (hp : PolyTest p) (hq : PolyTest q) : PolyTest (fun a => p a → q a) := by
  apply (polyTest_or (polyTest_not hp) hq).congr
  intro a
  rw [Bool.eq_iff_iff]
  simp [imp_iff_not_or]

private theorem polyTest_eq {A : Type} [BitstringEncoding A] {f g : A → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyTest (fun a => f a = g a) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem polyTest_lt {A : Type} [BitstringEncoding A] {f g : A → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyTest (fun a => f a < g a) :=
  ((hf.pair hg).comp PolyRaw.natLt).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem polyTest_bool {A : Type} [BitstringEncoding A] {f g : A → Bool}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyTest (fun a => f a = g a) :=
  (PolyRaw.boolOp (· == ·) hf hg).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem polyAllBools : PolyRaw (fun l : List Bool => l.all id) := by
  have step : PolyRaw (fun p : Bool × Bool => p.1 && p.2) :=
    PolyRaw.boolOp Bool.and PolyRaw.fst PolyRaw.snd
  have fold := PolyRaw.foldl step (Polynomial.C 1) (by
    intro c l
    simp [PolyRaw.encode_bool])
  apply ((PolyRaw.pair (PolyRaw.const true) PolyRaw.id).comp fold).congr
  intro l
  suffices h : ∀ b, l.foldl Bool.and b = (b && l.all id) by simpa using h true
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Bool.and_assoc]

private theorem polyTest_all {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {l : A → List B} {q : A → B → Prop} (hl : PolyRaw l)
    (hq : PolyTest (fun p : A × B => q p.1 p.2)) :
    PolyTest (fun a => ∀ b ∈ l a, q a b) := by
  apply ((PolyRaw.listMap (f := fun a b => @decide (q a b) (Classical.propDecidable _))
    hl hq).comp polyAllBools).congr
  intro a
  rw [Bool.eq_iff_iff]
  simp [List.all_eq_true]

private theorem polyTest_exists {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {l : A → List B} {q : A → B → Prop} (hl : PolyRaw l)
    (hq : PolyTest (fun p : A × B => q p.1 p.2)) :
    PolyTest (fun a => ∃ b ∈ l a, q a b) := by
  apply (polyTest_not (polyTest_all (q := fun a b => ¬q a b) hl (polyTest_not hq))).congr
  intro a
  rw [Bool.eq_iff_iff]; simp

private theorem rawFirst {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B × C} (h : PolyRaw f) : PolyRaw (fun a => (f a).1) :=
  h.comp PolyRaw.fst

private theorem rawSecond {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B × C} (h : PolyRaw f) : PolyRaw (fun a => (f a).2) :=
  h.comp PolyRaw.snd

private theorem rawLength {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : A → List B} (h : PolyRaw f) : PolyRaw (fun a => (f a).length) :=
  h.comp PolyRaw.length

private theorem rawIndex {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : A → List B} (h : PolyRaw f) : PolyRaw (fun a => (f a).zipIdx) :=
  h.comp PolyRaw.zipIdx

private theorem rawSucc {A : Type} [BitstringEncoding A] {f : A → ℕ} (h : PolyRaw f) :
    PolyRaw (fun a => f a + 1) := h.comp PolyRaw.succ

-- A bounded quantifier extends the input by a new row. Earlier fields remain accessible.
private theorem underRow {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B} (hf : PolyRaw f) :
    PolyRaw (fun p : A × C => f p.1) :=
  PolyRaw.fst.comp hf

section
variable {A : Type} [BitstringEncoding A] {n : A → ℕ} {es : A → List (ℕ × ℕ)}

private theorem polyForward {u v : A → ℕ} (hn : PolyRaw n) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyTest (fun p => forward (n p) (u p) (v p)) :=
  polyTest_or (polyTest_eq (rawSucc hu) hv)
    (polyTest_and (polyTest_eq (rawSucc hu) hn) (polyTest_eq hv (PolyRaw.const 0)))

private theorem polyEdge {u v : A → ℕ} (he : PolyRaw es) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyTest (fun p => edgeListed (es p) (u p) (v p)) := by
  unfold edgeListed
  refine polyTest_and (polyTest_not (polyTest_eq hu hv)) ?_
  refine polyTest_exists he ?_
  have hx : PolyRaw (fun p : A × (ℕ × ℕ) => p.2.1) := rawFirst PolyRaw.snd
  have hy : PolyRaw (fun p : A × (ℕ × ℕ) => p.2.2) := rawSecond PolyRaw.snd
  exact polyTest_or
    (polyTest_and (polyTest_eq hx (underRow hu)) (polyTest_eq hy (underRow hv)))
    (polyTest_and (polyTest_eq hx (underRow hv)) (polyTest_eq hy (underRow hu)))

private theorem polyChord {a b : A → Entry} (hn : PolyRaw n) (he : PolyRaw es)
    (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyTest (fun p => chordListed (n p) (es p) (a p) (b p)) :=
  polyTest_and (polyEdge he (rawFirst (rawFirst ha)) (rawFirst (rawFirst hb)))
    (polyTest_and (polyTest_not (polyForward hn (rawSecond ha) (rawSecond hb)))
      (polyTest_not (polyForward hn (rawSecond hb) (rawSecond ha))))

private theorem polyEdges (hn : PolyRaw n) (he : PolyRaw es) :
    PolyTest (fun p => validEdges (n p) (es p)) := by
  unfold validEdges
  refine polyTest_and ?_ ?_
  · refine polyTest_all he ?_
    have hx : PolyRaw (fun p : A × (ℕ × ℕ) => p.2.1) := rawFirst PolyRaw.snd
    have hy : PolyRaw (fun p : A × (ℕ × ℕ) => p.2.2) := rawSecond PolyRaw.snd
    exact polyTest_and (polyTest_lt hx (underRow hn))
      (polyTest_and (polyTest_lt hy (underRow hn)) (polyTest_not (polyTest_eq hx hy)))
  · refine polyTest_all (rawIndex he) ?_
    refine polyTest_all (underRow (rawIndex he)) ?_
    let E := (ℕ × ℕ) × ℕ
    have ha : PolyRaw (fun p : (A × E) × E => p.1.2) := underRow PolyRaw.snd
    have hb : PolyRaw (fun p : (A × E) × E => p.2) := PolyRaw.snd
    have ax := rawFirst (rawFirst ha)
    have ay := rawSecond (rawFirst ha)
    have bx := rawFirst (rawFirst hb)
    have by' := rawSecond (rawFirst hb)
    exact polyTest_imp (polyTest_not (polyTest_eq (rawSecond ha) (rawSecond hb)))
      (polyTest_and (polyTest_not (polyTest_and (polyTest_eq ax bx) (polyTest_eq ay by')))
        (polyTest_not (polyTest_and (polyTest_eq ax by') (polyTest_eq ay bx))))

private theorem rawSide {a : A → Entry} (ha : PolyRaw a) :
    PolyRaw (fun p => (a p).1.2.2) :=
  rawSecond (rawSecond (rawFirst ha))

set_option maxHeartbeats 1000000 in
-- The crossing test composes four bounded quantifiers with the two chord checks.
private theorem polyCircuit {l : A → Certificate} (hn : PolyRaw n) (he : PolyRaw es)
    (hl : PolyRaw l) : PolyTest (fun p => validCircuit (n p) (es p) (l p)) := by
  have rows := rawIndex hl
  have row : PolyRaw (fun p : A × Entry => p.2) := PolyRaw.snd
  have ha : PolyRaw (fun p : (A × Entry) × Entry => p.1.2) := underRow row
  have hb : PolyRaw (fun p : (A × Entry) × Entry => p.2) := PolyRaw.snd
  have hc : PolyRaw (fun p : ((A × Entry) × Entry) × Entry => p.2) := PolyRaw.snd
  have hd : PolyRaw (fun p : (((A × Entry) × Entry) × Entry) × Entry => p.2) := PolyRaw.snd
  have vertexA := rawFirst (rawFirst ha)
  have vertexB := rawFirst (rawFirst hb)
  have n₂ := underRow (C := Entry) (underRow (C := Entry) hn)
  have e₂ := underRow (C := Entry) (underRow (C := Entry) he)
  have n₃ := underRow (C := Entry) n₂
  have e₃ := underRow (C := Entry) e₂
  have adj := polyEdge e₂ vertexA vertexB
  have chord := polyChord n₂ e₂ ha hb
  unfold validCircuit
  dsimp only
  refine polyTest_and ?_ (polyTest_and ?_ (polyTest_and ?_ (polyTest_and ?_
    (polyTest_and ?_ (polyTest_and ?_ (polyTest_and ?_ ?_))))))
  all_goals refine polyTest_all rows ?_
  · exact polyTest_lt (rawFirst (rawFirst row)) (underRow hn)
  · refine polyTest_all (underRow rows) ?_
    exact polyTest_imp (polyTest_eq vertexA vertexB) (polyTest_eq (rawSecond ha) (rawSecond hb))
  · refine polyTest_all (underRow rows) ?_
    exact polyTest_imp (polyForward n₂ (rawSecond ha) (rawSecond hb)) adj
  · refine polyTest_all (underRow rows) ?_
    exact polyTest_imp adj (polyTest_not (polyTest_bool
      (rawFirst (rawSecond (rawFirst ha))) (rawFirst (rawSecond (rawFirst hb)))))
  · refine polyTest_all (underRow rows) ?_
    refine polyTest_all (underRow (underRow rows)) ?_
    exact polyTest_imp (polyChord n₃ e₃ (underRow ha) (underRow hb))
      (polyTest_imp (polyChord n₃ e₃ (underRow ha) hc)
        (polyTest_eq (underRow (rawSecond hb)) (rawSecond hc)))
  · refine polyTest_all (underRow rows) ?_
    exact polyTest_imp chord (polyTest_bool (rawSide ha) (rawSide hb))
  · refine polyTest_all (underRow rows) ?_
    refine polyTest_all (underRow (underRow rows)) ?_
    refine polyTest_all (underRow (underRow (underRow rows))) ?_
    have a := underRow (C := Entry) (underRow (C := Entry) ha)
    have b := underRow (C := Entry) (underRow (C := Entry) hb)
    have c := underRow (C := Entry) hc
    refine polyTest_imp (polyTest_lt (rawSecond a) (rawSecond b)) ?_
    refine polyTest_imp (polyTest_lt (rawSecond b) (rawSecond c)) ?_
    refine polyTest_imp (polyTest_lt (rawSecond c) (rawSecond hd)) ?_
    have n₄ := underRow (C := Entry) n₃
    have e₄ := underRow (C := Entry) e₃
    exact polyTest_imp (polyChord n₄ e₄ a c) (polyTest_imp (polyChord n₄ e₄ b hd)
      (polyTest_not (polyTest_bool (rawSide a) (rawSide b))))
  · exact polyTest_imp (polyTest_or (polyTest_eq (rawSecond row) (PolyRaw.const 0))
      (polyTest_eq (rawSucc (rawSecond row)) (underRow hn)))
      (polyTest_bool (rawSide row) (PolyRaw.const true))

end

private theorem polyAccepts : PolyTest (fun p : HamiltonianCycleUndirectedInstance × Certificate =>
    Accepts p.1 p.2) := by
  have hi : PolyRaw (fun p : HamiltonianCycleUndirectedInstance × Certificate => p.1) :=
    PolyRaw.fst
  have hn := rawFirst hi
  have he := rawSecond hi
  exact polyTest_and (polyTest_not (polyTest_lt hn (PolyRaw.const 3)))
    (polyTest_and (polyTest_eq (rawLength PolyRaw.snd) hn)
      (polyTest_and (polyEdges hn he) (polyCircuit hn he PolyRaw.snd)))

open Classical in
private noncomputable def verifier (q : List Bool × List Bool) : Bool :=
  match bitDecode (α := HamiltonianCycleUndirectedInstance × Certificate) (delimit q.1 ++ q.2) with
  | none => false
  | some (i, l) => decide (Accepts i l)

private theorem polyVerifier : IsPolyTime verifier := by
  classical
  have nC := polyCanonical_nat
  have bC := polyCanonical_bool
  have eC := polyCanonical_prod nC nC
  have iC := polyCanonical_prod nC (polyCanonical_list eC)
  have cC := polyCanonical_list (polyCanonical_prod nC (polyCanonical_prod bC bC))
  have nD := polyDecodable_nat
  have bD := polyDecodable_bool
  have eD := polyDecodable_prod nD nD
  have iD := polyDecodable_prod nD (polyDecodable_list eD)
  have cD := polyDecodable_list (polyDecodable_prod nD (polyDecodable_prod bD bD))
  have run := PolyRaw.decodeElim (polyCanonical_prod iC cC) (polyDecodable_prod iD cD)
    polyAccepts false
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have pack := polyPack (polyFirstFrame.comp unframe) (polyAfterFrame.comp unframe)
  refine polyEncoded (polyBit (pack.comp run)) ?_
  rintro ⟨x, w⟩
  change ((bitDecode (α := HamiltonianCycleUndirectedInstance × Certificate)
    (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))).elim
        false fun q => @decide (Accepts q.1 q.2) (Classical.propDecidable _)) :: [] =
    [verifier (x, w)]
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  cases hd : bitDecode (α := HamiltonianCycleUndirectedInstance × Certificate) (delimit x ++ w) with
  | none => simp [verifier, hd]
  | some q => obtain ⟨i, l⟩ := q; simp [verifier, hd]

private theorem verifier_iff (x w : List Bool) :
    verifier (x, w) = true ↔
      ∃ i l, bitDecode x = some i ∧ bitDecode w = some l ∧ Accepts i l := by
  unfold verifier
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq (delimit x ++ w),
    undelimit_delimit, Option.bind_some]
  cases hi : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
    cases hl : bitDecode (α := Certificate) w <;> simp

private theorem indexed_all {A : Type} {l : List A} {n : ℕ} (hn : l.length = n)
    {P : A × ℕ → Prop} :
    (∀ e ∈ l.zipIdx, P e) ↔ ∀ i : Fin n, P (l[i.val]'(hn.symm ▸ i.isLt), i.val) := by
  have mem (i : Fin n) : (l[i.val]'(hn.symm ▸ i.isLt), i.val) ∈ l.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    exact ⟨hn.symm ▸ i.isLt, rfl⟩
  refine ⟨fun h i => h _ (mem i), ?_⟩
  rintro h ⟨a, k⟩ hk
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hk
  dsimp only at hk
  obtain ⟨hk, rfl⟩ := hk
  exact h ⟨k, hn ▸ hk⟩

private theorem validEdges_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    validEdges n es ↔ es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ es := by
  simp only [validEdges, indexed_all rfl]
  constructor
  · rintro ⟨hb, hd⟩
    have hinj : Function.Injective es.get := by
      intro i j h
      by_contra h'
      have hne := fun h => h' (Fin.ext h)
      exact (hd i j hne).1 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    refine ⟨List.nodup_iff_injective_get.mpr hinj, ?_⟩
    intro e he
    obtain ⟨hu, hv, hn⟩ := hb e he
    refine ⟨hu, hv, hn, ?_⟩
    intro hr
    obtain ⟨i, hi, h₁⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, h₂⟩ := List.getElem_of_mem hr
    by_cases hij : i = j
    · subst j
      exact hn (congrArg Prod.fst (h₁.symm.trans h₂))
    · exact (hd ⟨i, hi⟩ ⟨j, hj⟩ hij).2 ⟨by rw [h₁, h₂], by rw [h₁, h₂]⟩
  · rintro ⟨hd, hb⟩
    refine ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1, (hb e he).2.2.1⟩, ?_⟩
    intro i j hij
    refine ⟨fun h => hij (congrArg Fin.val (hd.injective_get (Prod.ext h.1 h.2))), ?_⟩
    intro h
    have hh : (es[i.val].2, es[i.val].1) = es[j.val] := Prod.ext h.2 h.1
    exact (hb _ (List.getElem_mem i.isLt)).2.2.2 (hh ▸ List.getElem_mem j.isLt)

private theorem listed_adj {n : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n} :
    edgeListed es u.val v.val ↔ (Graph (n, es)).Adj u v := by
  change _ ↔ u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)
  simp only [edgeListed, ne_eq, ← Fin.val_inj]
  constructor
  · rintro ⟨hne, e, hm, h | h⟩
    · have he : e = (u.val, v.val) := Prod.ext h.1 h.2
      exact ⟨hne, .inl (he ▸ hm)⟩
    · have he : e = (v.val, u.val) := Prod.ext h.1 h.2
      exact ⟨hne, .inr (he ▸ hm)⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, _, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, _, h, .inr ⟨rfl, rfl⟩⟩

private def packed {n : ℕ} (f : Equiv.Perm (Fin n)) (color side : Fin n → Bool) : Certificate :=
  List.ofFn fun i => ((f i).val, color i, side i)

private theorem packed_len {n : ℕ} (f : Equiv.Perm (Fin n)) (color side : Fin n → Bool) :
    (packed f color side).length = n := by simp [packed]

private def indexed {n : ℕ} (f : Equiv.Perm (Fin n)) (color side : Fin n → Bool)
    (i : Fin n) : Entry := (((f i).val, color i, side i), i.val)

private theorem packed_indexed {n : ℕ} (f : Equiv.Perm (Fin n)) (color side : Fin n → Bool)
    {P : Entry → Prop} :
    (∀ e ∈ (packed f color side).zipIdx, P e) ↔ ∀ i : Fin n, P (indexed f color side i) := by
  rw [indexed_all (packed_len f color side)]
  simp only [indexed, packed, List.getElem_ofFn, Fin.eta]

private theorem circuit_packed_iff {n : ℕ} [NeZero n] {es : List (ℕ × ℕ)}
    (hn : 3 ≤ n) (f : Equiv.Perm (Fin n)) (color side : Fin n → Bool) :
    validCircuit n es (packed f color side) ↔
      Circuit (G := Graph (n, es)) f ∧
      (∀ a b, (Graph (n, es)).Adj (f a) (f b) → color a ≠ color b) ∧
      ChordsMatch (G := Graph (n, es)) f ∧ SideAssignment (G := Graph (n, es)) f side := by
  simp only [validCircuit, packed_indexed, chordListed, indexed, forward_index hn,
    listed_adj, Fin.val_inj]
  constructor
  · rintro ⟨_, _, hc, hb, hm, hside, hcross, hend⟩
    exact ⟨fun i => hc i (i + 1) rfl, hb, hm, hside, hcross, hend⟩
  · rintro ⟨hc, hb, hm, hside, hcross, hend⟩
    refine ⟨fun i => (f i).isLt, fun _ _ h => f.injective h, ?_, hb, hm, hside, hcross, hend⟩
    rintro i _ rfl
    exact hc i

private theorem unpack {n : ℕ} {es : List (ℕ × ℕ)} {l : Certificate} (hlen : l.length = n)
    (h : validCircuit n es l) :
    ∃ f : Equiv.Perm (Fin n), ∃ c s, l = packed f c s := by
  let r (i : Fin n) : Record := l[i.val]'(hlen.symm ▸ i.isLt)
  have h' := h
  simp only [validCircuit, indexed_all hlen] at h'
  let g (i : Fin n) : Fin n := ⟨(r i).1, h'.1 i⟩
  have inj : Function.Injective g := fun i j hg => Fin.ext (h'.2.1 i j (congrArg Fin.val hg))
  let f := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  refine ⟨f, fun i => (r i).2.1, fun i => (r i).2.2, ?_⟩
  apply List.ext_getElem
  · simp [packed, hlen]
  intro k hk hk'
  simp only [packed, List.getElem_ofFn]
  rfl

private theorem accepts_sound {i : HamiltonianCycleUndirectedInstance} {l : Certificate}
    (h : Accepts i l) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, hlen, he, ht⟩ := h
  change ¬ n < 3 at hn
  have hn' : 3 ≤ n := Nat.le_of_not_gt hn
  let instOrder : NeZero n := ⟨by omega⟩
  obtain ⟨f, color, side, rfl⟩ := unpack hlen ht
  obtain ⟨hc, hcolor, hm, hs⟩ := (circuit_packed_iff hn' f color side).mp ht
  have bip : (Graph (n, es)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if color (f.symm v) then 1 else 0) ?_⟩
    intro u v huv
    obtain ⟨a, rfl⟩ := f.surjective u
    obtain ⟨b, rfl⟩ := f.surjective v
    have hne := hcolor a b huv
    simp only [Equiv.symm_apply_apply]
    cases ha : color a <;> cases hb : color b <;> simp_all
  exact ⟨⟨⟨by omega, (validEdges_iff n es).mp he⟩, bip, drawing_from_pages hn' hm hs,
    (chord_degree hn' hc).mp hm⟩, hn', (hamiltonian_circuit hn').mpr ⟨f, hc⟩⟩

private theorem cycle_order_bound {n : ℕ} [NeZero n] {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {f : Equiv.Perm (Fin n)}
    (hc : Circuit (G := Graph (n, es)) f) : n ≤ 2 * es.length := by
  let endpoint (p : Fin es.length × Bool) : Fin n :=
    let e := es[p.1.val]
    have h := he e (List.getElem_mem p.1.isLt)
    if p.2 then ⟨e.1, h.1⟩ else ⟨e.2, h.2⟩
  have onto : Function.Surjective endpoint := by
    intro u
    obtain ⟨i, rfl⟩ := f.surjective u
    obtain ⟨_, e, hem, h | h⟩ := listed_adj.mpr (hc i)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hem
      exact ⟨(⟨k, hk⟩, true), Fin.ext h.1⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hem
      exact ⟨(⟨k, hk⟩, false), Fin.ext h.2⟩
  simpa [mul_comm] using Fintype.card_le_of_surjective endpoint onto

private theorem list_bound (l : Certificate) (m : ℕ)
    (h : ∀ p ∈ l, p.1.size ≤ m) : (bitEncode l).length ≤ l.length * (4 * m + 11) := by
  induction l with
  | nil => simp [PolyRaw.encode_nil]
  | cons p l ih =>
    obtain ⟨k, c, s⟩ := p
    have h₁ : k.size ≤ m := h (k, c, s) (by simp)
    have h₂ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [PolyRaw.encode_cons, PolyRaw.encode_pair, PolyRaw.encode_bool, length_delimit,
      List.length_append, List.length_cons, List.length_nil, BinaryNatEncoding.length_bitEncode,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem accepts_complete {x : List Bool} {i : HamiltonianCycleUndirectedInstance}
    (hx : bitDecode x = some i) (hi : WellFormed i) (hc : HamiltonianCycleUndirectedFeasible i) :
    ∃ l : Certificate, Accepts i l ∧
      (bitEncode l).length ≤
        (Polynomial.C 44 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval x.length := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨hw, hb, hp, hdegree⟩ := hi
  obtain ⟨hn, hh⟩ := hc
  change 3 ≤ n at hn
  let instOrder : NeZero n := ⟨by omega⟩
  obtain ⟨f, hf⟩ := (hamiltonian_circuit hn).mp hh
  obtain ⟨color⟩ := hb
  let C (v : Fin n) : Bool := decide ((color v).val = 1)
  have proper {u v : Fin n} (h : (Graph (n, es)).Adj u v) : C u ≠ C v := by
    have hne := color.valid h
    have hu := (color u).isLt
    have hv := (color v).isLt
    intro he
    have hc := Bool.eq_iff_iff.mp he
    simp only [C, decide_eq_true_eq] at hc
    exact hne (Fin.ext (by omega))
  obtain ⟨g, side, ht, hm, hs⟩ :=
    pages_of_planar hn hf ((chord_degree hn hf).mpr hdegree) hp C @proper
  let l := packed g (C ∘ g) side
  refine ⟨l, ⟨by omega, packed_len .., (validEdges_iff n es).mpr hw.2,
    (circuit_packed_iff hn g (C ∘ g) side).mpr
      ⟨ht, fun _ _ h => proper h, hm, hs⟩⟩, ?_⟩
  have count := cycle_order_bound (fun e he => ⟨(hw.2.2 e he).1, (hw.2.2 e he).2.1⟩) ht
  have nbound := count.trans (Nat.mul_le_mul_left 2 (decoded_snd_list_length_le hx))
  have hbnd := list_bound l n (by
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    apply Nat.size_le.mpr
    exact (g k).isLt.trans Nat.lt_two_pow_self)
  rw [packed_len] at hbnd
  have bound := hbnd.trans (Nat.mul_le_mul nbound (by omega : 4 * n + 11 ≤ 8 * x.length + 11))
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

end Verifier

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

/-- **HAMILTONIAN CIRCUIT ON PLANAR BIPARTITE GRAPHS OF MAXIMUM DEGREE 3 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitPlanarBipartiteSubcubic_mem_NP :
    hamiltonianCircuitPlanarBipartiteSubcubicDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 44 * (Polynomial.X + 1) ^ 2, verifier, polyVerifier, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitPlanarBipartiteSubcubicDec, hx, verifier_iff]
  | some i =>
    simp only [hamiltonianCircuitPlanarBipartiteSubcubicDec, hx, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨hw, hc⟩
      obtain ⟨l, hl, hb⟩ := accepts_complete hx hw hc
      exact ⟨bitEncode l, hb, (verifier_iff _ _).mpr ⟨i, l, hx, bitDecode_bitEncode _, hl⟩⟩
    · rintro ⟨w, _, hv⟩
      obtain ⟨i', l, hi', _, hl⟩ := (verifier_iff x w).mp hv
      obtain rfl := Option.some.inj (hx.symm.trans hi')
      exact accepts_sound hl

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarBipartiteSubcubic
