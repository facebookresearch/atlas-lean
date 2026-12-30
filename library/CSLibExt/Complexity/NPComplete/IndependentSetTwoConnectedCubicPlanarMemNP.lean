/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarDefs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Certificates for independent sets in 2-connected cubic planar graphs

The drawing certificate consists of two vertex orders. When the later end of an edge is
inserted, no earlier vertex strictly between its ends in horizontal order may still need an
edge to a later vertex. The verifier need not compute the coordinates of a drawing.

The first direction places vertices at exponentially increasing heights. A crossing
with a disjoint earlier edge would have to occur less than one horizontal unit from the
lower endpoint of the new edge, contradicting the order condition. No three vertices
are collinear, so incident edges meet only at their common end.

For the converse, start at a root and remove vertices from a drawing. Keep the remaining
neighbors of the removed region in a linear order. Ray parity rules out interleaving
chords, so some vertex in that order has no chord except to its immediate neighbors.
Removing this vertex splices its newly exposed neighbors into its place. Reversing the
removals gives the insertion order and places each vertex in a gap in the horizontal order.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar

open SimpleGraph FiveColor
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung
  (ori' ori'_swap segment_comm segment_share)

variable {V : Type} {G : SimpleGraph V}

private def Free (G : SimpleGraph V) (s : Finset V) (x h : V → ℕ) : Prop :=
  ∀ ⦃a b c d⦄, a ∈ s → b ∈ s → c ∈ s → d ∈ s → G.Adj a b → G.Adj c d →
    x a < x c → x c < x b → h c < max (h a) (h b) → h d ≤ max (h a) (h b)

private lemma segment_bounds {p a b : ℝ × ℝ} (h : p ∈ Segment a b) :
    min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧ min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  have bound (a b c : ℝ) (hc : c = a + t * (b - a)) : min a b ≤ c ∧ c ≤ max a b := by
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, max_eq_right hab]; constructor <;> nlinarith
    · rw [min_eq_right hab, max_eq_left hab]; constructor <;> nlinarith
  exact ⟨(bound _ _ _ hx).1, (bound _ _ _ hx).2, bound _ _ _ hy⟩

private lemma col_rot (a b c : ℝ × ℝ) : ori' a b c = ori' b c a := by unfold ori'; ring

section Heights

variable {x h : V → ℕ} {N : ℕ}

private noncomputable def pt (x h : V → ℕ) (N : ℕ) (a : V) : ℝ × ℝ :=
  (x a, (N + 2 : ℝ) ^ h a)

private lemma rise {a b : V} (hab : h a < h b) :
    (N + 1 : ℝ) * (pt x h N a).2 < (pt x h N b).2 := by
  unfold pt; dsimp
  calc
    _ < (N + 2 : ℝ) ^ (h a + 1) := by
      rw [pow_succ, mul_comm]; gcongr; linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hab

private lemma higher {a b : V} (hab : h a < h b) : (pt x h N a).2 < (pt x h N b).2 := by
  have h' := rise (x := x) (N := N) hab
  have ha : 0 < (pt x h N a).2 := by simp only [pt]; positivity
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) ha.le]

private lemma col_pos (hx : ∀ i, x i < N) {a b c : V} (hab : x a < x b)
    (hac : h a < h c) (hbc : h b < h c) : 0 < ori' (pt x h N a) (pt x h N b) (pt x h N c) := by
  let p := pt x h N
  have hle (a : V) : 0 ≤ (p a).1 ∧ (p a).1 < N ∧ 0 ≤ (p a).2 := by
    simp only [p, pt, Nat.cast_lt]; exact ⟨by positivity, hx _, by positivity⟩
  have hab' : (p a).1 + 1 ≤ (p b).1 := by
    change (x a : ℝ) + 1 ≤ x b
    exact_mod_cast hab
  have hg := higher (x := x) (N := N) hac
  have h₁ : (p c).2 - (p a).2 ≤ ((p b).1 - (p a).1) * ((p c).2 - (p a).2) :=
    le_mul_of_one_le_left (sub_nonneg.mpr hg.le) (by linarith)
  have h₂ : ((p c).1 - (p a).1) * ((p b).2 - (p a).2) ≤
      (N : ℝ) * max (p a).2 (p b).2 := by
    rcases le_total (p a).2 (p b).2 with e | e
    · rw [max_eq_right e]
      nlinarith [(hle a).1, (hle c).2.1, (hle a).2.2]
    · rw [max_eq_left e]
      have h₃ := mul_le_mul_of_nonneg_right (show (p a).1 - (p c).1 ≤ N by
        linarith [(hle a).2.1, (hle c).1]) (sub_nonneg.mpr e)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (hle b).2.2]
  have h₃ : (N + 1 : ℝ) * max (p a).2 (p b).2 < (p c).2 := by
    rcases le_total (p a).2 (p b).2 with e | e
    · rw [max_eq_right e]; exact rise hbc
    · rw [max_eq_left e]; exact rise hac
  change 0 < ((p b).1 - (p a).1) * ((p c).2 - (p a).2) -
    ((p b).2 - (p a).2) * ((p c).1 - (p a).1)
  linarith [le_max_left (p a).2 (p b).2]

private lemma noncol (hx : ∀ i, x i < N) (xi : Function.Injective x)
    (hi : Function.Injective h) {a b c : V} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    ori' (pt x h N a) (pt x h N b) (pt x h N c) ≠ 0 := by
  have aux {a b c : V} (ne : a ≠ b) (ha : h a < h c) (hb : h b < h c) :
      ori' (pt x h N a) (pt x h N b) (pt x h N c) ≠ 0 := by
    rcases lt_or_gt_of_ne (xi.ne ne) with hlt | hlt
    · exact (col_pos hx hlt ha hb).ne'
    · rw [ori'_swap]; exact neg_ne_zero.mpr (col_pos hx hlt hb ha).ne'
  rcases lt_or_gt_of_ne (hi.ne ab) with h₁ | h₁
  · rcases lt_or_gt_of_ne (hi.ne bc) with h₂ | h₂
    · exact aux ab (h₁.trans h₂) h₂
    · rw [col_rot, col_rot]; exact aux ca h₂ h₁
  · rcases lt_or_gt_of_ne (hi.ne ca) with h₂ | h₂
    · rw [col_rot]; exact aux bc h₁ h₂
    · exact aux ab h₂ (h₁.trans h₂)

-- At heights reached by an earlier edge, the new edge is less than one horizontal
-- unit from its lower end. Thus it can only cross an edge covering that end.
private lemma low_point (hx : ∀ i, x i < N) {c d : V} {z : ℝ × ℝ}
    (hz : z ∈ Segment (pt x h N c) (pt x h N d))
    (hy : (N + 1 : ℝ) * z.2 < (pt x h N d).2) :
    z.1 < (x c : ℝ) + 1 ∧ (x c : ℝ) < z.1 + 1 := by
  obtain ⟨t, ht, ht', hz₁, hz₂⟩ := hz
  have hc : 0 < (pt x h N c).2 := by simp only [pt]; positivity
  have hd : 0 < (pt x h N d).2 := by simp only [pt]; positivity
  have hty : t * (pt x h N d).2 ≤ z.2 := by nlinarith
  have htn : (N + 1 : ℝ) * t < 1 := by
    apply lt_of_mul_lt_mul_right _ hd.le
    rw [one_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hty (by positivity)).trans_lt hy
  have xc : (x c : ℝ) < N := by exact_mod_cast hx c
  have xd : (x d : ℝ) < N := by exact_mod_cast hx d
  change z.1 = (x c : ℝ) + t * (x d - (x c : ℝ)) at hz₁
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (x c), Nat.cast_nonneg (α := ℝ) (x d)]

private lemma not_meet [Fintype V] (hx : ∀ i, x i < N) (xi : Function.Injective x)
    (hi : Function.Injective h) (hf : Free G Finset.univ x h) {a b c d : V}
    (e : G.Adj a b) (f : G.Adj c d) (ca : c ≠ a) (cb : c ≠ b)
    (ha : h a < h d) (hb : h b < h d) (hc : h c < h d) {z : ℝ × ℝ}
    (hz : z ∈ Segment (pt x h N a) (pt x h N b))
    (hw : z ∈ Segment (pt x h N c) (pt x h N d)) : False := by
  let p := pt x h N
  obtain ⟨hl, hr, -, hu⟩ := segment_bounds hz
  have hcy : (p c).2 ≤ z.2 := (le_min le_rfl (higher hc).le).trans (segment_bounds hw).2.2.1
  have hlt : h c < max (h a) (h b) := by
    by_contra! he
    have fa := ((le_max_left _ _).trans he).lt_of_ne (hi.ne ca.symm)
    have fb := ((le_max_right _ _).trans he).lt_of_ne (hi.ne cb.symm)
    exact (max_lt (higher fa) (higher fb)).not_ge (hcy.trans hu)
  have hy : (N + 1 : ℝ) * z.2 < (p d).2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_lt (rise ha) (rise hb)
  obtain ⟨hz₁, hz₂⟩ := low_point hx hw hy
  have h₁ : min (x a) (x b) ≤ x c := by
    change min (x a : ℝ) (x b : ℝ) ≤ z.1 at hl
    have := hl.trans_lt hz₁
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  have h₂ : x c ≤ max (x a) (x b) := by
    change z.1 ≤ max (x a : ℝ) (x b : ℝ) at hr
    have := hz₂.trans_le (add_le_add_left hr 1)
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  have na := xi.ne ca
  have nb := xi.ne cb
  have bad := (max_lt ha hb).not_ge
  have mem := fun v : V => Finset.mem_univ v
  rcases le_total (x a) (x b) with he | he
  · exact bad (hf (mem a) (mem b) (mem c) (mem d) e f (by omega) (by omega) hlt)
  · rw [max_comm] at hlt bad
    exact bad (hf (mem b) (mem a) (mem c) (mem d) e.symm f (by omega) (by omega) hlt)

private lemma planar_of_free [Fintype V] (hx : ∀ i, x i < N) (xi : Function.Injective x)
    (hi : Function.Injective h) (hf : Free G Finset.univ x h) : G.IsPlanar := by
  let p := pt x h N
  have pi : Function.Injective p := by
    intro a b hab
    exact xi (Nat.cast_injective (R := ℝ) (congrArg Prod.fst hab))
  refine Or.inr ⟨p, pi, fun _ _ e => pi.ne e.ne, ?_⟩
  rintro a b c d e f ne z ⟨hz, hw⟩
  have common {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : b ≠ c)
      (hz : z ∈ Segment (p a) (p b)) (hw : z ∈ Segment (p a) (p c)) : z = p a :=
    segment_share _ _ _ (noncol hx xi hi ab.ne bc ac.ne.symm) ⟨hz, hw⟩
  have rev {u v : V} (hz : z ∈ Segment (p u) (p v)) : z ∈ Segment (p v) (p u) :=
    segment_comm (p u) (p v) ▸ hz
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases ca : c = a
  · subst c; have := common e f (by rintro rfl; exact ne rfl) hz hw; tauto
  by_cases cb : c = b
  · subst c
    have := common e.symm f (by rintro rfl; exact ne (Set.pair_comm ..)) (rev hz) hw
    tauto
  by_cases da : d = a
  · subst d
    have := common e f.symm (by rintro rfl; exact ne (Set.pair_comm ..)) hz (rev hw)
    tauto
  have ca : c ≠ a := ca
  have cb : c ≠ b := cb
  have da : d ≠ a := da
  by_cases db : d = b
  · subst d
    have := common e.symm f.symm ca.symm (rev hz) (rev hw)
    tauto
  have db : d ≠ b := db
  have no := @not_meet V G x h N _ hx xi hi hf
  have ac := hi.ne ca
  have bc := hi.ne cb
  have ad := hi.ne da
  have bd := hi.ne db
  have ab := hi.ne e.ne
  have cd := hi.ne f.ne
  exfalso
  by_cases ha : max (h a) (h b) < max (h c) (h d)
  · rcases lt_or_gt_of_ne cd with hl | hl
    · exact no e f ca cb (by omega) (by omega) hl hz hw
    · exact no e f.symm da db (by omega) (by omega) hl hz (rev hw)
  · rcases lt_or_gt_of_ne ab with hl | hl
    · exact no f e ca.symm da.symm (by omega) (by omega) hl hw hz
    · exact no f e.symm cb.symm db.symm (by omega) (by omega) hl hw (rev hz)

end Heights

/-! ### Parity along the frontier of a drawing

For an edge we record, modulo two, which vertices see it above them. The pairing below
adds the four ray tests to the parity of the interleaving of the two endpoint pairs.
It vanishes on disjoint edges; at a shared endpoint it compares the two directions there.
Adding ray vectors along a path cancels the contributions of its internal vertices.
-/

private abbrev Bit := ZMod 2

private noncomputable def flag (p : Prop) : Bit := by classical exact if p then 1 else 0

private lemma flag_zero {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag, h]
private lemma flag_one {p : Prop} (h : p) : flag p = 1 := by simp [flag, h]

variable (D : Drawing G)

private noncomputable def m (a b : V) : Bit := flag (D.x a < D.x b)

private noncomputable def ray (a b t : V) : Bit := (rayEdge D a b (D.x t) (D.y t) : Bit)

private noncomputable def pair (a b c d : V) (p q : V → Bit) : Bit :=
  p c + p d + q a + q b + m D a c + m D a d + m D b c + m D b d

private lemma m_rev {a b : V} (h : a ≠ b) : m D a b + m D b a = 1 := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with e | e <;>
    simp [m, flag, e, e.not_gt]

private lemma ray_rev {a b : V} (h : a ≠ b) : ray D a b = ray D b a := by
  funext t
  rw [ray, ray, rayEdge_rev D h.symm, Int.cast_neg, CharTwo.neg_eq]

private lemma ray_left (a b : V) : ray D a b a = 0 := by simp [ray, rayEdge, tick]

private lemma ray_mid {a b c : V} (h : D.x a < D.x b) (k : D.x b < D.x c) :
    ray D a c b = flag (D.y b < D.height a c (D.x b)) := by
  unfold ray rayEdge tick flag
  simp only [ite_eq_left h.le, ite_eq_right k.not_ge, sub_zero, mul_one]
  split <;> simp

private lemma ray_out {a b c : V} (h : D.x a < D.x b) (k : D.x b < D.x c) :
    ray D a b c = 0 ∧ ray D b c a = 0 := by
  simp [ray, rayEdge, tick, k.le, (h.trans k).le, h.not_ge, (h.trans k).not_ge]

private lemma cut_ray {a b c : V} (h : D.x a < D.x b) (ac : a ≠ c) (bc : b ≠ c)
    (hne : Span D a b (D.x c) → D.height a b (D.x c) ≠ D.y c) :
    (cut D a b (D.x a) (D.x b) c : Bit) = ray D a b c + m D a c + m D b c := by
  rcases lt_or_gt_of_ne (D.xinj.ne ac) with ha | ha
  · rcases lt_or_gt_of_ne (D.xinj.ne bc) with hb | hb
    · rw [(ray_out D h hb).1]
      simp [cut, tick, m, flag, hb.not_ge, ha, hb, CharTwo.add_self_eq_zero]
    · rw [ray_mid D ha hb]
      have hh := hne (by simp [Span, min_eq_left h.le, max_eq_right h.le, ha.le, hb.le])
      rcases lt_or_gt_of_ne hh with he | he <;>
        simp [cut, tick, m, flag, ha, hb.le, hb.not_gt, he, he.not_gt, CharTwo.add_self_eq_zero]
  · rw [(ray_out D ha h).2]
    simp [cut, tick, m, flag, ha.not_gt, (ha.trans h).not_gt]

private lemma pair_disjoint {a b c d : V} (e : G.Adj a b) (f : G.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    pair D a b c d (ray D a b) (ray D c d) = 0 := by
  suffices aux : ∀ {a b : V}, G.Adj a b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      D.x a < D.x b → pair D a b c d (ray D a b) (ray D c d) = 0 by
    rcases lt_or_gt_of_ne (D.xinj.ne e.ne) with h | h
    · exact aux e ac ad bc bd h
    · have he := aux e.symm bc bd ac ad h
      rw [ray_rev D e.ne]
      unfold pair at he ⊢; grind only
  intro a b e ac ad bc bd h
  have sep (z : ℝ) (hz : Span D a b z) (hk : Span D c d z) : D.height a b z ≠ D.height c d z := by
    intro eq
    obtain ⟨v, hv, hw, -⟩ := shared_of_equal D e f (by simp [Set.pair_eq_pair_iff, ac, ad]) hz hk eq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    grind only
  have hc := cut_ray D h ac bc fun hz => by
    simpa using sep _ hz ⟨min_le_left _ _, le_max_left _ _⟩
  have hd := cut_ray D h ad bd fun hz => by
    simpa [D.height_right f.ne] using sep _ hz ⟨min_le_right _ _, le_max_right _ _⟩
  have he := congrArg (Int.cast : ℤ → Bit) (edge_diff D (p := a) (q := b) f.ne h.le
    fun z hl hr => sep z ⟨(min_le_left _ _).trans hl, hr.trans (le_max_right _ _)⟩)
  rw [D.height_right e.ne, D.height_left, Int.cast_sub, Int.cast_sub, hc, hd] at he
  simp only [CharTwo.sub_eq_add] at he
  unfold pair ray at *
  grind only

private noncomputable def angle (a b : V) : Lex (Bool × ℝ) :=
  toLex (decide (D.x a < D.x b), D.slope a b)

private lemma pair_diag (a b : V) (p : V → Bit) (ab : a ≠ b) :
    pair D a b a b p p = 1 := by
  have := m_rev D ab
  have ha : m D a a = 0 := flag_zero (lt_irrefl _)
  have hb : m D b b = 0 := flag_zero (lt_irrefl _)
  unfold pair; grind only

private lemma pair_exchange {a b c : V} (p q : V → Bit) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : pair D a b a c p q + pair D a c a b q p = 1 := by
  have := m_rev D ab; have := m_rev D ac; have := m_rev D bc
  unfold pair; grind only

private lemma angle_ordered {a b c : V} (e : G.Adj a b) (f : G.Adj a c) (h : D.x b < D.x c) :
    angle D a b ≠ angle D a c ∧
      pair D a b a c (ray D a b) (ray D a c) = flag (angle D a b < angle D a c) := by
  have bc := ne_of_apply_ne D.x h.ne
  have hs : angle D a b ≠ angle D a c := by
    intro hEq
    have eq : D.slope a b = D.slope a c := congrArg (fun z => (ofLex z).2) hEq
    have hb : D.height a b (D.x c) = D.height a c (D.x c) := by simp [Drawing.height, eq]
    rcases lt_or_gt_of_ne (D.xinj.ne e.ne) with he | he
    · exact D.slope_ne e f he (he.trans h) bc eq
    rcases lt_or_gt_of_ne (D.xinj.ne f.ne) with hf | hf
    · simp [angle, he.not_gt, hf] at hEq
    · obtain ⟨v, hv, hw, hvx⟩ := shared_of_equal D e f (by simp [Set.pair_eq_pair_iff, bc, f.ne])
        ⟨(min_le_right _ _).trans h.le, hf.le.trans (le_max_left _ _)⟩
        ⟨min_le_right _ _, le_max_right _ _⟩ hb
      have eq' := D.xinj hvx
      simp [eq', f.ne.symm, bc.symm] at hv
  refine ⟨hs, ?_⟩
  unfold pair
  rw [ray_left, ray_left]
  rcases lt_or_gt_of_ne (D.xinj.ne e.ne) with he | he
  · have heq : D.y b < D.height a c (D.x b) ↔ D.slope a b < D.slope a c := by
      simpa [D.height_right e.ne] using D.height_lt_iff_slope (b := b) (c := c) he
    rw [(ray_out D he h).1, ray_mid D he h, heq]
    simp [m, flag, angle, Prod.Lex.toLex_lt_toLex, he, he.not_gt, he.trans h, h,
      add_assoc, CharTwo.add_self_eq_zero]
  rcases lt_or_gt_of_ne (D.xinj.ne f.ne) with hf | hf
  · rw [ray_rev D e.ne, (ray_out D he hf).1, (ray_out D he hf).2]
    simp [m, flag, angle, Prod.Lex.toLex_lt_toLex, he, he.not_gt, hf, h, CharTwo.add_self_eq_zero]
  · have heq : D.y c < D.height b a (D.x c) ↔ D.slope a b < D.slope a c := by
      rw [D.height_symm e.ne.symm, ← D.height_right f.ne]
      unfold Drawing.height
      rw [add_lt_add_iff_left]
      constructor
      · intro lt; by_contra! hge; nlinarith
      · intro lt; nlinarith
    rw [ray_rev D e.ne, ray_rev D f.ne, ray_mid D h hf, (ray_out D h hf).2, heq]
    simp [m, flag, angle, Prod.Lex.toLex_lt_toLex, he, he.not_gt, hf.not_gt, h,
      add_assoc, CharTwo.add_self_eq_zero]

private lemma flag_flip {A : Type} [LinearOrder A] {a b : A} (h : a ≠ b) :
    flag (a < b) + flag (b < a) = 1 := by
  rcases lt_or_gt_of_ne h with he | he <;> simp [flag, he, he.not_gt]

private lemma at_vertex {a b c : V} (e : G.Adj a b) (f : G.Adj a c) (bc : b ≠ c) :
    angle D a b ≠ angle D a c ∧
      pair D a b a c (ray D a b) (ray D a c) = flag (angle D a b < angle D a c) := by
  rcases lt_or_gt_of_ne (D.xinj.ne bc) with h | h
  · exact angle_ordered D e f h
  · obtain ⟨hne, h₁⟩ := angle_ordered D f e h
    have h₂ := pair_exchange D (ray D a b) (ray D a c) e.ne f.ne bc
    have h₃ := flag_flip hne
    exact ⟨hne.symm, by grind only⟩

open Finset

private noncomputable def rank {A : Type} [LinearOrder A] (s : Finset V) (g : V → A) (a : V) :=
  (s.filter fun b => g b < g a).card

private lemma rank_lt {A : Type} [LinearOrder A] {s : Finset V} {g : V → A} {a b : V}
    (ha : a ∈ s) (hab : g a < g b) : rank s g a < rank s g b := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ?_
  · intro c hc
    obtain ⟨hc, hl⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc, hl.trans hab⟩
  · exact ⟨a, mem_filter.mpr ⟨ha, hab⟩, by simp⟩

private def Exposed (G : SimpleGraph V) (s : Finset V) (v : V) : Prop :=
  v ∈ s ∧ ∃ u ∉ s, G.Adj v u

-- The vector P a represents a path from r to a through vertices already removed.
-- At the active endpoint the entering edge comes from parent a.
private structure Front (r : V) (s : Finset V) where
  out : r ∉ s
  P : V → V → Bit
  parent : V → V
  key : V → ℕ
  entry : ∀ ⦃a⦄, Exposed G s a → parent a ∉ s ∧ G.Adj a (parent a)
  unique : ∀ ⦃a b⦄, Exposed G s a → Exposed G s b → a ≠ b → key a ≠ key b
  order : ∀ ⦃a b⦄, Exposed G s a → Exposed G s b → a ≠ b →
    pair D r a r b (P a) (P b) = flag (key a < key b)
  clear : ∀ ⦃a b c⦄, Exposed G s a → b ∈ s → c ∈ s → G.Adj b c → a ≠ b → a ≠ c →
    pair D r a b c (P a) (ray D b c) = 0
  turn : ∀ ⦃a b⦄, Exposed G s a → b ∈ s → G.Adj a b →
    pair D r a a b (P a) (ray D a b) = flag (angle D a (parent a) < angle D a b)

private lemma rank_spec {A : Type} [LinearOrder A] {s : Finset V} {g : V → A} {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (ne : g a ≠ g b) :
    rank s g a ≠ rank s g b ∧ (rank s g a < rank s g b ↔ g a < g b) := by
  rcases lt_or_gt_of_ne ne with hl | hl
  · have := rank_lt ha hl
    exact ⟨this.ne, iff_of_true this hl⟩
  · have := rank_lt hb hl
    exact ⟨this.ne', iff_of_false this.not_gt hl.not_gt⟩

variable {D} {s : Finset V} {r v : V}

private lemma Front.no_cross (F : Front D r s) {a b c d : V}
    (ha : Exposed G s a) (hb : Exposed G s b) (hc : Exposed G s c) (hd : Exposed G s d)
    (e : G.Adj a c) (f : G.Adj b d) (ab : F.key a < F.key b) (bc : F.key b < F.key c)
    (cd : F.key c < F.key d) : False := by
  have ab' := ne_of_apply_ne F.key ab.ne
  have ad' := ne_of_apply_ne F.key (ab.trans (bc.trans cd)).ne
  have bc' := ne_of_apply_ne F.key bc.ne
  have cd' := ne_of_apply_ne F.key cd.ne
  have h₁ := F.order ha hb ab'
  have h₂ := F.order ha hd ad'
  have h₃ := F.order hc hb bc'.symm
  have h₄ := F.order hc hd cd'
  rw [flag_one ab] at h₁
  rw [flag_one (ab.trans (bc.trans cd))] at h₂
  rw [flag_zero bc.not_gt] at h₃
  rw [flag_one cd] at h₄
  have h₅ := F.clear ha hb.1 hd.1 f ab' ad'
  have h₆ := F.clear hc hb.1 hd.1 f bc'.symm cd'
  have h₇ := F.clear hb ha.1 hc.1 e ab'.symm bc'
  have h₈ := F.clear hd ha.1 hc.1 e ad'.symm cd'.symm
  have h₉ := pair_disjoint D e f ab' ad' bc'.symm cd'
  have := m_rev D ab'; have := m_rev D ad'; have := m_rev D bc'; have := m_rev D cd'
  unfold pair at *
  grind only

private def Good (F : Front D r s) (v : V) : Prop :=
  ∀ ⦃a b⦄, Exposed G s a → Exposed G s b → G.Adj v a →
    ¬(F.key v < F.key b ∧ F.key b < F.key a ∨ F.key a < F.key b ∧ F.key b < F.key v)

private lemma Front.ear (F : Front D r s) (h : ∃ v, Exposed G s v) :
    ∃ v, Exposed G s v ∧ Good F v := by
  classical
  by_cases hg : ∀ v, Exposed G s v → Good F v
  · obtain ⟨v, hv⟩ := h; exact ⟨v, hv, hg v hv⟩
  let I (a b c : V) := Exposed G s b ∧ F.key a < F.key b ∧ F.key b < F.key c
  let T := (s ×ˢ s).filter fun p => Exposed G s p.1 ∧ Exposed G s p.2 ∧
    G.Adj p.1 p.2 ∧ ∃ b, I p.1 b p.2
  have put {a c : V} (ha : Exposed G s a) (hc : Exposed G s c) (e : G.Adj a c)
      {b : V} (hi : I a b c) : (a, c) ∈ T :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha.1, hc.1⟩, ha, hc, e, b, hi⟩
  have hn : T.Nonempty := by
    simp only [Good, not_forall, not_not] at hg
    obtain ⟨v, hv, a, b, ha, hb, e, he⟩ := hg
    rcases he with he | he
    · exact ⟨_, put hv ha e (b := b) ⟨hb, he⟩⟩
    · exact ⟨_, put ha hv e.symm (b := b) ⟨hb, he⟩⟩
  obtain ⟨⟨a, c⟩, ht, hmin⟩ := exists_min_image T (fun p => F.key p.2 - F.key p.1) hn
  obtain ⟨-, ha, hc, e, b, hb, ab, bc⟩ := mem_filter.mp ht
  dsimp only at ha hc e ab bc hmin
  refine ⟨b, hb, ?_⟩
  intro d z hd hz f hd'
  rcases hd' with ⟨bz, zd⟩ | ⟨dz, zb⟩
  · by_cases cd : F.key c < F.key d
    · exact F.no_cross ha hb hc hd e f ab bc cd
    have hh := hmin (b, d) (put hb hd f (b := z) ⟨hz, bz, zd⟩)
    dsimp only at hh
    omega
  · by_cases da : F.key d < F.key a
    · exact F.no_cross hd ha hb hc f.symm e da ab bc
    have hh := hmin (d, b) (put hd hb f.symm (b := z) ⟨hz, dz, zb⟩)
    dsimp only at hh
    omega

-- Splice the neighbors first exposed at v into the gap left by v. Their order is
-- the angular order at v, cut just after the edge from its parent.
private noncomputable def rotated {A : Type} [LinearOrder A] (z a : A) :=
  toLex (decide (a < z), a)

private lemma rotated_flag {A : Type} [LinearOrder A] {z a b : A} (ha : z ≠ a) (hb : z ≠ b) :
    flag (rotated z a < rotated z b) = flag (a < b) + flag (z < a) + flag (z < b) := by
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with k | k
  · simp [rotated, Prod.Lex.toLex_lt_toLex, h.not_gt, k.not_gt, flag, h, k, add_assoc,
      CharTwo.add_self_eq_zero]
  · simp [rotated, Prod.Lex.toLex_lt_toLex, h.not_gt, k, flag, h, k.not_gt, (k.trans h).not_gt]
  · simp [rotated, Prod.Lex.toLex_lt_toLex, k.not_gt, h, flag, k, h.not_gt, h.trans k,
      CharTwo.add_self_eq_zero]
  · simp [rotated, Prod.Lex.toLex_lt_toLex, h, k, flag, h.not_gt, k.not_gt]

private lemma Front.join (F : Front D r s) (hv : Exposed G s v) {a b : V} (ha : a ∈ s)
    (hb : b ∈ s) (e : G.Adj v a) (f : G.Adj v b) (ab : a ≠ b) :
    pair D r a r b (F.P v + ray D v a) (F.P v + ray D v b) =
    flag (rotated (angle D v (F.parent v)) (angle D v a) <
      rotated (angle D v (F.parent v)) (angle D v b)) := by
  obtain ⟨hp, ep⟩ := F.entry hv
  rw [rotated_flag (at_vertex D ep e (by rintro eq; exact hp (eq.symm ▸ ha))).1
    (at_vertex D ep f (by rintro eq; exact hp (eq.symm ▸ hb))).1]
  have h₁ := F.turn hv ha e
  have h₂ := F.turn hv hb f
  have h₃ := pair_diag D r v (F.P v) (by rintro rfl; exact F.out hv.1)
  have h₄ := pair_exchange D (F.P v) (ray D v a) (a := v) (b := r) (c := a)
    (by rintro rfl; exact F.out hv.1) e.ne (by rintro rfl; exact F.out ha)
  have h₅ := (at_vertex D e f ab).2
  simp only [pair, Pi.add_apply] at h₁ h₂ h₃ h₄ h₅ ⊢
  grind only

section Removal

variable [DecidableEq V]

private lemma Exposed.keep {a : V} (ha : Exposed G s a) (ne : a ≠ v) :
    Exposed G (s.erase v) a := by
  obtain ⟨h, b, hb, e⟩ := ha
  exact ⟨mem_erase.mpr ⟨ne, h⟩, b, fun ht => hb (mem_of_mem_erase ht), e⟩

private lemma exposed_new {a : V} (ha : Exposed G (s.erase v) a) (h : ¬Exposed G s a) :
    G.Adj v a := by
  obtain ⟨ha, b, hb, e⟩ := ha
  by_cases hv : b = v
  · exact hv ▸ e.symm
  · exact (h ⟨mem_of_mem_erase ha, b, fun ht => hb (mem_erase.mpr ⟨hv, ht⟩), e⟩).elim

open Classical in
private noncomputable def primary (F : Front D r s) (v a : V) :=
  if Exposed G s a then F.key a else F.key v

private lemma Front.remove (F : Front D r s) (hv : Exposed G s v) :
    ∃ T : Front D r (s.erase v), ∀ ⦃a b⦄, Exposed G (s.erase v) a → Exposed G (s.erase v) b →
      primary F v a < primary F v b → T.key a < T.key b := by
  classical
  let t := s.erase v
  let w (a : V) := toLex (primary F v a, rotated (angle D v (F.parent v)) (angle D v a))
  let p (a : V) := if Exposed G s a then F.P a else F.P v + ray D v a
  let u (a : V) := if Exposed G s a then F.parent a else v
  have va {a : V} (h : a ∈ t) : v ≠ a := (mem_erase.mp h).1.symm
  have ra {a : V} (h : a ∈ t) : r ≠ a := fun e => F.out (e.symm ▸ mem_of_mem_erase h)
  have lt {a b : V} (h : primary F v a < primary F v b) : w a < w b :=
    Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  have unique {a b : V} (ha : Exposed G t a) (hb : Exposed G t b) (ne : a ≠ b) : w a ≠ w b := by
    intro eq
    have eq' : primary F v a = primary F v b := congrArg (fun z => (ofLex z).1) eq
    by_cases h : Exposed G s a <;> by_cases k : Exposed G s b <;>
      simp only [primary, h, k, ite_true, ite_false] at eq'
    · exact F.unique h k ne eq'
    · exact F.unique h hv (va ha.1).symm eq'
    · exact F.unique hv k (va hb.1) eq'
    · exact (at_vertex D (exposed_new ha h) (exposed_new hb k) ne).1
        (congrArg (fun z => (ofLex (ofLex z).2).2) eq)
  have stays {a b : V} (ha : Exposed G t a) (hb : Exposed G t b)
      (h : Exposed G s a) (k : ¬ Exposed G s b) :
      pair D r a r b (p a) (p b) = flag (w a < w b) := by
    have e := exposed_new hb k
    have ne : a ≠ b := by rintro rfl; contradiction
    have g := F.clear h hv.1 (mem_of_mem_erase hb.1) e (va ha.1).symm ne
    have o := F.order h hv (va ha.1).symm
    have nz := F.unique h hv (va ha.1).symm
    simp only [w, Prod.Lex.toLex_lt_toLex, primary, h, k, ite_true, ite_false, nz, false_and,
      or_false, p, Pi.add_apply, pair] at g o ⊢
    grind only
  refine ⟨⟨fun h => F.out (mem_of_mem_erase h), p, u, rank t w, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    by_cases h : Exposed G s a
    · simp only [u, h, ite_true]
      exact ⟨fun hm => (F.entry h).1 (mem_of_mem_erase hm), (F.entry h).2⟩
    · simp only [u, h, ite_false]
      exact ⟨notMem_erase _ _, (exposed_new ha h).symm⟩
  · intro a b ha hb ne
    exact (rank_spec ha.1 hb.1 (unique ha hb ne)).1
  · intro a b ha hb ne
    rw [(rank_spec ha.1 hb.1 (unique ha hb ne)).2]
    by_cases h : Exposed G s a <;> by_cases k : Exposed G s b
    · simpa only [w, p, Prod.Lex.toLex_lt_toLex, primary, h, k, ite_true, F.unique h k ne,
        false_and, or_false] using F.order h k ne
    · exact stays ha hb h k
    · have he := stays hb ha k h
      have hf := flag_flip (unique ha hb ne)
      have hg := pair_exchange D (p a) (p b) (ra ha.1) (ra hb.1) ne
      grind only
    · simpa only [w, p, Prod.Lex.toLex_lt_toLex, primary, h, k, ite_false, lt_self_iff_false,
        false_or, true_and] using F.join hv (mem_of_mem_erase ha.1) (mem_of_mem_erase hb.1)
          (exposed_new ha h) (exposed_new hb k) ne
  · intro a b c ha hb hc e ab ac
    by_cases h : Exposed G s a
    · simpa only [p, h, ite_true] using
        F.clear h (mem_of_mem_erase hb) (mem_of_mem_erase hc) e ab ac
    · have h₁ := F.clear hv (mem_of_mem_erase hb) (mem_of_mem_erase hc) e (va hb) (va hc)
      have h₂ := pair_disjoint D (exposed_new ha h) e (va hb) (va hc) ab ac
      simp only [p, h, ite_false, Pi.add_apply, pair] at h₁ h₂ ⊢
      grind only
  · intro a b ha hb e
    by_cases h : Exposed G s a
    · simpa only [p, u, h, ite_true] using F.turn h (mem_of_mem_erase hb) e
    · have h₁ := F.clear hv (mem_of_mem_erase ha.1) (mem_of_mem_erase hb) e (va ha.1) (va hb)
      have h₂ := (at_vertex D (exposed_new ha h).symm e (va hb)).2
      rw [ray_rev D (va ha.1).symm] at h₂
      simp only [p, u, h, ite_false, Pi.add_apply, pair] at h₁ h₂ ⊢
      grind only
  · intro a b ha _ h
    exact rank_lt ha.1 (lt h)

private lemma first_front [Fintype V] (D : Drawing G) (r : V) :
    Nonempty (Front D r (univ.erase r)) := by
  let t := (univ : Finset V).erase r
  have adj {a : V} (ha : Exposed G t a) : G.Adj a r := by
    obtain ⟨-, b, hb, e⟩ := ha
    have : b = r := by simpa [t] using hb
    exact this ▸ e
  refine ⟨⟨notMem_erase _ _, ray D r, fun _ => r, rank t (angle D r),
    fun _ ha => ⟨notMem_erase _ _, adj ha⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro a b ha hb ne
    exact (rank_spec ha.1 hb.1 (at_vertex D (adj ha).symm (adj hb).symm ne).1).1
  · intro a b ha hb ne
    obtain ⟨hn, he⟩ := at_vertex D (adj ha).symm (adj hb).symm ne
    rwa [(rank_spec ha.1 hb.1 hn).2]
  · intro a b c ha hb hc e ab ac
    exact pair_disjoint D (adj ha).symm e (mem_erase.mp hb).1.symm
      (mem_erase.mp hc).1.symm ab ac
  · intro a b ha hb e
    have hh := (at_vertex D (adj ha) e (mem_erase.mp hb).1.symm).2
    rw [ray_rev D (adj ha).ne] at hh
    unfold pair at hh ⊢
    grind only

-- A partial order certificate includes the restriction that every exposed vertex is
-- unobstructed by all edges inserted after it.
private structure Layout (G : SimpleGraph V) (s : Finset V) where
  x : V → ℕ
  h : V → ℕ
  xi : Set.InjOn x s
  hi : Set.InjOn h s
  bound : ∀ a ∈ s, h a < s.card
  clear : ∀ ⦃a b c d⦄, a ∈ s → b ∈ s → c ∈ s → G.Adj a b → G.Adj c d →
    x a < x c → x c < x b → h c < max (h a) (h b) → d ∈ s ∧ h d ≤ max (h a) (h b)

private lemma Layout.extend (L : Layout G (s.erase v)) (hv : v ∈ s) (k : ℕ)
    (safe : ∀ ⦃a b⦄, a ∈ s → G.Adj v a → Exposed G s b → b ≠ v →
      ¬(L.x a < L.x b ∧ L.x b < k ∨ k ≤ L.x b ∧ L.x b < L.x a)) :
    ∃ M : Layout G s, M.x v = 2 * k ∧ ∀ a ≠ v, M.x a = 2 * L.x a + 1 := by
  let x (a : V) := if a = v then 2 * k else 2 * L.x a + 1
  let h (a : V) := if a = v then (s.erase v).card else L.h a
  have vi : ∀ a ∈ s, a ≠ v → h a < h v := by
    intro a ha ne
    simpa [h, ne] using L.bound a (mem_erase.mpr ⟨ne, ha⟩)
  have all (a : V) (ha : a ∈ s) : h a ≤ h v := by
    by_cases ne : a = v
    · exact le_of_eq (congrArg h ne)
    · exact (vi a ha ne).le
  refine ⟨⟨x, h, ?_, ?_, ?_, ?_⟩, by simp [x], fun a ne => by simp [x, ne]⟩
  · intro a ha b hb eq
    by_cases av : a = v <;> by_cases bv : b = v <;>
      simp only [x, av, bv, ite_true, ite_false] at eq
    · exact av.trans bv.symm
    · omega
    · omega
    · exact L.xi (mem_erase.mpr ⟨av, ha⟩) (mem_erase.mpr ⟨bv, hb⟩) (by omega)
  · intro a ha b hb eq
    by_cases av : a = v
    · subst a; exact (by_contra fun bv => (vi b hb (Ne.symm bv)).ne eq.symm)
    by_cases bv : b = v
    · subst b; exact ((vi a ha av).ne eq).elim
    have eq' : L.h a = L.h b := by simpa [h, av, bv] using eq
    exact L.hi (mem_erase.mpr ⟨av, ha⟩) (mem_erase.mpr ⟨bv, hb⟩) eq'
  · intro a ha
    exact (all a ha).trans_lt (by simpa [h] using card_lt_card (erase_ssubset hv))
  · intro a b c d ha hb hc e f ac cb lt
    have cv : c ≠ v := by rintro rfl; exact lt.not_ge (max_le (all a ha) (all b hb))
    have newEdge (av : a = v ∨ b = v) : d ∈ s ∧ h d ≤ max (h a) (h b) := by
      have hd : d ∈ s := by
        by_contra hn
        have exp : Exposed G s c := ⟨hc, d, hn, f⟩
        rcases av with rfl | rfl
        · have bad := safe hb e exp cv
          simp [x, cv, e.ne.symm] at ac cb; omega
        · have bad := safe ha e.symm exp cv
          simp [x, cv, e.ne] at ac cb; omega
      refine ⟨hd, (all d hd).trans ?_⟩
      rcases av with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    by_cases av : a = v
    · exact newEdge (.inl av)
    by_cases bv : b = v
    · exact newEdge (.inr bv)
    simp [x, av, bv, cv] at ac cb
    simp only [h, ite_eq_right av, ite_eq_right bv, ite_eq_right cv] at lt
    obtain ⟨hd, he⟩ := L.clear (mem_erase.mpr ⟨av, ha⟩) (mem_erase.mpr ⟨bv, hb⟩)
      (mem_erase.mpr ⟨cv, hc⟩) e f (by omega) (by omega) lt
    exact ⟨mem_of_mem_erase hd, by simpa [h, av, bv, (mem_erase.mp hd).1] using he⟩

omit [DecidableEq V] in
private lemma Front.layout (conn : G.Connected) (F : Front D r s) :
    ∃ L : Layout G s, ∀ ⦃a b⦄, Exposed G s a → Exposed G s b → F.key a < F.key b →
      L.x a < L.x b := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  by_cases hs : s.Nonempty
  swap
  · have he := not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp⟩, by simp [Exposed]⟩
  have ex : ∃ a, Exposed G s a := by
    obtain ⟨a, ha, hmin⟩ := exists_min_image s (G.dist r) hs
    obtain ⟨b, e, he⟩ := exists_parent conn (s := r) (v := a) (by rintro rfl; exact F.out ha)
    exact ⟨a, ha, b, fun hb => by have := hmin b hb; omega, e⟩
  obtain ⟨v, hv, good⟩ := F.ear ex
  obtain ⟨T, ht⟩ := F.remove hv
  obtain ⟨L, hl⟩ := ih (s.erase v) (erase_ssubset hv.1) T
  let left := s.filter fun a => Exposed G s a ∧ F.key a < F.key v
  let k := left.sup fun a => L.x a + 1
  have before {a b : V} (ha : Exposed G s a) (hb : Exposed G s b) (av : a ≠ v) (bv : b ≠ v)
      (hab : F.key a < F.key b) : L.x a < L.x b := by
    apply hl (ha.keep av) (hb.keep bv)
    apply ht (ha.keep av) (hb.keep bv)
    simpa [primary, ha, hb]
  have position {a : V} (ha : Exposed G s a) (av : a ≠ v) : L.x a < k ↔ F.key a < F.key v := by
    constructor
    · intro h
      obtain ⟨b, hb, hab⟩ := Finset.lt_sup_iff.mp h
      obtain ⟨-, hb, bv⟩ := mem_filter.mp hb
      by_contra! rev
      have := before hb ha (ne_of_apply_ne _ bv.ne) av (bv.trans_le rev)
      omega
    · intro h
      exact le_sup (f := fun a => L.x a + 1) (mem_filter.mpr ⟨ha.1, ha, h⟩ : a ∈ left)
  have safe {a b : V} (ha : a ∈ s) (e : G.Adj v a) (hb : Exposed G s b) (bv : b ≠ v) :
      ¬(L.x a < L.x b ∧ L.x b < k ∨ k ≤ L.x b ∧ L.x b < L.x a) := by
    have exp : Exposed G (s.erase v) a :=
      ⟨mem_erase.mpr ⟨e.ne.symm, ha⟩, v, notMem_erase _ _, e.symm⟩
    have low (h : F.key b < primary F v a) : L.x b < L.x a := by
      apply hl (hb.keep bv) exp
      apply ht (hb.keep bv) exp
      simpa only [primary, hb, ite_true] using h
    have high (h : primary F v a < F.key b) : L.x a < L.x b := by
      apply hl exp (hb.keep bv)
      apply ht exp (hb.keep bv)
      simpa only [primary, hb, ite_true] using h
    have pos := position hb bv
    have ne := F.unique hb hv bv
    by_cases old : Exposed G s a
    · have g := good old hb e
      rw [show primary F v a = F.key a by simp [primary, old]] at low high
      by_cases ab : a = b
      · subst a; omega
      have n := F.unique old hb ab
      omega
    · rw [show primary F v a = F.key v by simp [primary, old]] at low high
      omega
  obtain ⟨M, mv, mo⟩ := L.extend hv.1 k @safe
  refine ⟨M, ?_⟩
  intro a b ha hb ab
  by_cases av : a = v
  · subst a
    have bv := ne_of_apply_ne F.key ab.ne'
    rw [mv, mo b bv]
    have := position hb bv
    omega
  by_cases bv : b = v
  · subst b
    rw [mv, mo a av]
    have := (position ha av).mpr ab
    omega
  rw [mo a av, mo b bv]
  have := before ha hb av bv ab
  omega

end Removal

private theorem orders_of_planar [Fintype V] (hc : G.Connected) (hp : G.IsPlanar) :
    ∃ x h : V → ℕ, Function.Injective x ∧ Function.Injective h ∧
      (∀ a, x a < Fintype.card V) ∧ (∀ a, h a < Fintype.card V) ∧ Free G univ x h := by
  classical
  let _ := hc.nonempty
  obtain ⟨r⟩ := hc.nonempty
  obtain ⟨D⟩ := drawing_of_planar hp
  obtain ⟨F⟩ := first_front D r
  obtain ⟨L, -⟩ := F.layout hc
  obtain ⟨M, -⟩ := L.extend (mem_univ r) 0 (by simp [Exposed])
  have spec (a b : V) (ne : a ≠ b) := rank_spec (mem_univ a) (mem_univ b)
    (M.xi.ne (mem_univ _) (mem_univ _) ne)
  refine ⟨rank univ M.x, M.h, fun a b he => by_contra fun ne => (spec a b ne).1 he,
    fun a b he => M.hi (mem_univ _) (mem_univ _) he, ?_, ?_, ?_⟩
  · intro a
    rw [← card_univ]
    exact card_lt_card (filter_ssubset.mpr ⟨a, mem_univ a, lt_irrefl _⟩)
  · intro a; simpa using M.bound a (mem_univ _)
  · intro a b c d ha hb hc _ e f ac cb hlt
    exact (M.clear ha hb hc e f ((spec a c (ne_of_apply_ne _ ac.ne)).2.mp ac)
      ((spec c b (ne_of_apply_ne _ cb.ne)).2.mp cb) hlt).2

/-! ### Checks on decoded lists

The first two lists record the horizontal and insertion orders, the third the chosen
vertices. The remaining lists certify connectivity by giving ranks descending to a root
for each deletion, including the empty deletion. All vertex loops use the length of the
first list, never an unchecked binary vertex count.
-/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Instance := IndependentSetTwoConnectedCubicPlanarInstance
private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := List ℕ
private abbrev Cert := Row × Row × Row × List Row
private abbrev Bits := List Bool

private def Edge (es : Edges) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es)

private def Legal (n : ℕ) (es : Edges) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

private def coord (l : Row) (i : ℕ) := l.getD i 0

private def Ordered (vs : Row) (n : ℕ) (x : Row) : Prop :=
  (∀ a ∈ vs, coord x a < n) ∧ ∀ a ∈ vs, ∀ b ∈ vs, coord x a = coord x b → a = b

private def Visible (vs : Row) (es : Edges) (x h : Row) : Prop :=
  ∀ a ∈ vs, ∀ b ∈ vs, ∀ c ∈ vs, ∀ d ∈ vs, Edge es a b → Edge es c d →
    coord x a < coord x c → coord x c < coord x b →
    coord h c < max (coord h a) (coord h b) → coord h d ≤ max (coord h a) (coord h b)

private def Chosen (es : Edges) (n k : ℕ) (l : Row) : Prop :=
  l.Nodup ∧ k ≤ l.length ∧ (∀ a ∈ l, a < n) ∧ ∀ a ∈ l, ∀ b ∈ l, ¬Edge es a b

private def Tree (vs : Row) (es : Edges) (d : ℕ) (l : Row) : Prop :=
  ∃ r ∈ vs, r ≠ d ∧ ∀ a ∈ vs, a ≠ d → a ≠ r →
    ∃ b ∈ vs, b ≠ d ∧ Edge es a b ∧ coord l b < coord l a

open Classical in
private noncomputable def neighbors (vs : Row) (es : Edges) (a : ℕ) : Row :=
  vs.filter fun b => decide (Edge es a b)

private def Checks (i : Instance) (w : Cert) : Prop :=
  let vs := List.range w.1.length
  let n := i.1
  let es := i.2.1
  w.1.length = n ∧ 2 < n ∧ 0 < i.2.2 ∧ i.2.2 ≤ n ∧ Legal n es ∧
    (∀ a ∈ vs, (neighbors vs es a).length = 3) ∧
    (∀ d ∈ n :: vs, ∃ l ∈ w.2.2.2, Tree vs es d l) ∧
    Chosen es n i.2.2 w.2.2.1 ∧ Ordered vs n w.1 ∧ Ordered vs n w.2.1 ∧
    Visible vs es w.1 w.2.1

variable {n k : ℕ} {es : Edges}

private lemma edge_iff {a b : Fin n} : Edge es a b ↔ (edgeGraph n es).Adj a b := by
  simp [Edge, edgeGraph, SimpleGraph.fromRel_adj, Fin.val_inj]

private lemma coord_ofFn (f : Fin n → ℕ) (a : Fin n) : coord (List.ofFn f) a = f a := by
  simp [coord, List.getD_eq_getElem?_getD, a.isLt]

private lemma ordered_iff (n : ℕ) (x : Row) : Ordered (List.range n) n x ↔
    (∀ a : Fin n, coord x a < n) ∧ Function.Injective (fun a : Fin n => coord x a) := by
  simp only [Ordered, List.mem_range, Function.Injective]
  constructor
  · exact fun ⟨h, g⟩ => ⟨fun a => h a a.isLt, fun a b e => Fin.ext (g a a.isLt b b.isLt e)⟩
  · exact fun ⟨h, g⟩ => ⟨fun a ha => h ⟨a, ha⟩, fun a ha b hb e =>
      congrArg Fin.val (@g ⟨a, ha⟩ ⟨b, hb⟩ e)⟩

private lemma visible_iff (n : ℕ) (es : Edges) (x h : Row) : Visible (List.range n) es x h ↔
    Free (edgeGraph n es) univ (fun a => coord x a) (fun a => coord h a) := by
  constructor
  · intro g a b c d _ _ _ _ e f
    exact g a (List.mem_range.mpr a.isLt) b (List.mem_range.mpr b.isLt)
      c (List.mem_range.mpr c.isLt) d (List.mem_range.mpr d.isLt) (edge_iff.mpr e) (edge_iff.mpr f)
  · intro g a ha b hb c hc d hd e f
    exact g (mem_univ (⟨a, List.mem_range.mp ha⟩ : Fin n)) (mem_univ ⟨b, List.mem_range.mp hb⟩)
      (mem_univ ⟨c, List.mem_range.mp hc⟩) (mem_univ ⟨d, List.mem_range.mp hd⟩)
      (edge_iff.mp e) (edge_iff.mp f)

open Classical in
private lemma cubic_iff (n : ℕ) (es : Edges) :
    (∀ a ∈ List.range n, (neighbors (List.range n) es a).length = 3) ↔
      (edgeGraph n es).IsRegularOfDegree 3 := by
  have eq (a : Fin n) : (neighbors (List.range n) es a).length = (edgeGraph n es).degree a := by
    rw [← card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup
      (show (neighbors (List.range n) es a).Nodup from List.nodup_range.filter _)]
    symm
    refine Finset.card_bij (fun b _ => b.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro b hb
      simp only [neighbors, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨b.isLt, edge_iff.mpr ((mem_neighborFinset _ _ _).mp hb)⟩
    · intro b hb
      simp only [neighbors, List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hb
      exact ⟨⟨b, hb.1⟩, (mem_neighborFinset _ _ _).mpr (edge_iff.mp hb.2), rfl⟩
  constructor
  · intro h v; exact (eq v).symm.trans (h v (List.mem_range.mpr v.isLt))
  · intro h a ha
    let v : Fin n := ⟨a, List.mem_range.mp ha⟩
    exact (eq v).trans (h v)

open Classical in
private lemma explicit_bound (reg : (edgeGraph n es).IsRegularOfDegree 3) : n ≤ 2 * es.length := by
  let ends := es.map Prod.fst ++ es.map Prod.snd
  have sub : range n ⊆ ends.toFinset := by
    intro a ha
    let v : Fin n := ⟨a, mem_range.mp ha⟩
    have pos : 0 < ((edgeGraph n es).neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree, reg v]; decide
    obtain ⟨w, hw⟩ := card_pos.mp pos
    have h := edge_iff.mpr ((mem_neighborFinset _ _ _).mp hw)
    rw [List.mem_toFinset, List.mem_append]
    rcases h.2 with h | h
    · exact .inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  simpa [ends, two_mul] using (card_le_card sub).trans (List.toFinset_card_le _)

private lemma chosen_sound {l : Row} (h : Chosen es n k l) :
    IndependentSetTwoConnectedCubicPlanarFeasible (n, es, k) := by
  obtain ⟨nd, hk, hr, he⟩ := h
  let s : Finset (Fin n) := univ.filter fun a => a.val ∈ l
  refine ⟨s, ?_, ?_⟩
  · have eq : s.image Fin.val = l.toFinset := by
      ext a
      simp only [mem_image, s, mem_filter, mem_univ, true_and, List.mem_toFinset]
      exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun ha => ⟨⟨a, hr a ha⟩, ha, rfl⟩⟩
    rw [← List.toFinset_card_of_nodup nd, ← eq] at hk
    exact hk.trans card_image_le
  · rw [isIndepSet_iff]
    exact fun a ha b hb _ e => he a (mem_filter.mp ha).2 b (mem_filter.mp hb).2 (edge_iff.mpr e)

private lemma chosen_complete (hf : IndependentSetTwoConnectedCubicPlanarFeasible (n, es, k)) :
    ∃ l, Chosen es n k l ∧ l.length ≤ n := by
  obtain ⟨s, hk, hi⟩ := hf
  change (edgeGraph n es).IsIndepSet _ at hi
  rw [isIndepSet_iff] at hi
  refine ⟨s.toList.map Fin.val, ⟨s.nodup_toList.map Fin.val_injective, by simpa using hk, ?_, ?_⟩,
    by simpa using s.card_le_univ⟩
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  · intro a ha b hb h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    have e : (edgeGraph n es).Adj v w := edge_iff.mp h
    exact hi (mem_toList.mp hv) (mem_toList.mp hw) e.ne e

private def domain (n d : ℕ) := {a : Fin n | a.val ≠ d}

private lemma tree_sound {d : ℕ} {l : Row} (h : Tree (List.range n) es d l) :
    ((edgeGraph n es).induce (domain n d)).Connected := by
  obtain ⟨r, hr, hd, hp⟩ := h
  let U := domain n d
  let g := (edgeGraph n es).induce U
  let root : U := ⟨⟨r, List.mem_range.mp hr⟩, hd⟩
  have reach (j : ℕ) : ∀ a : U, coord l a.val = j → g.Reachable root a := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro a he
      by_cases eq : a.val.val = r
      · have : a = root := Subtype.ext (Fin.ext eq)
        rw [this]
      obtain ⟨b, hb, hbd, e, lt⟩ := hp a.val (List.mem_range.mpr a.val.isLt) a.property eq
      let w : U := ⟨⟨b, List.mem_range.mp hb⟩, hbd⟩
      have adj : g.Adj a w := (edge_iff (a := a.val) (b := w.val)).mp e
      exact (ih _ (lt.trans_eq he) w rfl).trans adj.symm.reachable
  let _ : Nonempty U := ⟨root⟩
  exact ⟨fun a b => (reach _ a rfl).symm.trans (reach _ b rfl)⟩

private lemma tree_complete {d : ℕ} (hc : ((edgeGraph n es).induce (domain n d)).Connected) :
    ∃ l, Tree (List.range n) es d l ∧ l.length ≤ n ∧ ∀ a ∈ l, a < n := by
  classical
  let U := domain n d
  let g := (edgeGraph n es).induce U
  obtain ⟨r⟩ := hc.nonempty
  let f (a : Fin n) := if h : a ∈ U then g.dist r ⟨a, h⟩ else 0
  refine ⟨List.ofFn f, ⟨r.val.val, List.mem_range.mpr r.val.isLt, r.property, ?_⟩, by simp, ?_⟩
  · intro a ha hd ne
    let v : U := ⟨⟨a, List.mem_range.mp ha⟩, hd⟩
    have vr : v ≠ r := fun e => ne (congrArg (fun w : U => w.val.val) e)
    obtain ⟨w, e, he⟩ := exists_parent hc vr
    refine ⟨w.val, List.mem_range.mpr w.val.isLt, w.property, edge_iff.mpr
      (show (edgeGraph n es).Adj v.val w.val from e), ?_⟩
    change coord (List.ofFn f) w.val < coord (List.ofFn f) v.val
    rw [coord_ofFn, coord_ofFn]
    have hf (u : U) : f u.val = g.dist r u := by
      unfold f
      rw [dite_eq_left u.property]
    rw [hf w, hf v]
    exact (Nat.lt_succ_self _).trans_eq he
  · intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    dsimp only [f]
    split
    · rename_i hv
      obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist r ⟨v, hv⟩
      have hb : Fintype.card U ≤ n := by
        simpa using Fintype.card_le_of_injective (Subtype.val : U → Fin n) Subtype.val_injective
      exact he.symm.trans_lt (hp.length_lt.trans_le hb)
    · exact (Nat.zero_le _).trans_lt v.isLt

private lemma conn_sound {ts : List Row} (hn : 2 < n)
    (ht : ∀ d ∈ n :: List.range n, ∃ l ∈ ts, Tree (List.range n) es d l) :
    (edgeGraph n es).IsVertexConnected 2 := by
  refine ⟨by simpa, fun S hS => ?_⟩
  have del : ∃ d ∈ n :: List.range n, (↑S : Set (Fin n))ᶜ = domain n d := by
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h
    · rw [card_eq_zero.mp h]
      refine ⟨n, by simp, ?_⟩
      ext v; simp [domain, v.isLt.ne]
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h
      refine ⟨v, by simp [v.isLt], ?_⟩
      ext w; simp [domain, Fin.val_inj]
  obtain ⟨d, hd, eq⟩ := del
  obtain ⟨l, -, hl⟩ := ht d hd
  rw [eq]; exact tree_sound hl

private lemma conn_complete (h : (edgeGraph n es).IsVertexConnected 2) :
    ∃ ts : List Row, (∀ d ∈ n :: List.range n, ∃ l ∈ ts, Tree (List.range n) es d l) ∧
      ts.length = n + 1 ∧ ∀ l ∈ ts, l.length ≤ n ∧ ∀ a ∈ l, a < n := by
  classical
  have row (d : Fin (n + 1)) : ∃ l, Tree (List.range n) es d l ∧ l.length ≤ n ∧ ∀ a ∈ l, a < n := by
    apply tree_complete
    by_cases hd : d.val < n
    · let v : Fin n := ⟨d, hd⟩
      have eq : domain n d = (↑({v} : Finset (Fin n)) : Set (Fin n))ᶜ := by
        ext w; simp [domain, ← Fin.val_inj, v]
      rw [eq]; exact h.connected_compl_singleton (by decide) v
    · have eq : domain n d = Set.univ := by
        ext w; simp [domain, show w.val ≠ d.val by have := w.isLt; omega]
      rw [eq]; exact (edgeGraph n es).induceUnivIso.connected_iff.mpr (h.connected (by decide))
  choose t ht hb using row
  refine ⟨List.ofFn t, ?_, by simp, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.mem_range] at hd
    let j : Fin (n + 1) := ⟨d, by omega⟩
    exact ⟨t j, List.mem_ofFn.mpr ⟨j, rfl⟩, ht j⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact hb j

private def Yes (i : Instance) : Prop :=
  WellFormed i ∧ IndependentSetTwoConnectedCubicPlanarFeasible i

private lemma sound (i : Instance) (w : Cert) (h : Checks i w) : Yes i := by
  obtain ⟨n, es, k⟩ := i
  simp only [Checks] at h
  obtain ⟨hlen, hn, hk, hkn, he, hdeg, ht, hsel, hx, hh, hvis⟩ := h
  rw [hlen] at hdeg ht hx hh hvis
  obtain ⟨bx, ix⟩ := (ordered_iff n _).mp hx
  have ih := ((ordered_iff n _).mp hh).2
  exact ⟨⟨he, conn_sound hn ht, (cubic_iff n es).mp hdeg,
    planar_of_free bx ix ih ((visible_iff n es _ _).mp hvis), hk, hkn⟩, chosen_sound hsel⟩

private noncomputable def bound : Polynomial ℕ :=
  let m := 2 * Polynomial.X
  let b := m * (2 * m + 1)
  3 * (2 * b + 1) + (m + 1) * (2 * b + 1)

private lemma complete {s : Bits} {i : Instance} (hs : bitDecode s = some i) (h : Yes i) :
    ∃ w, Checks i w ∧ (bitEncode w).length ≤ bound.eval s.length := by
  classical
  obtain ⟨n, es, k⟩ := i
  obtain ⟨⟨he, hc, hr, hp, hk, hkn⟩, hf⟩ := h
  change (edgeGraph n es).IsVertexConnected 2 at hc
  change (edgeGraph n es).IsRegularOfDegree 3 at hr
  obtain ⟨x, y, ix, iy, bx, by', vis⟩ := orders_of_planar (hc.connected (by decide)) hp
  simp only [Fintype.card_fin] at bx by'
  obtain ⟨ts, ht, lt, bt⟩ := conn_complete hc
  obtain ⟨l, hl, bl⟩ := chosen_complete hf
  refine ⟨(List.ofFn x, List.ofFn y, l, ts), ?_, ?_⟩
  · simp only [Checks, List.length_ofFn]
    refine ⟨trivial, by simpa using hc.1, hk, hkn, he, (cubic_iff n es).mpr hr, ht, hl, ?_, ?_, ?_⟩
    · rw [ordered_iff]; simpa only [coord_ofFn] using And.intro bx ix
    · rw [ordered_iff]; simpa only [coord_ofFn] using And.intro by' iy
    · rw [visible_iff]; simpa only [coord_ofFn] using vis
  · let m := 2 * s.length
    let b := m * (2 * m + 1)
    have nm : n ≤ m := (explicit_bound hr).trans
      (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hs))
    have row {t : Row} (len : t.length ≤ n) (ht : ∀ a ∈ t, a < n) : (bitEncode t).length ≤ b :=
      bounded_nat_list_encode_length_le t m (len.trans nm) fun a ha => (ht a ha).trans_le nm
    have fn (f : Fin n → ℕ) (bf : ∀ a, f a < n) : (bitEncode (List.ofFn f)).length ≤ b := by
      apply row (by simp)
      intro a ha
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      exact bf v
    have xlen := fn x bx
    have ylen := fn y by'
    have llen := row bl hl.2.2.1
    have tlen := MinimumEquivalentDigraph.length_encode_list_le ts b fun t ht =>
      row (bt t ht).1 (bt t ht).2
    have tlen' := tlen.trans (Nat.mul_le_mul_right _ (show ts.length ≤ m + 1 by omega))
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, bound, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    change _ ≤ 3 * (2 * b + 1) + (m + 1) * (2 * b + 1)
    omega

/-! ### Polynomial time for bounded checks -/

section Poly

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

open Classical in
private def Test (p : A → Prop) : Prop := PolyRaw (fun a => decide (p a))

private lemma Test.congr {p q : A → Prop} (hp : Test p) (h : ∀ a, p a ↔ q a) : Test q := by
  rwa [show q = p from funext fun a => propext (h a).symm]

private lemma Test.and {p q : A → Prop} (hp : Test p) (hq : Test q) :
    Test (fun a => p a ∧ q a) := by
  unfold Test at *
  exact (PolyRaw.boolOp Bool.and hp hq).congr fun a => Bool.eq_iff_iff.mpr (by simp)

private lemma Test.or {p q : A → Prop} (hp : Test p) (hq : Test q) :
    Test (fun a => p a ∨ q a) := by
  unfold Test at *
  exact (PolyRaw.boolOp Bool.or hp hq).congr fun a => Bool.eq_iff_iff.mpr (by simp)

private lemma Test.not {p : A → Prop} (hp : Test p) : Test (fun a => ¬p a) := by
  unfold Test at *
  exact (PolyRaw.boolOp (fun b _ => !b) hp (PolyRaw.const true)).congr fun a =>
    Bool.eq_iff_iff.mpr (by simp)

private lemma Test.imp {p q : A → Prop} (hp : Test p) (hq : Test q) :
    Test (fun a => p a → q a) := (hp.not.or hq).congr fun _ => by tauto

private lemma fst {f : A → B × C} (hf : PolyRaw f) : PolyRaw (fun a => (f a).1) :=
  hf.comp PolyRaw.fst

private lemma snd {f : A → B × C} (hf : PolyRaw f) : PolyRaw (fun a => (f a).2) :=
  hf.comp PolyRaw.snd

private lemma liftRaw {f : A → B} (hf : PolyRaw f) : PolyRaw (fun z : A × C => f z.1) :=
  PolyRaw.fst.comp hf

private lemma testEq {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a = g a) := by
  unfold Test
  exact ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private lemma testLt {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a < g a) := by
  unfold Test
  exact ((hf.pair hg).comp PolyRaw.natLt).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private lemma testLe {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a ≤ g a) := (testLt hg hf).not.congr fun _ => not_lt

private lemma rawMax {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => max (f a) (g a)) := by
  refine (PolyRaw.ite ((hf.pair hg).comp PolyRaw.natLt) hg hf).congr ?_
  intro a; simp only [decide_eq_true_eq]; split <;> omega

private lemma rawCoord {l : A → Row} {i : A → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw (fun a => coord (l a) (i a)) := by
  have head : PolyRaw (fun l : Row => l.headD 0) := by
    refine ⟨fun s => if s.isEmpty then bitEncode (0 : ℕ) else firstFrame s,
      polyIte polyIsEmpty (Complexity.KeyTheorems.PHCollapse.polyConst _) polyFirstFrame, ?_⟩
    rintro (_ | ⟨a, l⟩)
    · rfl
    · have h : delimit (Computability.encodeNat a) ≠ [] := by
        intro e; simpa [length_delimit] using congrArg List.length e
      simp [PolyRaw.encode_cons, h]
  refine (((hl.pair hi).comp PolyRaw.dropTakeOne).comp head).congr fun a => ?_
  simp [coord, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
    List.getD_eq_getElem?_getD]

open Classical in
private lemma rawFilter {l : A → List B} {p : A → B → Prop} (hl : PolyRaw l)
    (hp : Test (fun z : A × B => p z.1 z.2)) :
    PolyRaw (fun a => (l a).filter fun b => decide (p a b)) := by
  unfold Test at hp
  refine (PolyRaw.listFlatMap (f := fun a b => if decide (p a b) then [b] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr ?_
  intro a
  induction l a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    split <;> simp

private lemma testAll {l : A → List B} {p : A → B → Prop} (hl : PolyRaw l)
    (hp : Test (fun z : A × B => p z.1 z.2)) : Test (fun a => ∀ b ∈ l a, p a b) := by
  have ht := (rawFilter (p := fun a b => ¬p a b) hl hp.not).comp PolyRaw.length
  refine (testEq ht (PolyRaw.const 0)).congr fun a => ?_
  simp [List.filter_eq_nil_iff]

private lemma testEx {l : A → List B} {p : A → B → Prop} (hl : PolyRaw l)
    (hp : Test (fun z : A × B => p z.1 z.2)) : Test (fun a => ∃ b ∈ l a, p a b) := by
  refine (testAll (p := fun a b => ¬p a b) hl hp.not).not.congr fun a => ?_
  simp

private lemma testNodup [BEq B] [LawfulBEq B] {l : A → List B} (hl : PolyRaw l)
    (he : ∀ {T : Type} [BitstringEncoding T] {f g : T → B}, PolyRaw f → PolyRaw g →
      Test (fun t => f t = g t)) : Test (fun a => (l a).Nodup) := by
  classical
  have h := rawFilter (p := fun z : A × B => fun b => b = z.2) (liftRaw hl)
    (he PolyRaw.snd (liftRaw PolyRaw.snd))
  refine (testAll (p := fun a b => ((l a).filter fun y => decide (y = b)).length = 1) hl
    (testEq (h.comp PolyRaw.length) (PolyRaw.const 1))).congr fun a => ?_
  rw [List.nodup_iff_count_eq_one]
  have eq (x y : B) : decide (x = y) = (x == y) := Bool.eq_iff_iff.mpr (by simp)
  simp only [eq, List.count_eq_length_filter]

private lemma testPair {f g : A → ℕ × ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a = g a) :=
  ((testEq (fst hf) (fst hg)).and (testEq (snd hf) (snd hg))).congr fun _ => Prod.ext_iff.symm

private lemma memEdge {l : A → Edges} {f g : A → ℕ} (hl : PolyRaw l)
    (hf : PolyRaw f) (hg : PolyRaw g) : Test (fun a => (f a, g a) ∈ l a) := by
  refine (testEx (p := fun a b => b = (f a, g a)) hl
    (testPair PolyRaw.snd (liftRaw (hf.pair hg)))).congr fun a => ?_
  simp

private lemma testEdge {l : A → Edges} {f g : A → ℕ} (hl : PolyRaw l)
    (hf : PolyRaw f) (hg : PolyRaw g) : Test (fun a => Edge (l a) (f a) (g a)) :=
  (testEq hf hg).not.and ((memEdge hl hf hg).or (memEdge hl hg hf))

private lemma testLegal {n : A → ℕ} {es : A → Edges} (hn : PolyRaw n) (he : PolyRaw es) :
    Test (fun a => Legal (n a) (es a)) := by
  unfold Legal
  refine (testNodup he @testPair).and (testAll he ?_)
  have e := PolyRaw.snd (α := A) (β := ℕ × ℕ)
  exact (testLt (fst e) (liftRaw hn)).and ((testLt (snd e) (liftRaw hn)).and
    ((testEq (fst e) (snd e)).not.and (memEdge (liftRaw he) (snd e) (fst e)).not))

private lemma testChosen {n k : A → ℕ} {es : A → Edges} {l : A → Row}
    (he : PolyRaw es) (hn : PolyRaw n) (hk : PolyRaw k) (hl : PolyRaw l) :
    Test (fun a => Chosen (es a) (n a) (k a) (l a)) := by
  unfold Chosen
  refine (testNodup hl @testEq).and ((testLe hk (hl.comp PolyRaw.length)).and (Test.and ?_ ?_))
  · refine testAll hl ?_
    exact testLt PolyRaw.snd (liftRaw hn)
  · refine testAll hl (testAll (liftRaw hl) ?_)
    exact (testEdge (liftRaw (liftRaw he)) (liftRaw PolyRaw.snd) PolyRaw.snd).not

private lemma testOrdered {n : A → ℕ} {vs x : A → Row}
    (hv : PolyRaw vs) (hn : PolyRaw n) (hx : PolyRaw x) :
    Test (fun a => Ordered (vs a) (n a) (x a)) := by
  unfold Ordered
  refine Test.and (testAll hv ?_) (testAll hv (testAll (liftRaw hv) ?_))
  · exact testLt (rawCoord (liftRaw hx) PolyRaw.snd) (liftRaw hn)
  · have h := liftRaw (C := ℕ) (liftRaw (C := ℕ) hx)
    exact (testEq (rawCoord h (liftRaw PolyRaw.snd)) (rawCoord h PolyRaw.snd)).imp
      (testEq (liftRaw PolyRaw.snd) PolyRaw.snd)

private lemma testTree {vs l : A → Row} {es : A → Edges} {d : A → ℕ}
    (hv : PolyRaw vs) (he : PolyRaw es) (hd : PolyRaw d) (hl : PolyRaw l) :
    Test (fun a => Tree (vs a) (es a) (d a) (l a)) := by
  unfold Tree
  refine testEx hv (Test.and ?_ (testAll (liftRaw hv) ?_))
  · exact (testEq PolyRaw.snd (liftRaw hd)).not
  · refine (testEq PolyRaw.snd (liftRaw (liftRaw hd))).not.imp
      ((testEq PolyRaw.snd (liftRaw PolyRaw.snd)).not.imp
        (testEx (liftRaw (liftRaw hv)) ?_))
    have h := liftRaw (C := ℕ) (liftRaw (C := ℕ) (liftRaw (C := ℕ) hl))
    exact (testEq PolyRaw.snd (liftRaw (liftRaw (liftRaw hd)))).not.and
      ((testEdge (liftRaw (liftRaw (liftRaw he))) (liftRaw PolyRaw.snd) PolyRaw.snd).and
        (testLt (rawCoord h PolyRaw.snd) (rawCoord h (liftRaw PolyRaw.snd))))

private lemma testVisible {vs x h : A → Row} {es : A → Edges}
    (hv : PolyRaw vs) (he : PolyRaw es) (hx : PolyRaw x) (hh : PolyRaw h) :
    Test (fun a => Visible (vs a) (es a) (x a) (h a)) := by
  unfold Visible
  refine testAll hv (testAll (liftRaw hv) (testAll (liftRaw (liftRaw hv))
    (testAll (liftRaw (liftRaw (liftRaw hv))) ?_)))
  let T := (((A × ℕ) × ℕ) × ℕ) × ℕ
  have h₁ : PolyRaw (fun t : T => t.1.1.1.2) := liftRaw (liftRaw (liftRaw PolyRaw.snd))
  have h₂ : PolyRaw (fun t : T => t.1.1.2) := liftRaw (liftRaw PolyRaw.snd)
  have h₃ : PolyRaw (fun t : T => t.1.2) := liftRaw PolyRaw.snd
  have h₄ : PolyRaw (fun t : T => t.2) := PolyRaw.snd
  have base : PolyRaw (fun t : T => t.1.1.1.1) := fst (fst (fst PolyRaw.fst))
  have ex := base.comp he
  have xx := base.comp hx
  have yy := base.comp hh
  have mx := rawMax (rawCoord yy h₁) (rawCoord yy h₂)
  exact (testEdge ex h₁ h₂).imp ((testEdge ex h₃ h₄).imp
    ((testLt (rawCoord xx h₁) (rawCoord xx h₃)).imp
      ((testLt (rawCoord xx h₃) (rawCoord xx h₂)).imp
        ((testLt (rawCoord yy h₃) mx).imp (testLe (rawCoord yy h₄) mx)))))

private lemma testChecks : Test (fun a : Instance × Cert => Checks a.1 a.2) := by
  have i := PolyRaw.fst (α := Instance) (β := Cert)
  have w := PolyRaw.snd (α := Instance) (β := Cert)
  have n := fst i
  have k := snd (snd i)
  have es := fst (snd i)
  have x := fst w
  have h := fst (snd w)
  have vs := x.comp PolyRaw.rangeLength
  have ts := snd (snd (snd w))
  unfold Checks
  refine (testEq (x.comp PolyRaw.length) n).and ((testLt (PolyRaw.const 2) n).and
    ((testLt (PolyRaw.const 0) k).and ((testLe k n).and ((testLegal n es).and
      (Test.and ?_ (Test.and ?_ ((testChosen es n k (fst (snd (snd w)))).and
        ((testOrdered vs n x).and ((testOrdered vs n h).and (testVisible vs es x h))))))))))
  · refine testAll vs ?_
    unfold neighbors
    refine testEq (PolyRaw.comp ?_ PolyRaw.length) (PolyRaw.const 3)
    refine rawFilter (liftRaw vs) ?_
    exact testEdge (liftRaw (liftRaw es)) (liftRaw PolyRaw.snd) PolyRaw.snd
  · refine testAll (PolyRaw.cons n vs) (testEx (liftRaw ts) ?_)
    exact testTree (liftRaw (liftRaw vs)) (liftRaw (liftRaw es)) (liftRaw PolyRaw.snd) PolyRaw.snd

end Poly

open Classical in
private noncomputable def check (i : Instance) (w : Cert) : Bool := decide (Checks i w)

private noncomputable def raw (x w : Bits) : Bool :=
  (bitDecode (α := Instance × Cert) (delimit x ++ w)).elim false (fun z => check z.1 z.2)

private lemma raw_eq {x w : Bits} {i : Instance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = check i c := by
  simp [raw, EnvyFreeAllocation.decode_pair_delimit hx hw]

private lemma instance_decodable : PolyDecodable Instance :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)

private lemma cert_decodable : PolyDecodable Cert := by
  have l := polyDecodable_list polyDecodable_nat
  exact polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod l (polyDecodable_list l)))

private lemma poly_raw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun a => raw (X a) (W a) := by
  have n := polyCanonical_nat
  have l := polyCanonical_list n
  have i : PolyCanonical Instance := polyCanonical_prod n
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod n n)) n)
  have c : PolyCanonical Cert := polyCanonical_prod l
    (polyCanonical_prod l (polyCanonical_prod l (polyCanonical_list l)))
  have test : PolyRaw (fun z : Instance × Cert => check z.1 z.2) := testChecks
  exact (polyPack hx hw).comp (PolyRaw.decodeElim (polyCanonical_prod i c)
    (polyDecodable_prod instance_decodable cert_decodable) test false)

/-- **INDEPENDENT SET on 2-connected cubic planar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentSetTwoConnectedCubicPlanar_mem_NP :
    independentSetTwoConnectedCubicPlanarDec ∈ Cslib.Complexity.NP := by
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check (P := Yes) (check := check)
    (R := raw) ?_ raw_eq instance_decodable cert_decodable poly_raw bound ?_ ?_
  · intro x
    cases h : bitDecode (α := Instance) x <;>
      simp [independentSetTwoConnectedCubicPlanarDec, h, Yes]
  · intro i c h
    exact sound i c (by simpa [check] using h)
  · intro s i hs h
    obtain ⟨c, hc, he⟩ := complete hs h
    exact ⟨c, by simpa [check] using hc, he⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar
