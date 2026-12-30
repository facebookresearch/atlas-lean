/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Sight
public import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Finite.Sum
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Completing a drawing inside a triangle

For a finite straight-line planar graph we add three vertices at the
corners of the standard triangle and place the original vertices in
its interior. A small perturbation gives general position. Disjoint
edges stay disjoint by compactness of the two segment parameters.
Maximality then obstructs each missing edge. The order of neighboring
directions within a half-plane can be read from signed areas.
-/

@[expose] public noncomputable section

namespace SimpleGraph.PlanarGrid

open Set Filter Topology
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung (segment_comm segment_share)

variable {V : Type*} {G : SimpleGraph V} {p : V → Point} {a b c d v : V}
  {x y z u : Point}

/-- The signed double area vanishes on the closed segment. -/
theorem turn_zero (h : z ∈ Segment x y) : turn x y z = 0 := by
  obtain ⟨t, _, rfl⟩ := segment_iff.mp h
  rw [turn_mix]
  simp [turn, mul_comm]

/-- Strict half-plane containment passes from both endpoints to a closed segment. -/
theorem side (h : z ∈ Segment x y) {a b : Point}
    (hx : 0 < turn a b x) (hy : 0 < turn a b y) : 0 < turn a b z := by
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := segment_iff.mp h
  rw [turn_mix]
  rcases ht.eq_or_lt with e | e
  · simpa [← e] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hx.le) (mul_pos e hy)

/-- In general position a vertex on a segment between two distinct vertices
is one of the endpoints. -/
theorem General.endpoint (h : General p) (hab : a ≠ b)
    (hz : p v ∈ Segment (p a) (p b)) : v = a ∨ v = b := by
  by_contra! hn
  exact h.pos hab hn.1.symm hn.2.symm (turn_zero hz)

/-- Segments corresponding to edges with four distinct endpoints are disjoint. -/
def Separate (p : V → Point) (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∀ ⦃z⦄, z ∈ Segment (p a) (p b) → z ∉ Segment (p c) (p d)

/-- Distinct images and the closed-segment condition separate disjoint edges. -/
theorem Clear.separate (hc : Clear p G) (hi : Function.Injective p) : Separate p G := by
  intro a b c d hab hcd ac ad bc bd z hz hk
  have ne : ({a,b} : Set V) ≠ {c,d} := fun e =>
    (pair_eq_pair_iff.mp e).elim (fun h => ac h.1) (fun h => ad h.1)
  obtain ⟨i, j⟩ := hc hab hcd ne ⟨hz, hk⟩
  simp only [mem_insert_iff, mem_singleton_iff] at i j
  rcases i with rfl | rfl <;> simp [hi.eq_iff, ac, ad, bc, bd] at j

/-- In general position separation for edges with disjoint endpoints
suffices for the closed-segment condition. Incident edges are handled
by `Jung.segment_share`. -/
theorem Separate.clear (hs : Separate p G) (h : General p) : Clear p G := by
  have common {x y u z : Point} (hn : turn x y u ≠ 0) (h : z ∈ Segment x y)
      (k : z ∈ Segment x u) : z = x := segment_share x y u hn ⟨h, k⟩
  intro a b c d hab hcd ne z hz
  obtain ⟨i, j⟩ := hz
  rw [ne_eq, pair_eq_pair_iff] at ne
  by_cases ac : a = c
  · subst c
    rw [common (h.pos hab.ne hcd.ne (fun e => ne (.inl ⟨rfl, e⟩))) i j]
    simp
  by_cases ad : a = d
  · subst d
    rw [common (h.pos hab.ne hcd.ne.symm (fun e => ne (.inr ⟨rfl, e⟩))) i
      ((segment_comm _ _).subset j)]
    simp
  by_cases bc : b = c
  · subst c
    rw [common (h.pos hab.ne.symm hcd.ne ad) ((segment_comm _ _).subset i) j]
    simp
  by_cases bd : b = d
  · subst d
    rw [common (h.pos hab.ne.symm hcd.ne.symm ac)
      ((segment_comm _ _).subset i) ((segment_comm _ _).subset j)]
    simp
  exact (hs hab hcd ac ad bc bd i j).elim

private theorem add_edge (hs : Separate p G) (a b : V)
    (free : ∀ ⦃c d⦄, G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∀ ⦃z⦄, z ∈ Segment (p a) (p b) → z ∉ Segment (p c) (p d)) :
    Separate p (G ⊔ edge a b) := by
  intro u v w x huv hwx uw ux vw vx z hu hw
  rw [sup_adj, edge_adj] at huv hwx
  rcases huv with h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩ <;>
    rcases hwx with k | ⟨(⟨e, f⟩ | ⟨e, f⟩), _⟩
  · exact hs h k uw ux vw vx hu hw
  · subst w x
    exact free h uw.symm vw.symm ux.symm vx.symm hw hu
  · subst w x
    exact free h ux.symm vx.symm uw.symm vw.symm ((segment_comm _ _).subset hw) hu
  · exact free k uw ux vw vx hu hw
  · exact uw e.symm
  · exact ux f.symm
  · exact free k vw vx uw ux ((segment_comm _ _).subset hu) hw
  · exact vw e.symm
  · exact vx f.symm

/-- A finite graph drawn with separated disjoint edges in general position
extends on the same points to a saturated drawing. -/
theorem Separate.complete [Finite V] (hs : Separate p G) (h : General p) :
    ∃ H : SimpleGraph V, G ≤ H ∧ Saturated p H := by
  let s := {H : SimpleGraph V | G ≤ H ∧ Separate p H}
  obtain ⟨H, ⟨hg, hc⟩, hm⟩ := (Set.toFinite s).exists_maximal ⟨G, le_rfl, hs⟩
  refine ⟨H, hg, h, hc.clear h, ?_⟩
  intro a b hab ha
  by_contra hn
  refine ha (hm (y := H ⊔ edge a b) ⟨hg.trans le_sup_left, add_edge hc a b ?_⟩
    le_sup_left ((sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr
      ⟨.inl ⟨rfl, rfl⟩, hab⟩))))
  intro x y hxy ax ay bx by' z i j
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := segment_iff.mp i
  refine hn ⟨x, y, hxy, ax, ay, bx, by', t, ⟨ht.lt_of_ne ?_, ht'.lt_of_ne ?_⟩, j⟩
  · rintro rfl
    simp only [mix, ray, zero_smul, add_zero] at j
    exact (h.endpoint hxy.ne j).elim ax ay
  rintro rfl
  simp only [mix, ray, one_smul, add_sub_cancel] at j
  exact (h.endpoint hxy.ne j).elim bx by'

section Perturbation

private theorem open_miss (f g h k : ℝ → Point) (cf : Continuous f) (cg : Continuous g)
    (ch : Continuous h) (ck : Continuous k)
    (hf : ∀ ⦃z⦄, z ∈ Segment (f 0) (g 0) → z ∉ Segment (h 0) (k 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ ⦃z⦄, z ∈ Segment (f t) (g t) → z ∉ Segment (h t) (k t) := by
  let I := Icc (0 : ℝ) 1
  let s := {p : ℝ × I × I |
    mix (f p.1) (g p.1) p.2.1 = mix (h p.1) (k p.1) p.2.2}
  have hs : IsClosed s := isClosed_eq (by unfold mix ray; fun_prop) (by unfold mix ray; fun_prop)
  have hn : (0 : ℝ) ∉ Prod.fst '' s := by
    rintro ⟨⟨t, a, b⟩, he, rfl⟩
    exact hf (segment_iff.mpr ⟨a, a.property, rfl⟩) (segment_iff.mpr ⟨b, b.property, he⟩)
  filter_upwards [(isClosedMap_fst_of_compactSpace s hs).isOpen_compl.mem_nhds hn] with t ht
  intro z i j
  obtain ⟨u, hu, rfl⟩ := segment_iff.mp i
  obtain ⟨v, hv, he⟩ := segment_iff.mp j
  exact ht ⟨(t, ⟨u, hu⟩, ⟨v, hv⟩), he, rfl⟩

/-- Separation of disjoint edges persists near time zero in any continuous
motion of finitely many vertices. -/
theorem Separate.stable [Finite V] (f : ℝ → V → Point) (hf : ∀ v, Continuous fun t => f t v)
    (hs : Separate (f 0) G) : ∀ᶠ t in 𝓝 (0 : ℝ), Separate (f t) G := by
  unfold Separate
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c =>
    eventually_all.mpr fun d => eventually_all.mpr fun hab => eventually_all.mpr fun hcd =>
    eventually_all.mpr fun ac => eventually_all.mpr fun ad => eventually_all.mpr fun bc =>
    eventually_all.mpr fun bd => ?_
  exact open_miss _ _ _ _ (hf a) (hf b) (hf c) (hf d) (hs hab hcd ac ad bc bd)

private theorem polynomial_near (a b c : ℝ) (h : a + b + c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * b + t^2 * c ≠ 0 := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      simp at h
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using mul_ne_zero (pow_ne_zero 2 (ne_of_gt (mem_Ioi.mp ht))) h
    have hc : Continuous fun t : ℝ => b + t * c := by fun_prop
    filter_upwards [self_mem_nhdsWithin,
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_ne (by simpa using hb : b + 0*c ≠ 0)]
      with t ht he
    rw [show 0 + t * b + t^2 * c = t * (b + t * c) by ring]
    exact mul_ne_zero (mem_Ioi.mp ht).ne' he
  have hc : Continuous fun t : ℝ => a + t * b + t^2 * c := by fun_prop
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_ne (by simpa using ha)

private theorem turn_near (a b c x y z : Point) (h : turn x y z ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), turn (mix a x t) (mix b y t) (mix c z t) ≠ 0 := by
  let A := turn a b c
  let C := turn (x - a) (y - b) (z - c)
  let B := turn x y z - A - C
  filter_upwards [polynomial_near A B C (by convert h using 2; unfold B; ring)] with t ht
  convert ht using 2
  simp [A, B, C, turn, mix, ray]
  ring

/-- In a finite placement where each distinct pair admits a third label,
interpolating toward any placement with no collinear triple gives general
position for all sufficiently small positive parameters. -/
theorem general_near [Finite V] (p q : V → Point)
    (many : ∀ a b : V, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c)
    (hq : ∀ ⦃a b c⦄, a ≠ b → a ≠ c → b ≠ c → turn (q a) (q b) (q c) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), General fun v => mix (p v) (q v) t := by
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
      turn (mix (p a) (q a) t) (mix (p b) (q b) t) (mix (p c) (q c) t) ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c =>
      eventually_all.mpr fun ab => eventually_all.mpr fun ac => eventually_all.mpr fun bc =>
        turn_near _ _ _ _ _ _ (hq ab ac bc)
  filter_upwards [h] with t ht
  refine ⟨fun a b e => ?_, fun _ _ _ => ht _ _ _⟩
  by_contra ne
  obtain ⟨c, ac, bc⟩ := many a b ne
  exact ht a b c ne ac bc (by simp [turn, e])

end Perturbation

/-- The original vertices with three extra corner labels. -/
abbrev WithFrame (V : Type*) := V ⊕ Fin 3

/-- The three standard corners in counterclockwise order. -/
def corner (i : Fin 3) : Point := if i = 0 then (0,0) else if i = 1 then (1,0) else (0,1)

/-- The open standard triangle. -/
def Inside (x : Point) : Prop := 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1

/-- The three extra labels are placed at the standard corners and all
original vertices lie strictly inside their triangle. -/
structure Framed (p : WithFrame V → Point) : Prop where
  /-- Prescribed positions of the three added vertices. -/
  fixed : ∀ i, p (.inr i) = corner i
  /-- Strict containment of the original vertices. -/
  inside : ∀ v, Inside (p (.inl v))

private theorem inside_near (f : ℝ → Point) (hc : Continuous f) (h : Inside (f 0)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Inside (f s) :=
  ((hc.fst.tendsto 0).eventually_const_lt h.1).and
    (((hc.snd.tendsto 0).eventually_const_lt h.2.1).and
      (((hc.fst.add hc.snd).tendsto 0).eventually_lt_const h.2.2))

private theorem contract [Finite V] (h : Separate p G) :
    ∃ q : V → Point, Separate q G ∧ ∀ v, Inside (q v) := by
  let o : Point := (1/4, 1/4)
  let f (t : ℝ) (v : V) := ray o (p v) t
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, Inside (f t v) :=
    eventually_all.mpr fun v => inside_near _ (by unfold f ray; fun_prop)
      (by norm_num [f, Inside, ray, o])
  obtain ⟨s, hs, he⟩ := ((hi.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  refine ⟨f s, ?_, hs⟩
  intro a b c d hab hcd ac ad bc bd z i j
  obtain ⟨r, hr, rfl⟩ := segment_iff.mp i
  obtain ⟨t, ht, e⟩ := segment_iff.mp j
  have eq (a b : V) (t : ℝ) : mix (f s a) (f s b) t = ray o (mix (p a) (p b) t) s := by
    ext <;> simp [f, mix, ray] <;> ring
  rw [eq, eq, ray, ray, add_right_inj] at e
  have et := congrArg (fun w : Point => s⁻¹ • w) e
  simp only [inv_smul_smul₀ (mem_Ioi.mp he).ne'] at et
  exact h hab hcd ac ad bc bd (segment_iff.mpr ⟨r, hr, rfl⟩) (segment_iff.mpr ⟨t, ht, et⟩)

/-- Among three corners there is always a label different from two given labels. -/
theorem WithFrame.third (a b : WithFrame V) :
    ∃ c : WithFrame V, a ≠ c ∧ b ≠ c := by
  by_cases h : a ≠ .inr 0 ∧ b ≠ .inr 0
  · exact ⟨_, h⟩
  by_cases k : a ≠ .inr 1 ∧ b ≠ .inr 1
  · exact ⟨_, k⟩
  exact ⟨.inr 2, by grind⟩

private theorem model (V : Type*) [Finite V] :
    ∃ q : WithFrame V → Point, (∀ i, q (.inr i) = corner i) ∧
      ∀ ⦃a b c⦄, a ≠ b → a ≠ c → b ≠ c → turn (q a) (q b) (q c) ≠ 0 := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let f : WithFrame V → ℕ := Sum.elim (fun a => (e a).val + 3) Fin.val
  have hi : Function.Injective f := by
    rintro (a | i) (b | j) h <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, Nat.add_right_cancel_iff] at h
    · exact congrArg _ (e.injective (Fin.ext h))
    · omega
    · omega
    · exact congrArg _ (Fin.ext h)
  let t (a) : ℝ := f a
  have ht : Function.Injective t := fun _ _ h => hi (Nat.cast_injective h)
  refine ⟨fun a => (t a * (2 - t a), t a * (t a - 1) / 2), ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [corner, t, f, Fin.isValue]
  intro a b c ab ac bc
  convert div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ht.ne ab.symm))
    (sub_ne_zero.mpr (ht.ne ac.symm))) (sub_ne_zero.mpr (ht.ne bc.symm)))
      (by norm_num : (2 : ℝ) ≠ 0) using 2
  simp [turn]
  ring

/-- Every finite straight-line planar graph embeds as a subgraph of a
saturated drawing in general position in the standard triangle with just
three added vertices, the prescribed corners. -/
theorem framed_completion [Finite V] (hg : G.IsPlanar) :
    ∃ (p : WithFrame V → Point) (H : SimpleGraph (WithFrame V)),
      Framed p ∧ Saturated p H ∧ ∀ ⦃a b⦄, G.Adj a b → H.Adj (.inl a) (.inl b) := by
  obtain ⟨p, hp⟩ : ∃ p : V → Point, Separate p G := by
    rcases hg with hn | ⟨p, hi, _, hc⟩
    · exact ⟨fun _ => 0, fun a => (hn ⟨a⟩).elim⟩
    exact ⟨p, Clear.separate hc hi⟩
  obtain ⟨u, hu, hi⟩ := contract hp
  obtain ⟨q, hq, hj⟩ := model V
  let f (t : ℝ) (v : WithFrame V) := mix (Sum.elim u corner v) (q v) t
  have cf (v) : Continuous fun t => f t v := by unfold f mix ray; fun_prop
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, Inside (f t (.inl v)) :=
    eventually_all.mpr fun v => inside_near _ (cf _) (by simpa [f, mix, ray] using hi v)
  let j : V ↪ WithFrame V := Function.Embedding.inl
  have hs : Separate (f 0) (G.map j) := by
    intro a b c d h k ac ad bc bd
    obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj j _ _ _).mp h
    obtain ⟨c, d, hcd, rfl, rfl⟩ := (map_adj j _ _ _).mp k
    simp only [f, mix, ray, zero_smul, add_zero]
    exact hu hab hcd (ne_of_apply_ne j ac) (ne_of_apply_ne j ad)
      (ne_of_apply_ne j bc) (ne_of_apply_ne j bd)
  obtain ⟨t, ht, ht', hk⟩ :=
    ((general_near (Sum.elim u corner) q (fun a b _ => WithFrame.third a b) hj).and
    ((hf.and (hs.stable f cf)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨H, hH, h⟩ := hk.complete ht
  refine ⟨f t, H, ⟨fun i => ?_, ht'⟩, h, fun a b hab =>
    hH ((map_adj_apply (f := j)).mpr hab)⟩
  simp [f, hq, mix, ray]

/-- The neighbors of `v` meet every open half-plane through its position. -/
def Surround (p : V → Point) (G : SimpleGraph V) (v : V) : Prop :=
  ∀ d : Point, d ≠ 0 → ∃ w, G.Adj v w ∧ 0 < det2 d (p w - p v)

namespace Framed

variable {p : WithFrame V → Point} {G : SimpleGraph (WithFrame V)} {i j : Fin 3}

/-- In a framed placement each nonzero direction from an original
vertex has a corner on its left. -/
theorem corner_left (h : Framed p) (v : V) (d : Point) (hd : d ≠ 0) :
    ∃ i : Fin 3, 0 < det2 d (p (.inr i) - p (.inl v)) := by
  by_contra! hn
  let u := p (.inl v)
  have ha : 0 < u.1 := (h.inside v).1
  have hb : 0 < u.2 := (h.inside v).2.1
  have hc : 0 < 1 - u.1 - u.2 := by linarith [(show u.1 + u.2 < 1 from (h.inside v).2.2)]
  let f (i) := det2 d (p (.inr i) - u)
  have hz : (1 - u.1 - u.2) * f 0 + u.1 * f 1 + u.2 * f 2 = 0 := by
    norm_num [f, h.fixed, corner, det2]
    ring
  have hp : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 := by
    have aux {r t : ℝ} (hr : 0 < r) (ht : t ≤ 0) (he : 0 ≤ r * t) : t = 0 :=
      ht.antisymm (nonneg_of_mul_nonneg_right he hr)
    have h0 := mul_nonpos_of_nonneg_of_nonpos hc.le (show f 0 ≤ 0 from hn 0)
    have h1 := mul_nonpos_of_nonneg_of_nonpos ha.le (show f 1 ≤ 0 from hn 1)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hb.le (show f 2 ≤ 0 from hn 2)
    exact ⟨aux hc (hn 0) (by linarith only [hz, h1, h2]),
      aux ha (hn 1) (by linarith only [hz, h0, h2]),
      aux hb (hn 2) (by linarith only [hz, h0, h1])⟩
  norm_num [f, h.fixed, corner, det2] at hp
  apply hd
  ext <;> simp <;> linarith

/-- In a finite saturated framed drawing the neighbors surround every original vertex. -/
theorem surround [Finite V] (h : Framed p) (hs : Saturated p G) (v : V) :
    Surround p G (.inl v) := by
  intro d hd
  obtain ⟨i, hi⟩ := h.corner_left v d hd
  exact hs.visible hi

/-- In a framed placement each side of the standard triangle has every other
vertex strictly to its left when traversed in counterclockwise order. -/
theorem left_side (h : Framed p) (e : j = i + 1) (v : WithFrame V)
    (a : .inr i ≠ v) (b : .inr j ≠ v) : 0 < turn (p (.inr i)) (p (.inr j)) (p v) := by
  subst j
  rcases v with v | k
  · obtain ⟨hx, hy, hz⟩ := h.inside v
    fin_cases i <;> norm_num [turn, h.fixed, corner] <;> linarith
  revert a b
  fin_cases i <;> fin_cases k <;> norm_num [turn, h.fixed, corner]

/-- Each pair of distinct corners is adjacent in a saturated framed drawing. -/
theorem adjacent (h : Framed p) (hs : Saturated p G) (ne : i ≠ j) : G.Adj (.inr i) (.inr j) := by
  have step (k l : Fin 3) (e : l = k + 1) : G.Adj (.inr k) (.inr l) := by
    by_contra hn
    have nk : k ≠ l := by subst l; fin_cases k <;> decide
    obtain ⟨x, y, _, a, b, c, d, t, ht, hz⟩ := hs.block (fun eq => nk (Sum.inr.inj eq)) hn
    exact (side hz (h.left_side e x a c) (h.left_side e y b d)).ne'
      (turn_zero (segment_iff.mpr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩))
  rcases (show j = i + 1 ∨ i = j + 1 by revert ne; fin_cases i <;> fin_cases j <;> decide)
    with e | e
  · exact step _ _ e
  exact (step _ _ e).symm

end Framed

/-- Plücker's identity for four plane directions. -/
theorem cross (x y z u : Point) :
    det2 x z * det2 y u = det2 x y * det2 z u + det2 x u * det2 y z := by
  unfold det2
  ring

/-- Reversal of determinant arguments. -/
theorem flip (x y : Point) : det2 x y = -det2 y x := by unfold det2; ring

/-- Negating the first vector negates the determinant. -/
theorem det_neg (x y : Point) : det2 (-x) y = -det2 x y := by simp [det2]; ring

/-- Within an open half-plane, the counterclockwise comparison is transitive. -/
theorem ccw_trans (h : 0 < det2 u y) (hx : 0 < det2 u x) (hz : 0 < det2 u z)
    (a : 0 < det2 x y) (b : 0 < det2 y z) : 0 < det2 x z := by
  apply pos_of_mul_pos_left _ h.le
  rw [mul_comm, cross]
  exact add_pos (mul_pos hx b) (mul_pos hz a)

/-- If rays `x` and `z` enclose a counterclockwise sector of angle below π,
an intermediate ray `y` lies in any open half-plane through the origin containing both. -/
theorem between_left (hx : 0 < det2 u x) (hz : 0 < det2 u z) (e : 0 < det2 x z)
    (a : 0 < det2 x y) (b : 0 < det2 y z) : 0 < det2 u y := by
  apply pos_of_mul_pos_left _ e.le
  rw [cross]
  exact add_pos (mul_pos hx b) (mul_pos hz a)

private theorem slope (h : 0 < det2 u x) (k : 0 < det2 u y) :
    det2 (-u.2, u.1) x / det2 u x < det2 (-u.2, u.1) y / det2 u y ↔ 0 < det2 x y := by
  rw [div_lt_div_iff₀ h k]
  have hp : 0 < det2 u (-u.2, u.1) := by
    by_contra! he
    simp only [det2] at he h
    have ha : u.1 = 0 := by nlinarith [sq_nonneg u.2]
    have hb : u.2 = 0 := by nlinarith [sq_nonneg u.1]
    simp [ha, hb] at h
  rw [← mul_pos_iff_of_pos_left hp]
  constructor <;> intro ht <;> linarith only [ht, cross u (-u.2, u.1) x y]

/-- Any nonempty finite collection of labeled directions lying in one
open half-plane has a first and last direction in counterclockwise order. -/
theorem extremes [Finite V] (P : V → Prop) (f : V → Point) (u : Point)
    (ne : ∃ a, P a) (half : ∀ a, P a → 0 < det2 u (f a)) :
    (∃ a, P a ∧ ∀ b, P b → ¬ 0 < det2 (f b) (f a)) ∧
    (∃ a, P a ∧ ∀ b, P b → ¬ 0 < det2 (f a) (f b)) := by
  classical
  let := Fintype.ofFinite V
  let s := Finset.univ.filter P
  let r (a) := det2 (-u.2, u.1) (f a) / det2 u (f a)
  have iff (a) : a ∈ s ↔ P a := by simp [s]
  obtain ⟨x, hx⟩ := ne
  have hn : s.Nonempty := ⟨x, (iff x).mpr hx⟩
  obtain ⟨a, ha, ma⟩ := s.exists_min_image r hn
  obtain ⟨b, hb, mb⟩ := s.exists_max_image r hn
  rw [iff] at ha hb
  exact ⟨⟨a, ha, fun i hi h => (ma i ((iff i).mpr hi)).not_gt
    ((slope (half i hi) (half a ha)).mpr h)⟩, ⟨b, hb, fun i hi h =>
      (mb i ((iff i).mpr hi)).not_gt ((slope (half b hb) (half i hi)).mpr h)⟩⟩

/-- Two consecutive neighbors in counterclockwise order, separated by
an angle strictly between zero and π. -/
structure Sector (p : V → Point) (G : SimpleGraph V) (v a b : V) : Prop where
  /-- The starting edge. -/
  fst : G.Adj v a
  /-- The ending edge. -/
  snd : G.Adj v b
  /-- The angular gap is positive and below π. -/
  pos : 0 < turn (p v) (p a) (p b)
  /-- No neighbor lies strictly between the two bounding rays. -/
  gap : ∀ w, G.Adj v w → 0 < turn (p v) (p a) (p w) → 0 < turn (p v) (p w) (p b) → False

/-- In general position any two distinct neighbors lie on distinct,
nonopposite rays, so exactly one order makes a positive turn. -/
theorem General.compare (h : General p) (ha : G.Adj v a) (hb : G.Adj v b) (ne : a ≠ b) :
    0 < turn (p v) (p a) (p b) ∨ 0 < turn (p v) (p b) (p a) := by
  rcases (h.pos ha.ne hb.ne ne).lt_or_gt with hn | hp
  · right
    rwa [turn_swap, neg_lt_zero] at hn
  exact .inl hp

/-- If a neighbor lies to the left of a directed edge in a finite drawing,
there is a consecutive sector beginning with that edge. -/
theorem sector_of_left [Finite V] (ha : G.Adj v a) (hb : G.Adj v b)
    (hp : 0 < turn (p v) (p a) (p b)) : ∃ c, Sector p G v a c := by
  obtain ⟨c, ⟨hc, hpc⟩, hm⟩ := (extremes
    (fun c => G.Adj v c ∧ 0 < turn (p v) (p a) (p c)) (fun c => p c - p v)
    (p a - p v) ⟨b, hb, hp⟩ fun _ h => h.2).1
  exact ⟨c, ha, hc, hpc, fun i hi hi' => hm i ⟨hi, hi'⟩⟩

/-- A starting edge determines at most one consecutive sector in general position. -/
theorem Sector.unique (s : Sector p G v a b) (t : Sector p G v a c)
    (h : General p) : b = c := by
  by_contra ne
  rcases h.compare s.snd t.snd ne with e | e
  · exact t.gap _ s.snd s.pos e
  exact s.gap _ t.snd t.pos e

/-- An ending edge determines at most one consecutive sector in general position. -/
theorem Sector.unique_start (s : Sector p G v a b) (t : Sector p G v c b)
    (h : General p) : a = c := by
  by_contra ne
  rcases h.compare s.fst t.fst ne with e | e
  · exact s.gap _ t.fst e t.pos
  exact t.gap _ s.fst e s.pos

/-- In a finite drawing, if a neighbor in one class is followed at
an angle strictly between zero and π by a neighbor outside that class,
there is a consecutive sector crossing from the class to its complement. -/
theorem change_between [Finite V] (P : V → Prop) (x y : V)
    (hx : G.Adj v x) (hy : G.Adj v y) (px : P x) (py : ¬P y)
    (hxy : 0 < turn (p v) (p x) (p y)) :
    ∃ a b, Sector p G v a b ∧ P a ∧ ¬ P b := by
  let r (x) := p x - p v
  obtain ⟨z, ⟨hz, pz, xz⟩, mz⟩ := (extremes
    (fun z => G.Adj v z ∧ ¬P z ∧ 0 < det2 (r x) (r z)) r (r x)
    ⟨y, hy, py, hxy⟩ fun _ h => h.2.2).1
  obtain ⟨u, ⟨hu, pu, uz, xu⟩, mu⟩ := (extremes
    (fun u => G.Adj v u ∧ P u ∧ 0 < det2 (r u) (r z) ∧ (u = x ∨ 0 < det2 (r x) (r u)))
    r (-(r z)) ⟨x, hx, px, xz, .inl rfl⟩ fun i hi => by
      rw [det_neg, flip, neg_neg]
      exact hi.2.2.1).2
  refine ⟨u, z, ⟨hu, hz, uz, ?_⟩, pu, pz⟩
  intro i hi ui iz
  have xi : 0 < det2 (r x) (r i) := by
    rcases xu with rfl | xu
    · exact ui
    exact between_left xu xz uz ui iz
  by_cases pi : P i
  · exact mu i ⟨hi, pi, iz, .inr xi⟩ ui
  exact mz i ⟨hi, pi, xi⟩ iz

/-- At a surrounded vertex of a finite drawing in general position, any
partition of the neighbors into two nonempty classes has a consecutive
sector going from the first to the second class. -/
theorem Surround.change [Finite V] (hs : Surround p G v) (h : General p)
    (P : V → Prop) (ha : G.Adj v a) (hb : G.Adj v b) (pa : P a) (pb : ¬ P b) :
    ∃ x y, Sector p G v x y ∧ P x ∧ ¬ P y := by
  let r (x) := p x - p v
  have start : ∃ x y, (G.Adj v x ∧ P x) ∧ (G.Adj v y ∧ ¬P y) ∧ 0 < det2 (r x) (r y) := by
    by_contra! hn
    have half (x) (hx : G.Adj v x ∧ P x) : 0 < det2 (r b) (r x) :=
      (h.compare hb hx.1 (fun e => pb (e.symm ▸ hx.2))).resolve_right
        (not_lt.mpr (hn x b hx ⟨hb, pb⟩))
    obtain ⟨x, ⟨hx, px⟩, hm⟩ :=
      (extremes _ r (r b) ⟨a, ha, pa⟩ half).2
    obtain ⟨y, hy, hp⟩ := hs (r x) (sub_ne_zero.mpr (h.inj.ne hx.ne.symm))
    by_cases py : P y
    · exact hm y ⟨hy, py⟩ hp
    exact hp.not_ge (hn x y ⟨hx, px⟩ ⟨hy, py⟩)
  obtain ⟨x, y, ⟨hx, px⟩, ⟨hy, py⟩, hxy⟩ := start
  exact change_between P x y hx hy px py hxy

/-- Linear height given by the determinant against `d`. For nonzero
`d` its level lines are parallel to `d`. -/
def height (p : V → Point) (d : Point) (a : V) := det2 d (p a)

/-- The comparison of heights is a strict side test on the difference vector. -/
theorem height_lt {d : Point} :
    height p d v < height p d a ↔ 0 < det2 d (p a - p v) := by
  simp only [height, det2, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> linarith

/-- A consecutive sector in which the height crosses upwards past the central height. -/
def Jump (p : V → Point) (G : SimpleGraph V) (f : V → ℝ) (v a b : V) : Prop :=
  Sector p G v a b ∧ f a < f v ∧ f v < f b

private theorem no_overlap (s : Sector p G v a b) (hc : G.Adj v c)
    (h : 0 < det2 (p a - p v) u) (k : 0 < det2 u (p b - p v))
    (m : 0 < det2 (p c - p v) u) (e : 0 < turn (p v) (p a) (p c)) : False := by
  apply s.gap _ hc e
  apply pos_of_mul_pos_right _ h.le
  change 0 < det2 (p a - p v) u * det2 (p c - p v) (p b - p v)
  rw [cross]
  exact add_pos (mul_pos e k) (mul_pos s.pos m)

/-- At any vertex of a drawing in general position at most one consecutive
sector crosses upwards for a given linear height. -/
theorem Jump.unique {u : Point} (s : Jump p G (height p u) v a b)
    (t : Jump p G (height p u) v c d) (h : General p) : a = c ∧ b = d := by
  have aux (i : V) (hi : height p u i < height p u v) : 0 < det2 (p i - p v) u := by
    rw [height_lt] at hi
    simp [det2] at hi ⊢
    linarith
  by_cases e : a = c
  · subst c
    exact ⟨rfl, s.1.unique t.1 h⟩
  rcases h.compare s.1.fst t.1.fst e with i | i
  · exact (no_overlap s.1 t.1.fst (aux _ s.2.1) (height_lt.mp s.2.2) (aux _ t.2.1) i).elim
  exact (no_overlap t.1 s.1.fst (aux _ t.2.1) (height_lt.mp t.2.2) (aux _ s.2.1) i).elim

/-- In a finite drawing in general position, if the height in a nonzero
direction separates all labels, each surrounded vertex has exactly one
upward crossing in its fan. -/
theorem Surround.one_jump [Finite V] (hs : Surround p G v) (h : General p) (u : Point)
    (hu : u ≠ 0) (hi : Function.Injective (height p u)) :
    ∃! e : V × V, Jump p G (height p u) v e.1 e.2 := by
  obtain ⟨a, ha, la⟩ := hs (-u) (neg_ne_zero.mpr hu)
  obtain ⟨b, hb, lb⟩ := hs u hu
  have ea : height p u a < height p u v := by
    rw [height_lt]
    simp [det2] at la ⊢
    linarith
  obtain ⟨x, y, s, lx, ly⟩ := hs.change h (fun i => height p u i < height p u v)
    ha hb ea (height_lt.mpr lb).not_gt
  have j : Jump p G (height p u) v x y :=
    ⟨s, lx, lt_of_le_of_ne (le_of_not_gt ly) (hi.ne s.snd.ne)⟩
  refine ⟨(x, y), j, fun e k => ?_⟩
  exact Prod.ext (k.unique j h).1 (k.unique j h).2

end SimpleGraph.PlanarGrid
