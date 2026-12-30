/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Families
import Mathlib.Order.Monotone.Union
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Loops made from two arcs

Traverse two injective paths between the same endpoints in opposite directions.
If the paths meet only at the endpoints, the traversal is simple. A common
strictly increasing projection on the incident pieces gives a local projection
through a join, uniformly when the hypotheses hold locally in a family.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] {S : Set X} {p : X}
  {F G : X → ℝ → R3} {I J : Set ℝ} {x : ℝ} {L : R3 →L[ℝ] ℝ}

/-- Joint continuity of a family at `(p,x)` relative to `S × I`, with one linear
projection strictly increasing on a fixed relative neighborhood of `x` in `I`
for all parameters in `S` sufficiently close to `p`. -/
structure Rising (S : Set X) (F : X → ℝ → R3) (p : X) (I : Set ℝ) (x : ℝ)
    (L : R3 →L[ℝ] ℝ) : Prop where
  cont : ContinuousWithinAt (Function.uncurry F) (S ×ˢ I) (p, x)
  inc : ∃ U ∈ 𝓝 x, ∀ᶠ q in 𝓝[S] p, StrictMonoOn (L ∘ F q) (I ∩ U)

namespace Rising

private theorem congr (h : Rising S F p I x L) (hp : p ∈ S) (hx : x ∈ I)
    (e : ∀ q ∈ S, EqOn (F q) (G q) I) : Rising S G p I x L := by
  refine ⟨h.cont.congr (fun z hz => (e z.1 hz.1 hz.2).symm) (e p hp hx).symm, ?_⟩
  obtain ⟨U, hu, hU⟩ := h.inc
  refine ⟨U, hu, ?_⟩
  filter_upwards [hU, eventually_mem_nhdsWithin] with q hq hq'
  exact hq.congr fun _ ht => congrArg L (e q hq' ht.1)

/-- If `F` rises along `L` at `(p, x)` within `S × I` and `I` contains a neighborhood of `x`
relative to `J`, then `F` rises there within `S × J`. -/
theorem localize (h : Rising S F p I x L) (hij : I ∈ 𝓝[J] x) : Rising S F p J x L := by
  have ht : S ×ˢ I ∈ 𝓝[S ×ˢ J] (p, x) := by
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin hij
  refine ⟨h.cont.mono_of_mem_nhdsWithin ht, ?_⟩
  obtain ⟨U, hu, hU⟩ := h.inc
  obtain ⟨V, hv, he⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hij
  exact ⟨V ∩ U, inter_mem hv hu, hU.mono fun _ hm =>
    hm.mono fun _ ht => ⟨he ⟨ht.2.1, ht.1⟩, ht.2.2⟩⟩

/-- Suppose `x` is the greatest point of `I` and the least point of `J`. If `F` rises along `L`
at `(p, x)` within both `S × I` and `S × J`, it rises there within `S × (I ∪ J)`. -/
theorem join (h : Rising S F p I x L) (k : Rising S F p J x L)
    (hi : IsGreatest I x) (hj : IsLeast J x) : Rising S F p (I ∪ J) x L := by
  refine ⟨by rw [prod_union]; exact h.cont.union k.cont, ?_⟩
  obtain ⟨U, hu, hU⟩ := h.inc
  obtain ⟨V, hv, hV⟩ := k.inc
  refine ⟨U ∩ V, inter_mem hu hv, ?_⟩
  filter_upwards [hU, hV] with q hq hq'
  exact (hq.union hq' (c := x) ⟨⟨hi.1, mem_of_mem_nhds hu⟩, fun _ ht => hi.2 ht.1⟩
    ⟨⟨hj.1, mem_of_mem_nhds hv⟩, fun _ ht => hj.2 ht.1⟩).mono
    fun _ ht => ht.1.elim (fun e => Or.inl ⟨e, ht.2.1⟩) (fun e => Or.inr ⟨e, ht.2.2⟩)

private theorem pull {r : ℝ → ℝ} (h : Rising S F p I (r x) L) (hr : Continuous r)
    (hm : StrictMonoOn r J) (hi : MapsTo r J I) :
    Rising S (fun q t => F q (r t)) p J x L := by
  refine ⟨h.cont.comp (f := fun z : X × ℝ => (z.1, r z.2)) (x := (p, x))
    (show ContinuousWithinAt (fun z : X × ℝ => (z.1, r z.2)) (S ×ˢ J) (p, x)
      from (continuous_fst.prodMk (hr.comp continuous_snd)).continuousWithinAt)
    (fun _ hz => ⟨hz.1, hi hz.2⟩), ?_⟩
  obtain ⟨U, hu, hU⟩ := h.inc
  exact ⟨_, hr.continuousAt.preimage_mem_nhds hu, hU.mono fun _ hq =>
    hq.comp (hm.mono inter_subset_left) fun _ ht => ⟨hi ht.1, ht.2⟩⟩

private theorem reverse {r : ℝ → ℝ} (h : Rising S F p I (r x) (-L)) (hr : Continuous r)
    (hm : StrictAntiOn r J) (hi : MapsTo r J I) :
    Rising S (fun q t => F q (r t)) p J x L := by
  refine ⟨h.cont.comp (f := fun z : X × ℝ => (z.1, r z.2)) (x := (p, x))
    (show ContinuousWithinAt (fun z : X × ℝ => (z.1, r z.2)) (S ×ˢ J) (p, x)
      from (continuous_fst.prodMk (hr.comp continuous_snd)).continuousWithinAt)
    (fun _ hz => ⟨hz.1, hi hz.2⟩), ?_⟩
  obtain ⟨U, hu, hU⟩ := h.inc
  refine ⟨_, hr.continuousAt.preimage_mem_nhds hu, ?_⟩
  filter_upwards [hU] with q hq
  intro a ha b hb hab
  have e := hq (show r b ∈ I ∩ U from ⟨hi hb.1, hb.2⟩)
    (show r a ∈ I ∩ U from ⟨hi ha.1, ha.2⟩) (hm ha.1 hb.1 hab)
  simpa only [Function.comp_apply, neg_apply, neg_lt_neg_iff] using e

/-- Suppose `I` is convex and each `F q` for `q ∈ S` has derivative `d q t` at every `t ∈ I`.
Assume `F` and `d` are jointly continuous at `(p, x)` within `S × I` and `L (d p x) > 0`. Then
some neighborhood `U` of `x` makes `L ∘ F q` strictly increasing on `I ∩ U` for all `q`
sufficiently close to `p` within `S`. -/
theorem of_deriv {d : X → ℝ → R3} (hi : Convex ℝ I)
    (hc : ContinuousWithinAt (Function.uncurry F) (S ×ˢ I) (p, x))
    (hd : ContinuousWithinAt (Function.uncurry d) (S ×ˢ I) (p, x))
    (he : ∀ q ∈ S, ∀ t ∈ I, HasDerivAt (F q) (d q t) t)
    (hl : 0 < L (d p x)) : Rising S F p I x L := by
  have h := (L.continuous.continuousAt.tendsto.comp hd).eventually (lt_mem_nhds hl)
  rw [nhdsWithin_prod_eq] at h
  obtain ⟨A, ha, B, hb, hAB⟩ := eventually_prod_iff.mp h
  obtain ⟨U, hu, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hb
  obtain ⟨a, b, hx, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  refine ⟨hc, Ioo a b, isOpen_Ioo.mem_nhds hx, ?_⟩
  filter_upwards [ha, eventually_mem_nhdsWithin] with q hq hs
  have e (t) (ht : t ∈ I) := L.hasFDerivAt.comp_hasDerivAt t (he q hs t ht)
  refine strictMonoOn_of_deriv_pos (hi.inter (convex_Ioo _ _)) (fun t ht =>
    (e t ht.1).continuousAt.continuousWithinAt) ?_
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := interior_subset ht
  rw [(e t ht₁).deriv]
  exact hAB hq (hU ⟨hsub ht₂, ht₁⟩)

end Rising

/-- Two injective arcs on `[0,1]` with common endpoints and no other coincidences.
Continuity is imposed separately when using them in a family. -/
structure Paired (u v : ℝ → R3) : Prop where
  start : u 0 = v 0
  finish : u 1 = v 1
  first : InjOn u (Icc 0 1)
  second : InjOn v (Icc 0 1)
  cross : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, u a = v b →
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1)

/-- Traverse the first arc on the first half-period, then traverse the second
backwards on the remaining half-period, repeating with period one. -/
def tour (u v : ℝ → R3) (t : ℝ) :=
  if Int.fract t ≤ 1 / 2 then u (2 * Int.fract t) else v (2 - 2 * Int.fract t)

variable {u v : ℝ → R3}

private theorem periodic_tour (u v : ℝ → R3) : Function.Periodic (tour u v) 1 :=
  fun t => by simp only [tour, Int.fract_add_one]

/-- For arbitrary maps `u` and `v` and `0 ≤ t ≤ 1/2`, their tour at `t` is `u (2 * t)`. -/
theorem tour_left (u v : ℝ → R3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    tour u v t = u (2 * t) := by
  simp only [tour, Int.fract_eq_self.mpr ⟨ht.1, by linarith [ht.2]⟩, ite_eq_left ht.2]

/-- For paired arcs `u` and `v` and `1/2 ≤ t ≤ 1`, their tour at `t` is `v (2 - 2 * t)`. -/
theorem Paired.tour_right (h : Paired u v) {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    tour u v t = v (2 - 2 * t) := by
  rcases ht.2.eq_or_lt with rfl | ht'
  · rw [show (1 : ℝ) = 0 + 1 by norm_num, periodic_tour, tour_left _ _ (by norm_num)]
    norm_num [h.start]
  rcases ht.1.eq_or_lt with rfl | h'
  · rw [tour_left _ _ (by norm_num)]
    norm_num [h.finish]
  simp only [tour, Int.fract_eq_self.mpr ⟨by linarith, ht'⟩, ite_eq_right h'.not_ge]

private theorem Paired.tour_before (h : Paired u v) {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) 0) :
    tour u v t = v (-2 * t) := by
  rw [← periodic_tour u v t, h.tour_right (by constructor <;> linarith [ht.1, ht.2])]
  congr 1
  ring

/-- The tour of paired arcs takes distinct values at any `x` and `y` with `x < y < x + 1`. -/
theorem Paired.simple (h : Paired u v) (x y) (h₁ : x < y) (h₂ : y < x + 1) :
    tour u v x ≠ tour u v y := by
  intro e
  have hx := Int.fract_nonneg x
  have hy := Int.fract_nonneg y
  have hx' := Int.fract_lt_one x
  have hy' := Int.fract_lt_one y
  have eq : Int.fract x = Int.fract y := by
    unfold tour at e
    split_ifs at e with i j j
    · linarith [h.first (show 2 * Int.fract x ∈ Icc (0 : ℝ) 1 by constructor <;> linarith)
        (show 2 * Int.fract y ∈ Icc (0 : ℝ) 1 by constructor <;> linarith) e]
    · rcases h.cross _ (by constructor <;> linarith) _ (by constructor <;> linarith) e with
        ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    · rcases h.cross _ (by constructor <;> linarith) _ (by constructor <;> linarith) e.symm with
        ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    · linarith [h.second (show 2 - 2 * Int.fract x ∈ Icc (0 : ℝ) 1 by constructor <;> linarith)
        (show 2 - 2 * Int.fract y ∈ Icc (0 : ℝ) 1 by constructor <;> linarith) e]
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.mp eq.symm
  have hpos : (0 : ℝ) < k := by linarith
  have hlt : (k : ℝ) < 1 := by linarith
  norm_cast at hpos hlt
  omega

/-- Paired arcs with local strict projections at each interior parameter.
At both endpoints the two arcs have strict projections of opposite signs,
so the oriented traversal has a common strict projection across the join.
Each projection works locally in the family parameter as well. -/
structure ArcFamily (S : Set X) (F G : X → ℝ → R3) : Prop where
  paired : ∀ p ∈ S, Paired (F p) (G p)
  first : ∀ p ∈ S, ∀ x ∈ Ioo (0 : ℝ) 1, ∃ L, Rising S F p (Icc 0 1) x L
  second : ∀ p ∈ S, ∀ x ∈ Ioo (0 : ℝ) 1, ∃ L, Rising S G p (Icc 0 1) x L
  ends : ∀ p ∈ S, ∀ x : ℝ, x = 0 ∨ x = 1 →
    ∃ L, Rising S F p (Icc 0 1) x L ∧ Rising S G p (Icc 0 1) x (-L)

namespace ArcFamily

private theorem rise_period (h : ArcFamily S F G) (hp : p ∈ S)
    (ht : x ∈ Ico (0 : ℝ) 1) : ∃ L, Rising S (fun i => tour (F i) (G i)) p univ x L := by
  let T := fun i => tour (F i) (G i)
  have first {L} (hx : x ∈ Icc (0 : ℝ) (1 / 2))
      (hu : Rising S F p (Icc 0 1) (2 * x) L) : Rising S T p (Icc 0 (1 / 2)) x L := by
    exact (hu.pull (r := fun t => 2 * t) (by fun_prop)
      (fun _ _ _ _ h' => by dsimp; linarith)
      (fun y hy => by constructor <;> dsimp <;> linarith [hy.1, hy.2])).congr hp hx
        (fun _ _ _ hy => (tour_left _ _ hy).symm)
  have second {L} (hx : x ∈ Icc (1 / 2 : ℝ) 1)
      (hu : Rising S G p (Icc 0 1) (2 - 2 * x) (-L)) : Rising S T p (Icc (1 / 2) 1) x L := by
    exact (hu.reverse (r := fun t => 2 - 2 * t) (by fun_prop)
      (fun _ _ _ _ h' => by dsimp; linarith)
      (fun y hy => by constructor <;> dsimp <;> linarith [hy.1, hy.2])).congr hp hx
        (fun i hi _ hy => ((h.paired i hi).tour_right hy).symm)
  rcases ht.1.eq_or_lt with rfl | h₀
  · obtain ⟨L, hu, hv⟩ := h.ends p hp 0 (Or.inl rfl)
    have hr := first (by norm_num) (by simpa using hu)
    have hl : Rising S T p (Icc (-1 / 2) 0) 0 L := by
      have hv' : Rising S G p (Icc 0 1) (-2 * 0) (-L) := by simpa
      exact (hv'.reverse (r := fun t => -2 * t) (by fun_prop)
        (fun _ _ _ _ h' => by dsimp; linarith)
        (fun y hy => by constructor <;> dsimp <;> linarith [hy.1, hy.2])).congr hp (by norm_num)
          (fun i hi _ hy => ((h.paired i hi).tour_before hy).symm)
    refine ⟨L, (hl.join hr (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))).localize ?_⟩
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), nhdsWithin_univ]
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  rcases lt_trichotomy x (1 / 2) with h₁ | rfl | h₁
  · obtain ⟨L, hu⟩ := h.first p hp (2 * x) (by constructor <;> linarith)
    exact ⟨L, (first ⟨h₀.le, h₁.le⟩ hu).localize
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h₀ h₁))⟩
  · obtain ⟨L, hu, hv⟩ := h.ends p hp 1 (Or.inr rfl)
    have hl := first (L := L) (by norm_num) (by norm_num; exact hu)
    have hr := second (L := L) (by norm_num) (by norm_num; exact hv)
    refine ⟨L, (hl.join hr (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))).localize ?_⟩
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), nhdsWithin_univ]
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  · obtain ⟨L, hv⟩ := h.second p hp (2 - 2 * x) (by constructor <;> linarith [ht.2])
    exact ⟨-L, (second (L := -L) ⟨h₁.le, ht.2.le⟩ (by simpa using hv)).localize
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h₁ ht.2))⟩


/-- For an arc family `F, G` on `S` and `p ∈ S`, the tours eventually have period one and
converge jointly to the continuous simple loop at `p` as the index tends to `p` within `S`. At
each time there is a neighborhood and a continuous linear projection strictly increasing there
along the limit tour and eventually along the nearby tours. -/
theorem projects (h : ArcFamily S F G) (hp : p ∈ S) :
    Projects (𝓝[S] p) (fun i => tour (F i) (G i)) (tour (F p) (G p)) := by
  let T := fun i => tour (F i) (G i)
  have aux (t : ℝ) : ∃ L, Rising S T p univ t L := by
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one t 0
    rw [zero_add] at hk
    obtain ⟨L, hl⟩ := h.rise_period hp hk
    refine ⟨L, (hl.pull (r := fun x => x - k • (1 : ℝ)) (by fun_prop)
      (fun _ _ _ _ e => sub_lt_sub_right e _) (fun _ _ => mem_univ _)).congr hp (mem_univ _) ?_⟩
    exact fun i _ _ _ => (periodic_tour _ _).sub_zsmul_eq k
  have ht (x : ℝ) : Tendsto (Function.uncurry T) (𝓝[S] p ×ˢ 𝓝 x) (𝓝 (T p x)) := by
    obtain ⟨_, hx⟩ := aux x
    simpa only [nhdsWithin_prod_eq, nhdsWithin_univ, Function.uncurry_apply_pair]
      using hx.cont.tendsto
  have hc : Continuous (T p) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have e : Tendsto (fun _ : ℝ => p) (𝓝 x) (𝓝[S] p) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hp⟩
    exact (ht x).comp (e.prodMk tendsto_id)
  refine ⟨⟨hc, periodic_tour _ _, (h.paired _ hp).simple⟩,
    Eventually.of_forall fun _ => periodic_tour _ _, ht, fun x => ?_⟩
  obtain ⟨L, hx⟩ := aux x
  obtain ⟨U, hu, hm⟩ := hx.inc
  rw [univ_inter] at hm
  exact ⟨L, U, hu, mem_of_mem_nhdsWithin hp hm, hm⟩

/-- Let `F, G` form an arc family on a preconnected set `S`. For `p, q ∈ S` and any map `g`, all
sufficiently fine roundings of the tour at `p` admit smooth ambient isotopies to `g` pointwise
if and only if the same holds at `q`. -/
theorem compare (h : ArcFamily S F G) (hs : IsPreconnected S) {q} (hp : p ∈ S) (hq : q ∈ S)
    (g : ℝ → R3) : RoundedTo (tour (F p) (G p)) g ↔ RoundedTo (tour (F q) (G q)) g :=
  roundedTo_iff_of_preconnected (A := fun i => tour (F i) (G i)) hs
    (fun _ hi => h.projects hi) hp hq g

end ArcFamily

end MathlibExt.Topology.Knot.CappedArc
