/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.CyclicWedge
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Doubling one coordinate over a permutation mapping torus

An integer changes the real time by translation and relabels the circle coordinates. Above the
resulting integer cover, double one specified coordinate. The tower admits a common system of
sheets locally if and only if the coordinate has finite orbit; its path lifts are unique even
when it is not a covering.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, Exercise 6, printed p. 79, asks for a noncovering composite for the
  shrinking wedge of circles and notes the unique path lifting property. The coordinate tower
  here is different. For the mapping-torus cylinder identification see §2.2, Example 2.48,
  printed p. 151. Neither passage states the permutation-orbit criterion.
-/

noncomputable section

open Set Function Topology FundamentalGroup Bundle
open scoped unitInterval

namespace OrbitTower

local notation "C₁" => UnitAddCircle

/- Time and circle coordinates, with their product topology. -/
public abbrev Level (ι : Type*) := ℝ × (ι → C₁)

variable {ι : Type*} (s : Equiv.Perm ι)

/- Coordinate relabeling at integer level k. -/
@[expose] public def step (k : ℤ) (y : Level ι) : Level ι :=
  (k + y.1, fun i ↦ y.2 ((s ^ k) i))

private lemma step_zero (y : Level ι) : step s 0 y = y := by ext i <;> simp [step]
private lemma step_add (k l : ℤ) (y : Level ι) : step s (k + l) y = step s k (step s l y) := by
  apply Prod.ext
  · change ((k + l : ℤ) : ℝ) + y.1 = (k : ℝ) + ((l : ℝ) + y.1); push_cast; ring
  · funext i; change y.2 ((s ^ (k + l)) i) = y.2 ((s ^ l) ((s ^ k) i))
    rw [add_comm k l, zpow_add]; rfl

/- The integer action defining this mapping-torus model. -/
@[instance_reducible] public def action : AddAction ℤ (Level ι) where
  vadd := step s
  zero_vadd := step_zero s
  add_vadd := step_add s

/- The orbit space for the permutation of the circle factors. -/
public abbrev Base := @AddAction.orbitRel.Quotient ℤ (Level ι) _ (action s)

/- Projection to the permutation mapping torus. -/
public abbrev down : Level ι → Base s := Quotient.mk _

/- Equality of orbits on representatives. -/
public theorem down_eq (u v : Level ι) : down s u = down s v ↔ ∃ k, step s k v = u := Quotient.eq

private lemma down_step (k : ℤ) (y : Level ι) : down s (step s k y) = down s y :=
  (down_eq s ..).mpr ⟨k, rfl⟩
private lemma cstep (k : ℤ) : Continuous (step s k) := (continuous_const.add continuous_fst).prodMk
  (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_snd)
private lemma time_unique {t u v : ℝ} {k : ℤ} (hu : u ∈ Ioo (t - 1 / 4) (t + 1 / 4))
    (hv : v ∈ Ioo (t - 1 / 4) (t + 1 / 4)) (eq : (k : ℝ) + u = v) : k = 0 := by
  obtain ⟨h₁, h₂⟩ := hu
  obtain ⟨h₃, h₄⟩ := hv
  have hk₁ : (-1 : ℝ) < k := by linarith
  have hk₂ : (k : ℝ) < 1 := by linarith
  have a : (-1 : ℤ) < k := by exact_mod_cast hk₁
  have b : k < (1 : ℤ) := by exact_mod_cast hk₂
  omega

/-- **The lower map of the permutation tower is an integer quotient covering.**

Give $P=(\mathbb R/\mathbb Z)^I$ the product topology. On $\mathbb R\times P$, let $k\in\mathbb Z$
act by $k\cdot(t,x)=(t+k,x\circ s^k)$. The orbit projection is a quotient covering for this
action, with no finiteness assumption on the permutation $s$ or its orbits.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 6, printed p. 79, poses a shrinking-wedge example.
The integer covering is established here for this model of the mapping torus of Example 2.48,
printed p. 151. -/
public theorem integer_cover : letI := action s; IsAddQuotientCoveringMap (down s) ℤ := by
  let := action s
  refine ⟨isQuotientMap_quotient_mk', ⟨cstep s⟩, Quotient.eq, ?_⟩
  intro y
  refine ⟨Prod.fst ⁻¹' Ioo (y.1 - 1 / 4) (y.1 + 1 / 4),
    (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
  rintro k ⟨_, ⟨a, ha, rfl⟩, hb⟩; exact time_unique ha hb rfl

private lemma downCover : IsCoveringMap (down s) := by
  let := action s; exact (integer_cover s).isCoveringMap

variable (j : ι)
private abbrev dbl (u : C₁) := 2 • u
private lemma dCov : IsCoveringMap dbl :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap

/- The upper map doubles only the specified coordinate. -/
@[expose] public def up (y : Level ι) : Level ι := by
  classical exact (y.1, Function.update y.2 j (2 • y.2 j))

/- The selected output coordinate. -/
public theorem up_at (y : Level ι) : (up j y).2 j = 2 • y.2 j := by
  classical exact Function.update_self ..

/- All other coordinates are unchanged. -/
public theorem up_off (y : Level ι) {i : ι} (h : i ≠ j) : (up j y).2 i = y.2 i := by
  classical exact Function.update_of_ne h ..

/-- **Doubling a single coordinate is a covering of the real-time product.**

On real time times a product of period-one circles, the map that preserves time and doubles only
the chosen coordinate is a covering, including in an infinite product. No orbit restriction is
needed for this individual map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 6, printed p. 79, poses a shrinking-wedge example.
This upper covering is constructed here, not in the shrinking-wedge exercise. -/
public theorem upper_covering : IsCoveringMap (up j) := by
  classical
  let e := Homeomorph.funSplitAt C₁ j
  let prodCov := dCov.prodMap (Homeomorph.refl ({i : ι // i ≠ j} → C₁)).isCoveringMap
  let h := (prodCov.comp_homeomorph e).homeomorph_comp e.symm
  have f : e.symm ∘ Prod.map dbl id ∘ e = (fun v : ι → C₁ ↦ Function.update v j (dbl (v j))) := by
    funext v; apply e.injective; rw [comp_apply, Homeomorph.apply_symm_apply]; apply Prod.ext
    · simp [e]
    · funext i; change v i.val = Function.update v j (dbl (v j)) i.val
      rw [Function.update_of_ne i.property]
  change IsCoveringMap (e.symm ∘ Prod.map dbl id ∘ e) at h
  rw [f] at h
  exact (Homeomorph.refl ℝ).isCoveringMap.prodMap h

/- First double the coordinate, then pass to the mapping torus. -/
@[expose] public def tower := down s ∘ up j

private lemma top_open : IsOpenMap (tower s j) :=
  (downCover s).isOpenMap.comp (upper_covering j).isOpenMap
private lemma top_cont : Continuous (tower s j) :=
  (downCover s).continuous.comp (upper_covering j).continuous

local notation "Ω" => range (fun k : ℤ ↦ (s ^ k) j)

-- All the open branches of a single ordinary circle-doubling chart, with a common base set.
private structure Arc (x : C₁) where
  U : Set C₁
  mem : x ∈ U
  op : IsOpen U
  P : (dbl ⁻¹' {x}) → Set C₁
  opP (a) : IsOpen (P a)
  inj (a) : (P a).InjOn dbl
  onto (a) : U ⊆ dbl '' P a
  sep {a b u} : u ∈ P a → u ∈ P b → a = b
  exhaust {u} : dbl u ∈ U → ∃ a, u ∈ P a

private lemma arcs (x : C₁) : Nonempty (Arc x) := by
  obtain ⟨hd, U, hx, ho, hpre, H, hH⟩ := dCov x
  let P (i : dbl ⁻¹' {x}) := Subtype.val '' {u : dbl ⁻¹' U | (H u).2 = i}
  refine ⟨⟨U, hx, ho, P, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; apply hpre.isOpenMap_subtype_val
    exact (isOpen_discrete ({i} : Set (dbl ⁻¹' {x}))).preimage (continuous_snd.comp H.continuous)
  · rintro i _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ eq
    exact congrArg Subtype.val (H.injective (Prod.ext
      (Subtype.ext ((hH a).trans (eq.trans (hH b).symm))) (ha.trans hb.symm)))
  · intro i y hy; let a := H.symm (⟨y, hy⟩, i)
    refine ⟨a.val, ⟨a, congrArg Prod.snd (H.apply_symm_apply _), rfl⟩, (hH a).symm.trans ?_⟩
    exact congrArg (fun z : U × (dbl ⁻¹' {x}) ↦ z.1.val) (H.apply_symm_apply _)
  · rintro a b _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have eq : v = u := Subtype.ext hvu; subst v; exact hu.symm.trans hv
  · intro u hu; let a : dbl ⁻¹' U := ⟨u, hu⟩; exact ⟨(H a).2, a, rfl, rfl⟩

private lemma backstep (k : ℤ) (y : Level ι) : step s (-k) (step s k y) = y := by
  rw [← step_add, neg_add_cancel, step_zero]
private lemma stepback (k : ℤ) (y : Level ι) : step s k (step s (-k) y) = y := by
  rw [← step_add, add_neg_cancel, step_zero]
private lemma replace_dbl (v : Level ι) (a : C₁) (ha : dbl a = v.2 j) :
    letI := Classical.decEq ι; up j (v.1, Function.update v.2 j a) = v := by
  classical
  refine Prod.ext rfl ?_; funext i; by_cases hi : i = j
  · subst i; rw [up_at]; simpa using ha
  · rw [up_off j _ hi]; exact Function.update_of_ne hi ..

private lemma finite_cov (hF : (Ω).Finite) : IsCoveringMap (tower s j) := by
  classical
  rintro ⟨z⟩
  let A (i : ι) := (arcs (z.2 i)).some
  let W : Set (Level ι) := Prod.fst ⁻¹' Ioo (z.1 - 1 / 4) (z.1 + 1 / 4) ∩
    ⋂ i ∈ Ω, (fun y : Level ι ↦ y.2 i) ⁻¹' (A i).U
  have wOpen : IsOpen W := (isOpen_Ioo.preimage continuous_fst).inter
    (hF.isOpen_biInter fun i _ ↦ (A i).op.preimage ((continuous_apply i).comp continuous_snd))
  have wz : z ∈ W := ⟨⟨by linarith, by linarith⟩, mem_iInter₂.mpr fun i _ ↦ (A i).mem⟩
  have winj : W.InjOn (down s) := by
    intro a ha b hb eq; obtain ⟨k, hk⟩ := (down_eq s ..).mp eq
    have hk0 := time_unique hb.1 ha.1 (show (k : ℝ) + b.1 = a.1 from congrArg Prod.fst hk)
    subst k; exact hk.symm.trans (step_zero s b)
  let ix (k : ℤ) := (s ^ k) j
  let J := (k : ℤ) × (dbl ⁻¹' {z.2 (ix k)})
  let _ : TopologicalSpace J := ⊥
  have _ : DiscreteTopology J := ⟨rfl⟩
  have _ : Nonempty J := by
    obtain ⟨u, hu⟩ := dCov.surjective (z.2 (ix 0)); exact ⟨⟨0, u, hu⟩⟩
  let S (p : J) : Set (Level ι) := (step s (-p.1) ∘ up j) ⁻¹' W ∩
    (fun u : Level ι ↦ u.2 j) ⁻¹' (A (ix p.1)).P p.2
  have so (p : J) : IsOpen (S p) := (wOpen.preimage ((cstep s _).comp
    (upper_covering j).continuous)).inter (((A _).opP _).preimage ((continuous_apply j).comp
      continuous_snd))
  have drop (k : ℤ) (v : Level ι) : down s (step s (-k) (up j v)) = tower s j v := down_step ..
  have imb (p : J) : tower s j '' S p = down s '' W := by
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hv.1, drop _ _⟩
    · rintro _ ⟨v, hv, rfl⟩
      let t := step s p.1 v
      have hh : t.2 j ∈ (A (ix p.1)).U := mem_iInter₂.mp hv.2 (ix p.1) ⟨p.1, rfl⟩
      obtain ⟨a, ha, he⟩ := (A _).onto p.2 hh
      let w : Level ι := (t.1, Function.update t.2 j a)
      have hw : up j w = t := replace_dbl j t a he
      refine ⟨w, ⟨?_, ?_⟩, ?_⟩
      · change step s (-p.1) (up j w) ∈ W; rw [hw, backstep]; exact hv
      · change Function.update t.2 j a j ∈ (A (ix p.1)).P p.2; simpa using ha
      · change down s (up j w) = down s v; rw [hw]; exact down_step ..
  let tr := IsOpen.trivializationDiscrete (f := tower s j) S (down s '' W)
    ((downCover s).isOpenMap _ wOpen)
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := J)
  refine IsEvenlyCovered.of_trivialization (t := tr ?oi ?ij ?sj ?dj ?ex) ?_
  case oi =>
    intro p V hV; constructor
    · intro h; exact (h.preimage (top_cont s j)).inter (so p)
    · intro h; simpa [image_preimage_inter, imb p, inter_eq_left.mpr hV] using (top_open s j) _ h
  case ij =>
    intro p a ha b hb eq
    have eq₀ := winj ha.1 hb.1 ((drop p.1 a).trans (eq.trans (drop p.1 b).symm))
    have hu : up j a = up j b := by
      simpa only [Function.comp_apply, stepback] using congrArg (step s p.1) eq₀
    have htime := congrArg (fun v : Level ι ↦ v.1) hu
    refine Prod.ext htime ?_; funext i; by_cases e : i = j
    · subst i; apply (A _).inj p.2 ha.2 hb.2
      exact (up_at j a).symm.trans ((congrArg (fun w : Level ι ↦ w.2 j) hu).trans (up_at j b))
    · exact (up_off j a e).symm.trans ((congrArg (fun w : Level ι ↦ w.2 i) hu).trans (up_off j b e))
  case sj => intro p; exact (imb p).ge
  case dj =>
    rintro ⟨k, a⟩ ⟨l, b⟩ hn; apply Set.disjoint_left.mpr; intro v ha hb
    have eq := winj ha.1 hb.1 ((drop k v).trans (drop l v).symm)
    have et : (-(k : ℝ)) + v.1 = (-(l : ℝ)) + v.1 := by
      simpa only [Int.cast_neg] using
        (show ((-k : ℤ) : ℝ) + v.1 = ((-l : ℤ) : ℝ) + v.1 from congrArg Prod.fst eq)
    have ee : k = l := by exact_mod_cast neg_injective (add_right_cancel et)
    subst l; have hab : a = b := (A (ix k)).sep ha.2 hb.2; subst b; exact hn rfl
  case ex =>
    rintro v ⟨w, hw, he⟩; obtain ⟨k, hk⟩ := (down_eq s (up j v) w).mp he.symm
    have hh : 2 • (v.2 j) ∈ (A (ix k)).U := by
      rw [← up_at, ← hk]; exact mem_iInter₂.mp hw.2 (ix k) ⟨k, rfl⟩
    obtain ⟨a, ha⟩ := (A _).exhaust hh
    refine mem_iUnion.mpr ⟨⟨k, a⟩, ?_, ha⟩; change step s (-k) (up j v) ∈ W
    rw [← hk, backstep]; exact hw
  exact ⟨z, wz, rfl⟩

private lemma closedChart {D B F : Type*} [TopologicalSpace D] [TopologicalSpace B]
    [TopologicalSpace F] [DiscreteTopology F] {p : D → B} {U : Set B}
    (H : p ⁻¹' U ≃ₜ U × F) (hH : ∀ e, (H e).1.val = p e.val) (l : C(I, D))
    (hl : ∀ t, p (l t) ∈ U) (he : p (l 1) = p (l 0)) : l 1 = l 0 := by
  let path : C(I, p ⁻¹' U) := ⟨fun t ↦ ⟨l t, hl t⟩, l.continuous.subtype_mk _⟩
  have hc : Continuous (fun t ↦ (H (path t)).2) :=
    continuous_snd.comp (H.continuous.comp path.continuous)
  have hh := ((IsLocallyConstant.iff_continuous _).mpr hc).apply_eq_of_preconnectedSpace 1 0
  exact congrArg Subtype.val (H.injective (Prod.ext (Subtype.ext
    ((hH (path 1)).trans (he.trans (hH (path 0)).symm))) hh))

private def pulse (i : ι) (a : C₁) (r : ι) : C₁ := by classical exact if r = i then a else 0
private lemma pulse_at (i : ι) (a : C₁) : pulse i a i = a := by simp [pulse]
private lemma half_ne : (↑(1/2 : ℝ) : C₁) ≠ 0 := by
  intro h; obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  have hr : (k : ℝ) * 2 = 1 := by rw [zsmul_eq_mul, mul_one] at hk; linarith
  have : k * 2 = (1 : ℤ) := by exact_mod_cast hr
  omega
private def circuit (i : ι) (t : I) : Level ι := (0, pulse i (↑(t : ℝ)))
private def halfway (j : ι) (k : ℤ) : C(I, Level ι) := by
  classical
  refine ⟨fun t ↦ ((k : ℝ), pulse j (↑((t : ℝ) / 2))), continuous_const.prodMk
    (continuous_pi fun r ↦ ?_)⟩
  by_cases h : r = j
  · subst r; simp only [pulse_at]; fun_prop
  · simp only [pulse, h, ite_false]; exact continuous_const
private lemma half_proj (k : ℤ) (t : I) :
    up j (halfway j k t) = step s k (circuit ((s ^ k) j) t) := by
  classical
  apply Prod.ext
  · change (k : ℝ) = (k : ℝ) + 0; rw [add_zero]
  · funext i; by_cases h : i = j
    · subst i; rw [up_at]; change 2 • pulse j (↑((t : ℝ) / 2)) j = pulse ((s ^ k) j) (↑(t : ℝ)) _
      rw [pulse_at, pulse_at, ← AddCircle.coe_nsmul]; congr 1; simp [nsmul_eq_mul]; ring
    · rw [up_off j _ h]; change pulse j _ i = pulse ((s ^ k) j) _ ((s ^ k) i)
      have hh : (s ^ k) i ≠ (s ^ k) j := (s ^ k).injective.ne h
      simp [pulse, h, hh]
private lemma circAt (i : ι) : circuit i 1 = circuit i 0 := by
  refine Prod.ext rfl ?_; funext r; by_cases h : r = i <;>
    simp [circuit, pulse, h, AddCircle.coe_period]

/-- **Every neighborhood detects a moving lift when the doubled coordinate has infinite orbit.**

Suppose the orbit of the doubled coordinate under the index permutation is infinite. In every
open neighborhood of the time-zero all-zero configuration there is a loop at that point with an
actual continuous lift through the composite whose endpoints differ. The starting lift may depend
on the neighborhood.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 6, printed p. 79, poses a shrinking-wedge example.
The shrinking-wedge example in Exercise 6 is different; this neighborhood obstruction for a
coordinate-permutation tower is derived here. -/
public theorem escaping_lift (h : (Ω).Infinite) {U : Set (Base s)} (hU : IsOpen U)
    (hz : down s (0, 0) ∈ U) : ∃ l : C(I, Level ι), (∀ t, tower s j (l t) ∈ U) ∧
      tower s j (l 1) = tower s j (l 0) ∧ tower s j (l 0) = down s (0, 0) ∧ l 1 ≠ l 0 := by
  classical
  let embed (v : ι → C₁) := down s (0, v)
  have hopen : IsOpen (embed ⁻¹' U) := hU.preimage
    ((downCover s).continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨A, V, hV, hAV⟩ := isOpen_pi_iff.mp hopen 0 hz
  obtain ⟨i, hi, hiA⟩ := h.exists_notMem_finset A
  obtain ⟨k, rfl⟩ := hi
  let l := halfway j k
  have hp' (t : I) : tower s j (l t) = down s (circuit ((s ^ k) j) t) :=
    (congrArg (down s) (half_proj s j k t)).trans (down_step s ..)
  refine ⟨l, ?_, (hp' 1).trans ((congrArg (down s) (circAt _)).trans (hp' 0).symm), ?_, ?_⟩
  · intro t; rw [hp']; apply hAV; intro i hi
    have hh : i ≠ (s ^ k) j := fun he ↦ hiA (he ▸ (show i ∈ A from hi) : (s ^ k) j ∈ A)
    simpa [pulse, hh] using (hV i hi).2
  · rw [hp']; apply congrArg (down s); refine Prod.ext rfl ?_; funext r; simp [circuit, pulse]
  · intro he
    have he' := congrArg (fun w : Level ι ↦ w.2 j) he
    change pulse j (↑((1 : ℝ) / 2)) j = pulse j (↑((0 : ℝ) / 2)) j at he'
    rw [pulse_at, pulse_at, zero_div, AddCircle.coe_zero] at he'; exact half_ne he'

/-- **A permutation tower is a covering exactly when the doubled coordinate has finite orbit.**

Give $P=(\mathbb R/\mathbb Z)^I$ the product topology. On $\mathbb R\times P$, let $q$ be the
orbit projection for the integer action $k\cdot(t,x)=(t+k,x\circ s^k)$. Let $p_j$ preserve time
and double only coordinate $j$. Then $q\circ p_j$ is a covering if and only if the orbit
$\{s^k(j):k\in\mathbb Z\}$ is finite. Neither $I$ nor the order of $s$ has to be finite.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 6, printed p. 79, poses a shrinking-wedge example.
The exact finite-orbit criterion is derived here for the mapping-torus tower and is not asserted
in the shrinking-wedge exercise. -/
public theorem covering_iff : IsCoveringMap (tower s j) ↔ (Ω).Finite := by
  refine ⟨fun hp ↦ by_contra fun hn ↦ ?_, finite_cov s j⟩
  obtain ⟨hd, U, hz, hU, _, H, hH⟩ := hp (down s (0, 0))
  obtain ⟨l, hl, he, _, hn'⟩ := escaping_lift s j hn hU hz
  exact hn' (closedChart H hH l hl he)

private def upFib (v : Level ι) : (up j) ⁻¹' {v} ≃ dbl ⁻¹' {v.2 j} := by
  classical
  let ev (y : (up j) ⁻¹' {v}) : dbl ⁻¹' {v.2 j} := ⟨y.val.2 j, (up_at j _).symm.trans
    (congrArg (fun w : Level ι ↦ w.2 j) y.property)⟩
  refine ⟨ev, fun a ↦ ⟨(v.1, update v.2 j a.val), replace_dbl j v a.val a.property⟩, ?_, ?_⟩
  · intro y; apply Subtype.ext; apply Prod.ext
    · exact (congrArg Prod.fst (show up j y.val = v from y.property)).symm
    · funext i; by_cases h : i = j
      · subst i; exact update_self ..
      · rw [show (v.1, update v.2 j (ev y).val).2 i = v.2 i from update_of_ne h ..]
        exact (congrArg (fun w : Level ι ↦ w.2 i) (show up j y.val = v from y.property)).symm.trans
          (up_off j _ h)
  · intro a; apply Subtype.ext; exact update_self ..

/-- **The upper coordinate-doubling cover has exactly two sheets.**

Every point of real time times the full product of circles has exactly two inverse images under
the upper map. Only the chosen circle coordinate can differ in the inverse image.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 6, printed p. 79, poses a shrinking-wedge example.
The two-sheet count here concerns the derived coordinate model, not the upper cover of the
shrinking wedge. -/
public theorem upper_sheets (v : Level ι) : Nat.card ((up j) ⁻¹' {v}) = 2 := by
  let x := CyclicWedgeCover.baseCircle () (v.2 j)
  let P := CyclicWedgeCover.projection () 2
  let e : (dbl ⁻¹' {v.2 j}) ≃ (P ⁻¹' {x}) := {
    toFun a := ⟨CyclicWedgeCover.circlePoint () 2 a.val, Subtype.ext (Prod.ext a.property rfl)⟩
    invFun a := ⟨a.val.val.1, congrArg (fun t : CyclicWedgeCover.base () ↦ t.val.1) a.property⟩
    left_inv _ := rfl
    right_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))) }
  exact (Nat.card_congr ((upFib j v).trans e)).trans (CyclicWedgeCover.sheets () 2 x)

/-- **Paths lift uniquely through the permutation tower even when it is not a covering.**

For every path in the permutation mapping torus and every point of its composite fiber over the
initial endpoint, there is a unique continuous lift with that initial value. This holds
regardless of the orbit of the doubled coordinate.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 6, printed p. 79, poses a shrinking-wedge example.
Exercise 6 notes unique path lifting for compositions of two coverings. The assertion here
specializes it to this tower; it does not assert that its composite is a covering. -/
public theorem uniqueLift (c : C(I, Base s)) (v : Level ι) (h₀ : c 0 = tower s j v) :
    ∃! l : C(I, Level ι), tower s j ∘ l = c ∧ l 0 = v := by
  let a := (downCover s).liftPath c (up j v) h₀
  have ha : a 0 = up j v := (downCover s).liftPath_zero ..
  let b := (upper_covering j).liftPath a v ha
  have hb : up j ∘ b = a := (upper_covering j).liftPath_lifts ..
  refine ⟨b, ⟨?_, (upper_covering j).liftPath_zero ..⟩, ?_⟩
  · change (down s ∘ up j) ∘ b = c; rw [comp_assoc, hb]; exact (downCover s).liftPath_lifts ..
  · rintro l ⟨hl, hz⟩; apply ((upper_covering j).eq_liftPath_iff' ha).mpr; refine ⟨?_, hz⟩
    let low : C(I, Level ι) := ⟨up j ∘ l, (upper_covering j).continuous.comp l.continuous⟩
    exact congrArg DFunLike.coe (((downCover s).eq_liftPath_iff' h₀).mpr
      (show down s ∘ low = c ∧ low 0 = up j v from ⟨hl, congrArg (up j) hz⟩))

/- The bilateral shift of the integer indices. -/
public abbrev shift := Equiv.addRight (1 : ℤ)

private lemma shift_pow (k r : ℤ) : (shift ^ k) r = r + k := by
  induction k using Int.induction_on generalizing r with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; change (r + 1) + _ = _; omega
  | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; change (r - 1) + _ = _; omega

/-- **The bilateral shift tower has a noncovering composite.**

For the circle product indexed by the integers, choose the shift by one and double any one
coordinate in the upper map. Both maps are coverings with path-connected domains, but their
composite to the shift mapping torus is not a covering.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Exercise 6, printed p. 79, poses a shrinking-wedge example.
Exercise 6 asks for the shrinking-wedge counterexample. The shift-tower counterexample here
follows from the derived finite-orbit criterion. -/
public theorem shift_not_covering (j : ℤ) : ¬ IsCoveringMap (tower shift j) := by
  intro h; have hf := (covering_iff shift j).mp h
  exact (Set.infinite_range_of_injective (f := fun k : ℤ ↦ (shift ^ k) j)
    (fun a b he ↦ by simpa only [shift_pow, add_right_inj] using he)) hf

end OrbitTower
