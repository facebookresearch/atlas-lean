/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Separation.PerfectlyNormal
import Mathlib.Topology.Order.ProjIcc

/-!
# Homotopy groups of a tower of fibrations

The inverse limit has the subspace topology on compatible points in the product. The
comparison takes the homotopy class of a cube to its classes under all coordinate projections.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.3,
  Proposition 4.67, pp. 410–411. Page numbers here are those of that edition.
-/

public noncomputable section

open Set ContinuousMap CategoryTheory Topology Filter GenLoop HomotopyGroup
open scoped unitInterval Topology.Homotopy MonoidalCategory
universe u
namespace HomotopyGroup.FibrationTower

-- Compatible choices exist even when a finite initial segment is not surjective: lift
-- from the first good stage upwards, then project down through the omitted segment.
private theorem choices {A : ℕ → Type*} (p : ∀ n, A (n + 1) → A n) (hA : ∀ n, Nonempty (A n))
    (N : ℕ) (h : ∀ n ≥ N, Function.Surjective (p n)) :
    ∃ a : ∀ n, A n, ∀ n, p n (a (n + 1)) = a n := by
  induction N generalizing A with
  | zero =>
    let a : ∀ n, A n := Nat.rec (Classical.choice (hA 0)) (fun n x ↦ (h n (Nat.zero_le _) x).choose)
    exact ⟨a, fun n ↦ (h n (Nat.zero_le _) (a n)).choose_spec⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih (A := fun n ↦ A (n + 1)) (fun n ↦ p (n + 1)) (fun n ↦ hA (n + 1))
      (fun n hn ↦ h (n + 1) (by omega))
    refine ⟨(fun | 0 => p 0 (a 0) | n + 1 => a n), ?_⟩
    rintro (_ | n)
    · rfl
    · exact ha n

-- Any continuous reparametrization speed can fall to zero on tracks that are constant.
-- Continuity there uses compactness of the whole time interval, not division by zero.
private theorem fixed_lift {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B))
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (TopCat.ι₀ (X := W)) (TopCat.ofHom p))
    {W : Type} [TopologicalSpace W] [PerfectlyNormalSpace W] (S : Set W) (hS : IsClosed S)
    (g : C(W, E)) (H : C(I × W, B)) (h₀ : ∀ w, p (g w) = H (0, w))
    (hfix : ∀ w ∈ S, ∀ t, H (t, w) = H (0, w)) :
    ∃ L : C(I × W, E), (∀ w, L (0, w) = g w) ∧ (∀ z, p (L z) = H z) ∧
      ∀ w ∈ S, ∀ t, L (t, w) = g w := by
  obtain ⟨f, he, hI⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp
    (inferInstance : PerfectlyNormalSpace W) S hS
  let d : C(W, I) := ⟨fun w ↦ ⟨f w, hI w⟩, f.continuous.subtype_mk _⟩
  let speed (z : I × W) : I := projIcc 0 1 zero_le_one ((z.1 : ℝ) / f z.2)
  have cont : Continuous (fun z ↦ H (speed z, z.2)) := by
    apply continuous_iff_continuousAt.mpr; intro z
    by_cases h : f z.2 = 0
    · have hz : z.2 ∈ S := he ▸ h
      apply continuousAt_def.mpr; intro O hO
      obtain ⟨U, hUO, hU, hmem⟩ := mem_nhds_iff.mp hO
      have hbase : H (0, z.2) ∈ U := hfix z.2 hz (speed z) ▸ hmem
      obtain ⟨T, V, _, hV, hT, hzV, hTV⟩ := generalized_tube_lemma (isCompact_univ (X := I))
        (isCompact_singleton (x := z.2)) (hU.preimage H.continuous) (fun a ha ↦ by
          obtain ⟨t, w⟩ := a; obtain rfl : w = z.2 := ha.2; change H (t, z.2) ∈ U
          rw [hfix _ hz t]; exact hbase)
      filter_upwards [continuous_snd.continuousAt (hV.mem_nhds (hzV rfl))] with y hy
      exact hUO (hTV ⟨hT (mem_univ (speed y)), hy⟩)
    · exact H.continuous.continuousAt.comp (x := z) <| ContinuousAt.prodMk
        (continuous_projIcc.continuousAt.comp <|
          (continuous_subtype_val.comp continuous_fst).continuousAt.div
          (f.continuous.comp continuous_snd).continuousAt h) continuous_snd.continuousAt
  let K : C(I × W, B) := ⟨_, cont⟩
  let W' := TopCat.of (ULift.{u} W)
  let a : W' ⟶ TopCat.of E := TopCat.ofHom (g.comp ⟨Homeomorph.ulift, Homeomorph.ulift.continuous⟩)
  let b : W' ⊗ TopCat.I ⟶ TopCat.of B := TopCat.ofHom <| K.comp
    ⟨fun z ↦ (TopCat.I.homeomorph z.2, z.1.down),
      (TopCat.I.homeomorph.continuous.comp continuous_snd).prodMk
        (continuous_uliftDown.comp continuous_fst)⟩
  have sq : CommSq a TopCat.ι₀ (TopCat.ofHom p) b := ⟨ConcreteCategory.hom_ext _ _ fun w ↦ by
    change p (g w.down) = H (speed (0, w.down), w.down)
    simpa [speed] using h₀ w.down⟩
  have := hp W'
  let J : C(I × W, E) := sq.lift.hom.comp ⟨fun z ↦ (ULift.up z.2, TopCat.I.homeomorph.symm z.1),
    (continuous_uliftUp.comp continuous_snd).prodMk
      (TopCat.I.homeomorph.symm.continuous.comp continuous_fst)⟩
  have ini (w : W) : J (0, w) = g w := ConcreteCategory.congr_hom sq.fac_left (ULift.up w)
  have proj (t : I) (w : W) : p (J (t, w)) = H (speed (t, w), w) :=
    ConcreteCategory.congr_hom sq.fac_right (ULift.up w, TopCat.I.homeomorph.symm t)
  let L : C(I × W, E) := J.comp ⟨fun z ↦ (z.1 * d z.2, z.2),
    ((continuous_subtype_val.comp continuous_fst).mul (f.continuous.comp continuous_snd)
      |>.subtype_mk _).prodMk continuous_snd⟩
  have val (t : I) (w : W) : L (t, w) = J (t * d w, w) := rfl
  refine ⟨L, (fun w ↦ by rw [val, zero_mul, ini]), ?_, ?_⟩
  · rintro ⟨t, w⟩; rw [val, proj]; by_cases h : f w = 0
    · have hw : w ∈ S := he ▸ h; exact (hfix w hw _).trans (hfix w hw t).symm
    · change H (projIcc 0 1 _ (((t : ℝ) * f w) / f w), w) = _
      rw [mul_div_cancel_right₀ _ h, projIcc_val]
  · intro w hw t; have h : d w = 0 := Subtype.ext (show w ∈ f ⁻¹' {0} from he ▸ hw)
    rw [val, h, mul_zero, ini]

private theorem closed_boundary (k : ℕ) : IsClosed (Cube.boundary (Fin k)) := by
  have eq : Cube.boundary (Fin k) = ⋃ i : Fin k, (fun u : I^Fin k ↦ u i) ⁻¹' ({0, 1} : Set I) := by
    ext u; simp [Cube.boundary]
  rw [eq]; exact isClosed_iUnion_of_finite fun i ↦
    (((finite_singleton (1 : I)).insert 0).isClosed.preimage (continuous_apply i))

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] (p : ∀ n, C(X (n + 1), X n))

-- The strict inverse limit carries the product subspace topology.
abbrev Limit := {a : ∀ n, X n // ∀ n, p n (a (n + 1)) = a n}
@[expose] def coord (n : ℕ) : C(Limit p, X n) :=
  ⟨fun x ↦ x.val n, (continuous_apply n).comp continuous_subtype_val⟩

variable (x : Limit p)
-- Compatible stage classes; in degree zero no group law is used.
abbrev Classes (k : ℕ) := {a : ∀ n, π_ k (X n) (x.val n) //
  ∀ n, mapOfEq (p n) (x.2 n) (a (n + 1)) = a n}

@[expose] def comparison (k : ℕ) (a : π_ k (Limit p) x) : Classes p x k :=
  ⟨fun n ↦ mapOfEq (coord p n) rfl a, fun n ↦ by
    induction a using Quotient.inductionOn with | h v => ?_
    apply congrArg Quotient.mk'; exact GenLoop.ext _ _ fun u ↦ (v u).2 n⟩

-- This also fixes the map on representatives independently of the choice of strictifications.
theorem comparison_mk (k : ℕ) (v : Ω^ (Fin k) (Limit p) x) (n : ℕ) :
    (comparison p x k ⟦v⟧).val n = ⟦GenLoop.mapOfEq (coord p n) rfl v⟧ := rfl

variable (hp : ∀ n (W : TopCat.{u}), HasLiftingProperty (TopCat.ι₀ (X := W)) (TopCat.ofHom (p n)))

include hp in
/-- **Homotopy classes in a fibration tower lift to the inverse limit.** For a sequence of
fibrations with compatible basepoints and any $k\ge 0$, every compatible sequence of classes
in the $k$th homotopy sets of the stages is represented by a single class in the $k$th
homotopy set of the inverse limit. The comparison is induced by the coordinate projections.
In degree zero the sets are path components.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Proposition 4.67, pp. 410–411, surjectivity assertion. -/
theorem comparison_surjective (k : ℕ) : Function.Surjective (comparison p x k) := by
  intro a
  let A (n : ℕ) := {v : Ω^ (Fin k) (X n) (x.val n) // (Quotient.mk _ v : π_ k _ _) = a.val n}
  let step (n : ℕ) (v : A (n + 1)) : A n := ⟨GenLoop.mapOfEq (p n) (x.2 n) v.val,
    (congrArg (mapOfEq (p n) (x.2 n)) v.2).trans (a.2 n)⟩
  have hs (n) : Function.Surjective (step n) := by
    intro v; let w := (a.val (n + 1)).out
    have hw : (Quotient.mk _ w : π_ k _ _) = a.val (n + 1) := Quotient.out_eq _
    have eq := (congrArg (mapOfEq (p n) (x.2 n)) hw).trans ((a.2 n).trans v.2.symm)
    obtain ⟨H⟩ := (Quotient.exact eq : GenLoop.Homotopic (GenLoop.mapOfEq (p n) (x.2 n) w) v.val)
    obtain ⟨L, h₀, hL, hs⟩ := fixed_lift (p n) (hp n) _ (closed_boundary k) w.val
      H.toHomotopy.toContinuousMap
      (fun u ↦ (H.apply_zero u).symm) (fun u hu t ↦ (H.prop' t u hu).trans (H.apply_zero u).symm)
    let w' : Ω^ (Fin k) (X (n + 1)) (x.val (n + 1)) :=
      ⟨L.curry 1, fun u hu ↦ (hs u hu 1).trans (w.2 u hu)⟩
    have rel : GenLoop.Homotopic w w' := ⟨⟨⟨L, h₀, fun _ ↦ rfl⟩, fun t u hu ↦ hs u hu t⟩⟩
    exact ⟨⟨w', (Quotient.sound rel).symm.trans hw⟩,
      Subtype.ext (GenLoop.ext _ _ fun u ↦ (hL (1, u)).trans (H.apply_one u))⟩
  obtain ⟨l, hl⟩ := choices step (fun n ↦ ⟨⟨_, Quotient.out_eq (a.val n)⟩⟩) 0 (fun n _ ↦ hs n)
  let v : Ω^ (Fin k) (Limit p) x := ⟨⟨fun u ↦ ⟨fun n ↦ (l n).val u, fun n ↦
    congrArg (fun w : A n ↦ w.val u) (hl n)⟩,
    (continuous_pi fun n ↦ (l n).val.val.continuous).subtype_mk _⟩,
    fun u hu ↦ Subtype.ext (funext fun n ↦ (l n).val.2 u hu)⟩
  refine ⟨⟦v⟧, Subtype.ext (funext fun n ↦ ?_)⟩
  exact (congrArg Quotient.mk' (GenLoop.ext _ _ fun _ ↦ rfl)).trans (l n).2

section Paths
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (f : C(E, B))
    {e : E} {b : B} (h : f e = b) {k : ℕ}
local notation "G(" k ", " E ", " e ")" => GenLoop (Fin k) E e

private def push : C(G(k, E, e), G(k, B, b)) :=
  ⟨GenLoop.mapOfEq f h, ((continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

-- Slice the first coordinate with the existing loop-space homeomorphism, then reindex the
-- remaining coordinates. Surjectivity one degree higher corrects a loop of representatives.
private theorem lift_loop_class
    (onto : Function.Surjective (mapOfEq (N := Fin (k + 1)) f h))
    (d : Path (push f h (GenLoop.const : G(k, E, e))) (push f h GenLoop.const)) :
    ∃ l : Path (GenLoop.const : G(k, E, e)) GenLoop.const,
      (l.map (push f h).continuous).Homotopic d := by
  let j : Fin (k + 1) := 0
  let ix := (finSuccAboveEquiv j).symm
  let eb := GenLoop.congr b ix
  let ee := GenLoop.congr e ix
  have hc : push f h (GenLoop.const : G(k, E, e)) = GenLoop.const := GenLoop.ext _ _ fun _ ↦ h
  let d' := (d.cast hc.symm hc.symm).map eb.symm.continuous
  let w := fromLoop j (d'.cast (by rfl) (by rfl))
  obtain ⟨a, ha⟩ := onto (⟦w⟧ : π_ (k + 1) B b)
  induction a using Quotient.inductionOn with | h a => ?_
  let l := (toLoop j a).map ee.continuous
  have rel := (homotopicTo j (Quotient.exact ha : GenLoop.Homotopic (GenLoop.mapOfEq f h a) w)).map
    ⟨eb, eb.continuous⟩
  have hr := rel.pathCast hc hc
  refine ⟨l, ?_⟩
  convert hr using 1
  · apply Path.ext; funext t; exact GenLoop.ext _ _ fun _ ↦ rfl
  · apply Path.ext; funext t
    change d t = eb (toLoop j w t)
    rw [show toLoop j w = _ from to_from j (d'.cast (by rfl) (by rfl))]
    exact (eb.apply_symm_apply (d t)).symm

-- Make a path of based cubes project *exactly* to a prescribed path. The given endpoints
-- are not changed when the homotopy of paths is lifted.
private theorem lift_path
    (hf : ∀ W : TopCat.{u}, HasLiftingProperty (TopCat.ι₀ (X := W)) (TopCat.ofHom f))
    (onto : Function.Surjective (mapOfEq (N := Fin (k + 1)) f h)) {v : G(k, E, e)}
    (init : Path GenLoop.const v) (goal : Path (push f h GenLoop.const) (push f h v)) :
    ∃ l : Path GenLoop.const v, l.map (push f h).continuous = goal := by
  let a := init.map (push f h).continuous
  obtain ⟨q, hq⟩ := lift_loop_class f h onto (goal.trans a.symm)
  let m := q.trans init
  have rel : (m.map (push f h).continuous).Homotopic goal := by
    rw [Path.map_trans]
    exact (hq.hcomp (Path.Homotopic.refl a)).trans <|
      (Path.Homotopic.trans_assoc goal a.symm a).trans <|
      ((Path.Homotopic.refl goal).hcomp (Path.Homotopic.symm_trans a)).trans
        (Path.Homotopic.trans_refl goal)
  obtain ⟨K⟩ := rel
  let W := I × (I^Fin k)
  let S : Set W := {z | z.1 ∈ ({0, 1} : Set I) ∨ z.2 ∈ Cube.boundary (Fin k)}
  have hS : IsClosed S :=
    (((finite_singleton (1 : I)).insert 0).isClosed.preimage continuous_fst).union
    ((closed_boundary k).preimage continuous_snd)
  let ini : C(W, E) := ⟨fun z ↦ m z.1 z.2,
    continuous_eval.comp ((continuous_subtype_val.comp (m.continuous.comp continuous_fst)).prodMk
      continuous_snd)⟩
  let H : C(I × W, B) := ⟨fun z ↦ K (z.1, z.2.1) z.2.2, continuous_eval.comp
    ((continuous_subtype_val.comp (K.continuous.comp (continuous_fst.prodMk continuous_snd.fst)))
      |>.prodMk continuous_snd.snd)⟩
  obtain ⟨L, h₀, hL, hw⟩ := fixed_lift f hf S hS ini H
    (fun z ↦ (congrArg (fun w : G(k, B, b) ↦ w z.2) (K.apply_zero z.1)).symm) (by
      rintro ⟨t, u⟩ (ht | hu) s
      · exact congrArg (fun w : G(k, B, b) ↦ w u) ((K.eq_fst s ht).trans (K.eq_fst 0 ht).symm)
      · exact (GenLoop.boundary _ _ hu).trans (GenLoop.boundary _ _ hu).symm)
  let z := (L.curry 1).curry
  let l : Path (GenLoop.const : G(k, E, e)) v := {
    toFun t := ⟨z t, fun u hu ↦ (hw (t, u) (Or.inr hu) 1).trans (GenLoop.boundary _ u hu)⟩
    continuous_toFun := z.continuous.subtype_mk _
    source' := GenLoop.ext _ _ fun u ↦ (hw (0, u) (Or.inl (.inl rfl)) 1).trans
      (congrArg (fun w : G(k, E, e) ↦ w u) m.source)
    target' := GenLoop.ext _ _ fun u ↦ (hw (1, u) (Or.inl (.inr rfl)) 1).trans
      (congrArg (fun w : G(k, E, e) ↦ w u) m.target) }
  exact ⟨l, Path.ext (funext fun t ↦ GenLoop.ext _ _ fun u ↦ (hL (1, t, u)).trans
    (congrArg (fun w : G(k, B, b) ↦ w u) (K.apply_one t)))⟩
end Paths

-- The inverse limit of groups, with its coordinatewise product and inverse.
@[expose] def compatibleSubgroup (k : ℕ) : Subgroup (∀ n, π_ (k + 1) (X n) (x.val n)) where
  carrier := {a | ∀ n, mapOfEqMonoidHom (p n) (x.2 n) (a (n + 1)) = a n}
  one_mem' n := map_one _
  mul_mem' {a b} ha hb n := by
    change mapOfEqMonoidHom _ _ (a (n + 1) * b (n + 1)) = a n * b n
    rw [map_mul, ha, hb]
  inv_mem' {a} ha n := by change mapOfEqMonoidHom _ _ (a (n + 1))⁻¹ = (a n)⁻¹; rw [map_inv, ha]

@[expose] def comparisonHom (k : ℕ) : π_ (k + 1) (Limit p) x →* compatibleSubgroup p x k where
  toFun a := ⟨(comparison p x (k + 1) a).val, (comparison p x (k + 1) a).2⟩
  map_one' := Subtype.ext (funext fun n ↦ (mapOfEqMonoidHom (coord p n) (x := x) rfl).map_one)
  map_mul' a b := Subtype.ext (funext fun n ↦
    (mapOfEqMonoidHom (coord p n) (x := x) rfl).map_mul a b)

include hp in
private theorem constant_of_components (k : ℕ) (N : ℕ)
    (onto : ∀ n ≥ N, Function.Surjective (mapOfEq (N := Fin (k + 1)) (p n) (x.2 n)))
    (v : Ω^ (Fin k) (Limit p) x) (hn : ∀ n, (comparison p x k ⟦v⟧).val n = ⟦GenLoop.const⟧) :
    GenLoop.Homotopic GenLoop.const v := by
  let w n := GenLoop.mapOfEq (coord p n) (x := x) rfl v
  let P n := Path (GenLoop.const : Ω^ (Fin k) (X n) (x.val n)) (w n)
  have ne (n) : Nonempty (P n) := by
    obtain ⟨H⟩ := (Quotient.exact (hn n).symm : GenLoop.Homotopic GenLoop.const (w n))
    exact ⟨{ toFun t := ⟨H.toHomotopy.curry t, fun u hu ↦ H.prop' t u hu⟩,
             continuous_toFun := H.toHomotopy.curry.continuous.subtype_mk _,
             source' := GenLoop.ext _ _ (H.apply_zero), target' := GenLoop.ext _ _ (H.apply_one) }⟩
  let f n := push (k := k) (p n) (x.2 n)
  have ec n : GenLoop.const = f n GenLoop.const := GenLoop.ext _ _ fun _ ↦ (x.2 n).symm
  have ew n : w n = f n (w (n + 1)) := GenLoop.ext _ _ fun u ↦ ((v u).2 n).symm
  let bond (n : ℕ) (l : P (n + 1)) : P n := (l.map (f n).continuous).cast (ec n) (ew n)
  have hb n (hn : N ≤ n) : Function.Surjective (bond n) := by
    intro l
    obtain ⟨a, ha⟩ := lift_path (p n) (x.2 n) (hp n) (onto n hn) (Classical.choice (ne (n + 1)))
      (l.cast (ec n).symm (ew n).symm)
    exact ⟨a, Path.ext (funext fun t ↦
      congrArg (fun q : Path (f n GenLoop.const) (f n (w (n + 1))) ↦ q t) ha)⟩
  obtain ⟨l, hl⟩ := choices bond ne N hb
  let l' (n : ℕ) : Path GenLoop.const (w n) := l n
  let H : C(I × (I^Fin k), Limit p) := ⟨fun z ↦ ⟨fun n ↦ l' n z.1 z.2,
    fun n ↦ congrArg (fun q : Path GenLoop.const (w n) ↦ q z.1 z.2) (hl n)⟩,
    (continuous_pi fun n ↦ continuous_eval.comp
      (((continuous_subtype_val.comp (l' n).continuous).comp
      continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  exact ⟨⟨⟨H, fun u ↦ Subtype.ext (funext fun n ↦
      congrArg (fun q ↦ (q : Ω^ (Fin k) (X n) (x.val n)) u) (l' n).source),
    fun u ↦ Subtype.ext (funext fun n ↦
      congrArg (fun q ↦ (q : Ω^ (Fin k) (X n) (x.val n)) u) (l' n).target)⟩,
    fun t u hu ↦ Subtype.ext (funext fun n ↦ GenLoop.boundary (l' n t) u hu)⟩⟩

include hp in
/-- **The inverse-limit comparison is an isomorphism under eventual surjectivity.** For a
sequence of fibrations with compatible basepoints, let $i\ge1$. If each bonding map sufficiently
far along the tower is surjective on $\pi_{i+1}$, the coordinate projections induce a group
isomorphism from $\pi_i$ of the inverse limit to the inverse limit of the $\pi_i$ of the stages.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Proposition 4.67, pp. 410–411. -/
theorem comparisonHom_bijective (k : ℕ) (h : ∃ N, ∀ n ≥ N, Function.Surjective
    (mapOfEqMonoidHom (N := Fin (k + 2)) (p n) (x.2 n))) :
    Function.Bijective (comparisonHom p x k) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨(injective_iff_map_eq_one _).2 ?_, ?_⟩
  · intro c; induction c using Quotient.inductionOn with | h v => ?_
    intro hv; apply Quotient.sound
    exact (constant_of_components p x hp (k + 1) N hN v
      (fun n ↦ congrArg (fun a : compatibleSubgroup p x k ↦ a.val n) hv)).symm
  · exact comparison_surjective p x hp (k + 1)

include hp in
/-- **Paths between compatible points can be detected stage by stage.** In a tower of
fibrations, fix two points $y, z$ of the inverse limit. Suppose the maps on fundamental
groups based at the coordinates of $y$ are surjective from some stage onwards. Then $y$ and
$z$ lie in the same path component of the inverse limit exactly when their projections lie
in the same path component at every stage.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Proposition 4.67, pp. 410–411, in degree zero. The basepoints in the
surjectivity condition here belong to the component being tested. -/
theorem joined_iff (y z : Limit p) (h : ∃ N, ∀ n ≥ N, Function.Surjective
    (mapOfEqMonoidHom (N := Fin 1) (p n) (y.2 n))) :
    Joined y z ↔ ∀ n, Joined (y.val n) (z.val n) := by
  refine ⟨fun hy n ↦ hy.map (coord p n).continuous, fun hy ↦ ?_⟩
  obtain ⟨N, hN⟩ := h
  let v : Ω^ (Fin 0) (Limit p) y := ⟨.const _ z, fun _ ⟨i, _⟩ ↦ i.elim0⟩
  have hn n : (comparison p y 0 ⟦v⟧).val n = ⟦GenLoop.const⟧ := by
    obtain ⟨γ⟩ := hy n
    apply Quotient.sound
    exact ⟨{ toFun tx := γ.symm tx.1, continuous_toFun := γ.symm.continuous.comp continuous_fst,
             map_zero_left := fun _ ↦ γ.symm.source, map_one_left := fun _ ↦ γ.symm.target,
             prop' := fun _ _ ⟨i, _⟩ ↦ i.elim0 }⟩
  obtain ⟨K⟩ := constant_of_components p y hp 0 N hN v hn
  exact ⟨K.toHomotopy.evalAt 0⟩

end HomotopyGroup.FibrationTower
