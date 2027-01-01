/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Fibers of fibrations with contractible total space

For a chosen starting point in the total space, lifting a loop and evaluating at its end
gives the map back to the fiber. The two inverse homotopies need neither a stationary
contraction nor a regular lifting function. Paths have the compact-open topology.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Proposition
  4.66 and its proof, p. 408; all-space fibration convention, p. 375. Page numbers here are
  those of that edition.
-/

public noncomputable section
open Topology ContinuousMap Set Function
open scoped unitInterval
universe u v
namespace Topology.FiberLoop
variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

private def clip (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r
private theorem clip_val (t : I) : clip t.val = t := projIcc_val zero_le_one t
-- Deform the path parameter so that at time one it varies only in the middle third,
-- precisely where the ambient contraction has already reached its center.
private def depth (z : I × I) : I := min z.1 (clip (min (3 * z.2.val) (3 * (1 - z.2.val))))
private def clock (z : I × I) : I := clip ((1 + 2 * z.1.val) * z.2.val - z.1.val)
@[local fun_prop] private theorem depth_cont : Continuous depth := by unfold depth clip; fun_prop
@[local fun_prop] private theorem clock_cont : Continuous clock := by unfold clock clip; fun_prop
private theorem depth_start (t : I) : depth (0, t) = 0 := min_eq_left bot_le
private theorem clock_start (t : I) : clock (0, t) = t := by
  change clip ((1 + 2 * (0 : ℝ)) * t.val - 0) = t; simp [clip_val]
private theorem depth_left (s : I) : depth (s, 0) = 0 := by
  change min s (clip (min (3 * (0 : ℝ)) (3 * (1 - 0)))) = 0
  norm_num; rw [show clip 0 = 0 from clip_val 0]; exact Or.inr rfl
private theorem depth_right (s : I) : depth (s, 1) = 0 := by
  change min s (clip (min (3 * (1 : ℝ)) (3 * (1 - 1)))) = 0
  norm_num; rw [show clip 0 = 0 from clip_val 0]; exact Or.inr rfl
private theorem clock_left (s : I) : clock (s, 0) = 0 := by
  apply Subtype.ext; change (clip ((1 + 2 * s.val) * 0 - s.val) : ℝ) = 0
  rw [clip, projIcc_of_le_left]; linarith [s.2.1]
private theorem clock_right (s : I) : clock (s, 1) = 1 := by
  apply Subtype.ext; change (clip ((1 + 2 * s.val) * 1 - s.val) : ℝ) = 1
  rw [clip, projIcc_of_right_le]; linarith [s.2.1]

variable {c : E} (C : (.id E : C(E, E)).Homotopy (.const E c))

-- In the middle third at the final time, the contraction has reached its center.
private def canonical (a b : E) : Path a b where
  toFun t := if t.val ≤ 1 / 2 then C (depth (1, t), a) else C (depth (1, t), b)
  continuous_toFun := by
    have hd := depth_cont.comp (continuous_const (y := (1 : I)) |>.prodMk continuous_id)
    apply Continuous.if_le (C.continuous.comp (hd.prodMk continuous_const))
      (C.continuous.comp (hd.prodMk continuous_const))
      continuous_subtype_val continuous_const
    intro t he; change t.val = 1 / 2 at he
    have hd : depth (1, t) = 1 := by unfold depth clip; rw [he, projIcc_of_right_le] <;> norm_num
    change C (depth (1, t), a) = C (depth (1, t), b)
    rw [hd, C.apply_one, C.apply_one]; rfl
  source' := by simp [depth_left]
  target' := by norm_num [depth_right]

private theorem canonical_cont {K : Type*} [TopologicalSpace K] (a b : C(K, E)) :
    Continuous (fun z : K × I ↦ canonical C (a z.1) (b z.1) z.2) := by
  let d : C(K × I, I) := ⟨fun z ↦ depth (1, z.2),
    depth_cont.comp (continuous_const.prodMk continuous_snd)⟩
  apply Continuous.if_le
    (C.continuous.comp (d.continuous.prodMk (a.continuous.comp continuous_fst)))
    (C.continuous.comp (d.continuous.prodMk (b.continuous.comp continuous_fst)))
    (continuous_subtype_val.comp continuous_snd) continuous_const
  intro z he; change z.2.val = 1 / 2 at he
  have hd : d z = 1 := by
    change depth (1, z.2) = 1; unfold depth clip; rw [he, projIcc_of_right_le] <;> norm_num
  change C (d z, a z.1) = C (d z, b z.1)
  rw [hd, C.apply_one, C.apply_one]; rfl

private def straighten {a b : E} (q : Path a b) (s : I) : Path a b where
  toFun t := C (depth (s, t), q (clock (s, t)))
  continuous_toFun := C.continuous.comp
    ((depth_cont.comp (continuous_const.prodMk continuous_id)).prodMk
      (q.continuous.comp (clock_cont.comp (continuous_const.prodMk continuous_id))))
  source' := by rw [depth_left, clock_left, q.source, C.apply_zero]; rfl
  target' := by rw [depth_right, clock_right, q.target, C.apply_zero]; rfl

private theorem straighten_start {a b : E} (q : Path a b) : straighten C q 0 = q := by
  ext t; change C (depth (0, t), q (clock (0, t))) = q t
  rw [depth_start, clock_start, C.apply_zero]; rfl

private theorem straighten_end {a b : E} (q : Path a b) : straighten C q 1 = canonical C a b := by
  ext t; change C (depth (1, t), q (clock (1, t))) = (if t.val ≤ 1 / 2 then _ else _)
  by_cases hl : t.val ≤ 1 / 3
  · rw [ite_eq_left (by linarith : t.val ≤ 1 / 2)]
    have h : clock (1, t) = 0 := by
      unfold clock; change clip ((1 + 2 * (1 : ℝ)) * t.val - 1) = 0
      rw [clip, projIcc_of_le_left (hx := show (1 + 2 * (1 : ℝ)) * t.val - 1 ≤ 0 by linarith)]; rfl
    rw [h, q.source]
  · by_cases hr : 2 / 3 ≤ t.val
    · rw [ite_eq_right (by linarith : ¬ t.val ≤ 1 / 2)]
      have h : clock (1, t) = 1 := by
        unfold clock; change clip ((1 + 2 * (1 : ℝ)) * t.val - 1) = 1
        have hh : 1 ≤ (1 + 2 * (1 : ℝ)) * t.val - 1 := by linarith
        rw [clip, projIcc_of_right_le (hx := hh)]; rfl
      rw [h, q.target]
    · have hd : depth (1, t) = 1 := by
        have hh : (1 : ℝ) ≤ min (3 * t.val) (3 * (1 - t.val)) := le_min (by linarith) (by linarith)
        unfold depth clip; rw [projIcc_of_right_le (hx := hh)]; exact min_self _
      rw [hd]; split_ifs <;> simp

/-- **Paths with fixed endpoints in a contractible space form a contractible space.** For
any two endpoints, the space of paths between them, with its compact-open topology, is
contractible. A contraction of the ambient space need not fix either endpoint.

Source: This path-space consequence is derived here from the contraction setting of
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Proposition 4.66, p. 408. -/
theorem contractible_pathSpace [ContractibleSpace E] (a b : E) : ContractibleSpace (Path a b) := by
  obtain ⟨c, ⟨C⟩⟩ := id_nullhomotopic E
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨canonical C a b, ⟨⟨⟨fun z ↦ straighten C z.2 z.1, ?_⟩,
    fun q ↦ straighten_start C q, fun q ↦ straighten_end C q⟩⟩⟩
  apply Path.continuous_uncurry_iff.mp
  change Continuous (fun z : (I × Path a b) × I ↦
    C (depth (z.1.1, z.2), z.1.2 (clock (z.1.1, z.2))))
  fun_prop

variable (p : C(E, B)) (a : E)
private abbrev Fib := p ⁻¹' {p a}
private abbrev Loop := Path (p a) (p a)

/-- **From the fiber to based loops by a contraction of the total space.** Fix a point
$a$ of the total space and a contraction to a point $c$. For $x$ in the fiber over $p(a)$,
project the path from $a$ to $c$ along the contraction and back from $c$ to $x$ along
the reversed contraction, allowing a pause at $c$. This defines a continuous map to the
compact-open space of loops at $p(a)$, for an arbitrary continuous map $p$.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition 4.66, p. 408. The two contraction tracks allow
an arbitrary starting point and use the orientation of a loop lifted from that point. -/
def comparison : C(p ⁻¹' {p a}, Path (p a) (p a)) where
  toFun x := ((canonical C a x.val).map p.continuous).cast rfl x.2.symm
  continuous_toFun := Path.continuous_uncurry_iff.mp (p.continuous.comp
    (canonical_cont C (.const (Fib p a) a) (⟨Subtype.val, continuous_subtype_val⟩ : C(Fib p a, E))))

/-- **Initial data for lifting a path.** Given $p:E\to B$, pair a point $e$ of $E$ with a
compact-open path in $B$ starting at $p(e)$. Give these pairs the subspace topology from
the product of $E$ and the path space.

Source: This parameter space is specified here for the fibration comparison in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Proposition 4.66, p. 408. -/
abbrev LiftInput := {z : E × C(I, B) // z.2 0 = p z.1}
variable (lift : C(I × LiftInput p, E)) (h₀ : ∀ z, lift (0, z) = z.val.1)
  (hπ : ∀ t (z : LiftInput p), p (lift (t, z)) = z.val.2 t)

private def startData (γ : Loop p a) : LiftInput p := ⟨(a, γ.toContinuousMap), γ.source⟩
@[local fun_prop] private theorem startData_cont : Continuous (startData p a) :=
  (continuous_const.prodMk continuous_induced_dom).subtype_mk _

private def endpoint : C(Loop p a, Fib p a) :=
  ⟨fun γ ↦ ⟨lift (1, startData p a γ), (hπ 1 (startData p a γ)).trans γ.target⟩,
    (lift.continuous.comp (continuous_const.prodMk (startData_cont p a))).subtype_mk _⟩

private def lifted (γ : Loop p a) : Path a (endpoint p a lift hπ γ).val where
  toFun t := lift (t, startData p a γ)
  continuous_toFun := lift.continuous.comp (continuous_id.prodMk continuous_const)
  source' := h₀ _
  target' := rfl

include h₀ in
private theorem right : ((comparison C p a).comp (endpoint p a lift hπ)).Homotopic (.id _) := by
  apply Homotopic.symm
  refine ⟨⟨⟨fun z ↦ (((straighten C (lifted p a lift h₀ hπ z.2) z.1).map p.continuous).cast
    rfl (endpoint p a lift hπ z.2).2.symm), ?_⟩, ?_, ?_⟩⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (I × Loop p a) × I ↦ p (C (depth (z.1.1, z.2),
      lift (clock (z.1.1, z.2), startData p a z.1.2))))
    fun_prop
  · intro γ; ext t
    change p (straighten C (lifted p a lift h₀ hπ γ) 0 t) = γ t
    rw [straighten_start]; exact hπ t _
  · intro γ; ext t
    change p (straighten C (lifted p a lift h₀ hπ γ) 1 t) = _
    rw [straighten_end]; rfl

-- Moving the start along the chosen path and lifting just its remaining tail compares
-- the lifted endpoint with a lift of a constant path. The latter need not be stationary.
private def tailData : C(I × Fib p a, LiftInput p) := by
  let track : C((I × Fib p a) × I, E) := ⟨fun z ↦ canonical C a z.1.2.val z.2,
    canonical_cont C (.const _ a)
      ⟨fun z : I × Fib p a ↦ z.2.val, continuous_subtype_val.comp continuous_snd⟩⟩
  let curr : C(I × Fib p a, E) := ⟨fun z ↦ track (z, z.1), track.continuous.comp
    (continuous_id.prodMk continuous_fst)⟩
  let tail : C((I × Fib p a) × I, B) := ⟨fun z ↦ p (track (z.1, Icc.convexComb z.1.1 1 z.2)), by
    apply p.continuous.comp; apply track.continuous.comp; fun_prop⟩
  have ini (z) : tail.curry z 0 = p (curr z) := by simp [tail, curr]
  exact ⟨fun z ↦ ⟨(curr z, tail.curry z), ini z⟩,
    (curr.continuous.prodMk tail.curry.continuous).subtype_mk ini⟩

include h₀ in
private theorem left : ((endpoint p a lift hπ).comp (comparison C p a)).Homotopic (.id _) := by
  let D := tailData C p a
  have hk (z : I × Fib p a) : p (lift (1, D z)) = p a := by
    rw [hπ]; change p (canonical C a z.2.val (Icc.convexComb z.1 1 1)) = p a
    simpa using (show p z.2.val = p a from z.2.2)
  have hj (z : I × Fib p a) : p (lift (z.1, D (1, z.2))) = p a := by
    rw [hπ]; change p (canonical C a z.2.val (Icc.convexComb 1 1 z.1)) = p a
    simpa using (show p z.2.val = p a from z.2.2)
  let K : C(I × Fib p a, Fib p a) := ⟨fun z ↦ ⟨_, hk z⟩,
    (lift.continuous.comp (continuous_const.prodMk D.continuous)).subtype_mk hk⟩
  let J : C(I × Fib p a, Fib p a) := ⟨fun z ↦ ⟨_, hj z⟩,
    (lift.continuous.comp (continuous_fst.prodMk (D.continuous.comp
      (continuous_const.prodMk continuous_snd)))).subtype_mk hj⟩
  let m := K.comp ((ContinuousMap.const (Fib p a) (1 : I)).prodMk (.id _))
  apply Homotopic.trans (g := m)
  · refine ⟨⟨K, ?_, fun _ ↦ rfl⟩⟩
    intro x; apply Subtype.ext
    have hd : D (0, x) = startData p a (comparison C p a x) := by
      apply Subtype.ext; apply Prod.ext
      · exact (canonical C a x.val).source
      · ext t; change p (canonical C a x.val (Icc.convexComb 0 1 t)) = p (canonical C a x.val t)
        simp
    change lift (1, D (0, x)) = _; rw [hd]; rfl
  · apply Homotopic.symm
    refine ⟨⟨J, ?_, fun _ ↦ rfl⟩⟩
    intro x; apply Subtype.ext; change lift (0, D (1, x)) = x.val
    rw [h₀]; exact (canonical C a x.val).target

/-- **The fiber and loop space are homotopy equivalent via any continuous path lifting.**
Let $p:E\to B$ have a jointly continuous choice of lifts of all paths with a given initial
point. If $E$ has a contraction and $a\in E$, its actual subspace fiber over $p(a)$ is
homotopy equivalent to the compact-open space of loops at $p(a)$. The forward map uses
the contraction tracks from $a$ and from the fiber point. The inverse takes the final
point of the chosen lift of a loop starting at $a$. The contraction need not fix its center,
and lifts of constant paths need not be constant.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4.66, p. 408, gives a weak equivalence for a fibration
or fiber bundle. The homotopy equivalence and inverse formulas under continuous path lifting
are derived here. -/
def equivalenceOfLift : (p ⁻¹' {p a}) ≃ₕ Path (p a) (p a) :=
  ⟨comparison C p a, endpoint p a lift hπ, left C p a lift h₀ hπ, right C p a lift h₀ hπ⟩

@[simp] theorem equivalenceOfLift_apply (x : p ⁻¹' {p a}) :
    equivalenceOfLift C p a lift h₀ hπ x = comparison C p a x := by rfl

theorem equivalenceOfLift_inverse (γ : Path (p a) (p a)) :
    ((equivalenceOfLift C p a lift h₀ hπ).invFun γ).val =
      lift (1, ⟨(a, γ.toContinuousMap), γ.source⟩) := by rfl

-- Any other jointly continuous system of paths with the same endpoints can replace
-- the canonical system. The homotopy fixes the endpoints even when C moves the center.
private def projected (q : ∀ x : Fib p a, Path a x.val)
    (hq : Continuous (fun z : Fib p a × I ↦ q z.1 z.2)) : C(Fib p a, Loop p a) :=
  ⟨fun x ↦ ((q x).map p.continuous).cast rfl x.2.symm,
    Path.continuous_uncurry_iff.mp (p.continuous.comp hq)⟩

private theorem compare_paths (q : ∀ x : Fib p a, Path a x.val)
    (hq : Continuous (fun z : Fib p a × I ↦ q z.1 z.2)) :
    (projected p a q hq).Homotopic (comparison C p a) := by
  refine ⟨⟨⟨fun z ↦ ((straighten C (q z.2) z.1).map p.continuous).cast rfl z.2.2.symm, ?_⟩,
    fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (I × Fib p a) × I ↦ p (C (depth (z.1.1, z.2),
      q z.1.2 (clock (z.1.1, z.2)))))
    apply p.continuous.comp; apply C.continuous.comp; apply Continuous.prodMk
    · fun_prop
    · exact hq.comp (show Continuous (fun z : (I × Fib p a) × I ↦ (z.1.2, clock (z.1.1, z.2))) by
        fun_prop)
  · ext t; change p (straighten C (q x) 0 t) = _; rw [straighten_start]; rfl
  · ext t; change p (straighten C (q x) 1 t) = _; rw [straighten_end]; rfl

private def reverse (b : B) : Path b b ≃ₜ Path b b :=
  ⟨⟨Path.symm, Path.symm, Path.symm_symm, Path.symm_symm⟩,
    Path.continuous_symm, Path.continuous_symm⟩

/-- **Hatcher's single contraction track realizes the fiber-to-loop equivalence.**
Given a contraction $C:E\times I\to E$ to $c$ and a continuous path lifting for $p:E\to B$,
send a point $x$ over $p(c)$ to the projected path from $x$ to $c$. This particular map
is a homotopy equivalence to the compact-open loop space at $p(c)$; a homotopy inverse
lifts the reversed loop starting at $c$ and takes its endpoint. The contraction need not
fix $c$ during the homotopy.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition 4.66, p. 408, for the comparison map.
The homotopy inverse for a continuous lifting function is derived here. -/
def contractionEquiv : (p ⁻¹' {p c}) ≃ₕ Path (p c) (p c) := by
  let q (x : Fib p c) : Path c x.val := ((C.evalAt x.val).symm)
  have hq : Continuous (fun z : Fib p c × I ↦ q z.1 z.2) :=
    C.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))
  let e := equivalenceOfLift C p c lift h₀ hπ
  have hh := compare_paths C p c q hq
  let e' : Fib p c ≃ₕ Loop p c :=
    ⟨projected p c q hq, e.invFun,
      ((Homotopic.refl e.invFun).comp hh).trans e.left_inv,
      (hh.comp (Homotopic.refl e.invFun)).trans e.right_inv⟩
  exact e'.trans (reverse (p c)).toHomotopyEquiv

theorem contractionEquiv_apply (x : p ⁻¹' {p c}) (t : I) :
    contractionEquiv C p lift h₀ hπ x t = p (C (t, x.val)) := by
  change p (C (unitInterval.symm (unitInterval.symm t), x.val)) = _; simp

theorem contractionEquiv_inverse (γ : Path (p c) (p c)) :
    ((contractionEquiv C p lift h₀ hπ).invFun γ).val =
      lift (1, ⟨(c, γ.symm.toContinuousMap), γ.symm.source⟩) := by rfl

-- The universal initial-point/path pair is one allowed parameter space in the HLP.
private theorem getLift
    (hp : ∀ (X : Type (max u v)) [TopologicalSpace X] (g : C(X, E)) (H : C(I × X, B)),
      (∀ x, H (0, x) = p (g x)) → ∃ L : C(I × X, E), (∀ x, L (0, x) = g x) ∧ ∀ z, p (L z) = H z) :
    ∃ L : C(I × LiftInput p, E), (∀ z, L (0, z) = z.val.1) ∧
      ∀ t (z : LiftInput p), p (L (t, z)) = z.val.2 t := by
  let g : C(LiftInput p, E) := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
  let H : C(I × LiftInput p, B) := ⟨fun z ↦ z.2.val.2 z.1, continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)⟩
  obtain ⟨L, hi, hl⟩ := hp _ g H (fun x ↦ x.2)
  exact ⟨L, hi, fun t z ↦ hl (t, z)⟩

/-- **The projected contraction itself is a homotopy equivalence for a fibration.**
Suppose $p:E\to B$ has the homotopy lifting property for every parameter space, and
$C$ contracts $E$ to $c$. There is a homotopy equivalence from the fiber over $p(c)$
to its based loop space with value $t\mapsto p(C(t,x))$ at each fiber point $x$.
For each loop, the inverse is the endpoint of a path from $c$ lifting the reversed loop.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4.66 and proof, p. 408. The map is Hatcher's; the
ordinary homotopy equivalence and inverse description in the fibration case are derived here. -/
theorem exists_trackEquiv
    (hp : ∀ (X : Type (max u v)) [TopologicalSpace X] (g : C(X, E)) (H : C(I × X, B)),
      (∀ x, H (0, x) = p (g x)) → ∃ L : C(I × X, E), (∀ x, L (0, x) = g x) ∧ ∀ z, p (L z) = H z) :
    ∃ e : (p ⁻¹' {p c}) ≃ₕ Path (p c) (p c),
      (∀ x t, e x t = p (C (t, x.val))) ∧ ∀ γ, ∃ q : Path c (e.invFun γ).val,
        ∀ t, p (q t) = γ.symm t := by
  obtain ⟨L, hi, hl⟩ := getLift p hp
  let e := contractionEquiv C p L hi hl
  refine ⟨e, contractionEquiv_apply C p L hi hl, fun γ ↦ ?_⟩
  let z : LiftInput p := ⟨(c, γ.symm.toContinuousMap), γ.symm.source⟩
  refine ⟨⟨L.comp ((ContinuousMap.id I).prodMk (.const I z)), hi z, ?_⟩, fun t ↦ hl t z⟩
  exact (contractionEquiv_inverse C p L hi hl γ).symm

/-- **A fibration with contractible total space has a fiber of the homotopy type of loops.**
Suppose $p:E\to B$ has the homotopy lifting property for arbitrary parameter spaces and
$E$ is contractible. For each $a\in E$, the subspace $p^{-1}(p(a))$ is homotopy
equivalent to the compact-open space of based loops at $p(a)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4.66, p. 408, with the fibration convention on p. 375.
This is the fibration case; the upgrade from weak to ordinary homotopy equivalence under
the all-space lifting hypothesis is derived here. -/
theorem fiber_loop [ContractibleSpace E]
    (hp : ∀ (X : Type (max u v)) [TopologicalSpace X] (g : C(X, E)) (H : C(I × X, B)),
      (∀ x, H (0, x) = p (g x)) → ∃ L : C(I × X, E), (∀ x, L (0, x) = g x) ∧ ∀ z, p (L z) = H z) :
    Nonempty ((p ⁻¹' {p a}) ≃ₕ Path (p a) (p a)) := by
  obtain ⟨_, ⟨C⟩⟩ := id_nullhomotopic E
  obtain ⟨L, hi, hl⟩ := getLift p hp
  exact ⟨equivalenceOfLift C p a L hi hl⟩

private def coverLift (hp : IsCoveringMap p) : C(I × LiftInput p, E) :=
  hp.liftHomotopy
    ⟨fun z ↦ z.2.val.2 z.1, continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)⟩
    ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩ (fun z ↦ z.2)

private theorem coverLift_zero (hp : IsCoveringMap p) (z : LiftInput p) :
    coverLift p hp (0, z) = z.val.1 := hp.liftHomotopy_zero ..
private theorem coverLift_proj (hp : IsCoveringMap p) (t : I) (z : LiftInput p) :
    p (coverLift p hp (t, z)) = z.val.2 t := congr_fun (hp.liftHomotopy_lifts ..) (t, z)

/-- **For a contractible cover the inverse on loops is their monodromy endpoint.** If
$p:E\to B$ is a covering map, $a\in E$, and a contraction of $E$ is given, the actual
discrete fiber over $p(a)$ is homotopy equivalent to the compact-open based loop space.
Its inverse sends a loop to the point obtained by monodromy of its relative homotopy
class starting at $a$.

Source: This covering specialization and its identification with monodromy are derived here
from A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4.66, p. 408. -/
def coveringEquiv (hp : IsCoveringMap p) : (p ⁻¹' {p a}) ≃ₕ Path (p a) (p a) :=
  equivalenceOfLift C p a (coverLift p hp) (coverLift_zero p hp) (coverLift_proj p hp)

theorem coveringEquiv_inverse (hp : IsCoveringMap p) (γ : Path (p a) (p a)) :
    (coveringEquiv C p a hp).invFun γ = hp.monodromy (.mk γ) ⟨a, rfl⟩ := by
  let z := startData p a γ
  let Γ : C(I, E) := (coverLift p hp).comp ((ContinuousMap.id I).prodMk (.const I z))
  have hpΓ : p ∘ Γ = γ := funext (fun t ↦ coverLift_proj p hp t z)
  apply Subtype.ext
  exact (hp.monodromy_eq_apply_one (e := ⟨a, rfl⟩) hpΓ (coverLift_zero p hp z)).symm

/-- **The covering inverse undoes the forward map exactly.** If $p:E\to B$ is a covering map,
$a\in E$, and a contraction of $E$ is given, then for each point $x$ of the fiber over $p(a)$,
the inverse of `coveringEquiv` applied to the loop that `coveringEquiv` assigns to $x$ is $x$
itself, as an equality of points, not just up to homotopy.

Source: This strict round trip for the covering specialization is derived here from
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Proposition 4.66, p. 408. -/
@[simp] theorem coveringEquiv_inverse_apply (hp : IsCoveringMap p) (x : p ⁻¹' {p a}) :
    (coveringEquiv C p a hp).invFun (coveringEquiv C p a hp x) = x := by
  rw [coveringEquiv_inverse]; apply Subtype.ext
  exact (hp.monodromy_eq_apply_one (e := ⟨a, rfl⟩) (Γ := (canonical C a x.val).toContinuousMap)
    (γ := coveringEquiv C p a hp x) rfl (canonical C a x.val).source).trans
      (canonical C a x.val).target

end Topology.FiberLoop
