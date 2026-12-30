/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Change of basepoint on homotopy groups

A collar on the boundary of a finite cube carries a path between basepoints. A homotopy whose
boundary follows the path identifies its two endpoints after this change of basepoint. Consequently
an unbased homotopy equivalence induces isomorphisms on all positive-degree homotopy groups.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, pp. 341–342
  and Exercise 2, p. 358. Page numbers here are those of that edition.
-/

public section

noncomputable section
open ContinuousMap Set Topology
open scoped unitInterval Topology.Homotopy

namespace HomotopyGroup

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {x y z : X}
local notation "Q" => (Fin n → I)

private abbrev clamp := projIcc (0 : ℝ) 1 zero_le_one
private def radius (u : Q) := ‖fun i ↦ 2 * (u i : ℝ) - 1‖
private def width (t : I) : ℝ := 1 - t.val / 2
private def expand (t : I) (u : Q) : Q :=
  fun i ↦ clamp (((2 * (u i : ℝ) - 1) / width t + 1) / 2)
private def shell (u : Q) : I := clamp (2 * (1 - radius u))

private lemma width_zero : width 0 = 1 := by norm_num [width]

private lemma width_pos (t : I) : 0 < width t := by unfold width; linarith [t.2.2]
private lemma radius_le (u : Q) : radius u ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro i
  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(u i).2.1], by linarith [(u i).2.2]⟩

private lemma radius_boundary {u : Q} (hu : u ∈ Cube.boundary _) : radius u = 1 := by
  obtain ⟨i, hi | hi⟩ := hu <;> refine (radius_le u).antisymm ?_ <;>
    have h := norm_le_pi_norm (fun i ↦ 2 * (u i : ℝ) - 1) i <;>
    (norm_num [hi] at h; exact h)

private lemma expand_boundary {u : Q} {t : I} (h : radius u = width t) :
    expand t u ∈ Cube.boundary _ := by
  have hn : ¬ ∀ i, ‖2 * (u i : ℝ) - 1‖ < width t := fun hall ↦
    (ne_of_lt ((pi_norm_lt_iff (width_pos t)).mpr hall)) h
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  rw [Real.norm_eq_abs, le_abs] at hi
  refine ⟨i, ?_⟩
  rcases hi with h | h
  · right; apply projIcc_eq_one.mpr
    have := (le_div_iff₀ (width_pos t)).mpr (by simpa using h : 1 * width t ≤ _)
    linarith
  · left; apply projIcc_eq_zero.mpr
    have := (div_le_iff₀ (width_pos t)).mpr (by linarith : 2 * (u i : ℝ) - 1 ≤ -1 * width t)
    linarith

private lemma shell_seam {t : I} {u : Q} (h : radius u = width t) : shell u = t := by
  unfold shell; rw [h, width, show 2 * (1 - (1 - (t : ℝ) / 2)) = t by ring]; exact projIcc_val _ _

private lemma expand_zero (u : Q) : expand 0 u = u := by
  funext i; unfold expand width; change clamp (((2 * (u i : ℝ) - 1) / (1 - 0 / 2) + 1) / 2) = u i
  rw [show ((2 * (u i : ℝ) - 1) / (1 - 0 / 2) + 1) / 2 = u i by ring]; exact projIcc_val _ _

private lemma continuous_radius : Continuous (radius (n := n)) := by unfold radius; fun_prop
private lemma continuous_expand : Continuous (fun p : I × Q ↦ expand p.1 p.2) := by
  apply continuous_pi; intro i; apply continuous_projIcc.comp
  unfold width; fun_prop (disch := intro p; linarith [p.1.2.2])

-- Parameterized collar. At the seam the inner cube hits a face, and both formulas agree.
private def collar {T : Type*} [TopologicalSpace T] (a : C(T, I)) (F : C(T × Q, X))
    (G : C(T × I, X))
    (h : ∀ t u, u ∈ Cube.boundary _ → F (t, u) = G (t, a t)) : C(T × Q, X) where
  toFun p := if radius p.2 ≤ width (a p.1) then F (p.1, expand (a p.1) p.2) else G (p.1, shell p.2)
  continuous_toFun := by
    have hpair : Continuous (fun p : T × Q ↦ (a p.1, p.2)) :=
      (a.continuous.comp continuous_fst).prodMk continuous_snd
    have he : Continuous (fun p : T × Q ↦ expand (a p.1) p.2) :=
      Continuous.comp (g := fun p : I × Q ↦ expand p.1 p.2) (f := fun p : T × Q ↦ (a p.1, p.2))
        continuous_expand hpair
    have hi : Continuous (fun p : T × Q ↦ F (p.1, expand (a p.1) p.2)) :=
      F.continuous.comp (continuous_fst.prodMk he)
    have hs : Continuous (shell (n := n)) := continuous_projIcc.comp
      (continuous_const.mul (continuous_const.sub continuous_radius))
    have ho : Continuous (fun p : T × Q ↦ G (p.1, shell p.2)) :=
      G.continuous.comp (continuous_fst.prodMk (hs.comp continuous_snd))
    apply hi.if_le ho (continuous_radius.comp continuous_snd)
      (show Continuous (fun p : T × Q ↦ width (a p.1)) by unfold width; fun_prop)
    · rintro ⟨t, u⟩ he
      exact (h t _ (expand_boundary he)).trans (congrArg (fun i ↦ G (t, i)) (shell_seam he).symm)

private lemma collar_boundary {T : Type*} [TopologicalSpace T] (a : C(T, I)) (F : C(T × Q, X))
    (G : C(T × I, X)) (h) (t : T) {u : Q} (hu : u ∈ Cube.boundary _) :
    collar a F G h (t, u) = G (t, 0) := by
  have hr := radius_boundary hu
  change (if radius u ≤ width (a t) then _ else _) = _
  split_ifs with hz
  · have hw : width (a t) = 1 := by unfold width at *; linarith [(a t).2.1]
    have ha : a t = 0 := Subtype.ext (by unfold width at hw; change (a t : ℝ) = 0; linarith)
    rw [h _ _ (expand_boundary (hr.trans hw.symm)), ha]
  · have hs : shell u = 0 := by simp [shell, hr, clamp]
    rw [hs]

-- The raw representative of the changed class, with an inner cube of half the original radius.
private def pull (γ : Path x y) (p : GenLoop (Fin n) X y) : GenLoop (Fin n) X x := by
  let F : C(Unit × Q, X) := ⟨fun z ↦ p z.2, p.val.continuous.comp continuous_snd⟩
  let G : C(Unit × I, X) := ⟨fun z ↦ γ z.2, γ.continuous.comp continuous_snd⟩
  have hc (t : Unit) (u : Q) (hu : u ∈ Cube.boundary _) : F (t, u) = G (t, 1) :=
    (p.2 _ hu).trans γ.target.symm
  let C := collar (const Unit 1) F G hc
  exact ⟨C.comp ⟨fun u ↦ ((), u), continuous_const.prodMk continuous_id⟩,
    fun u hu ↦ (collar_boundary (const Unit 1) F G hc () hu).trans γ.source⟩

-- Vary the path rel endpoints and the loop rel boundary simultaneously.
private lemma pull_congr {γ δ : Path x y} {p q : GenLoop (Fin n) X y}
    (H : γ.Homotopic δ) (K : GenLoop.Homotopic p q) : GenLoop.Homotopic (pull γ p) (pull δ q) := by
  obtain ⟨H⟩ := H; obtain ⟨K⟩ := K
  let G := H.toContinuousMap
  let F := K.toContinuousMap
  have hc (t : I) (u : Q) (hu : u ∈ Cube.boundary _) : F (t, u) = G (t, 1) :=
    (K.eq_fst t hu).trans ((p.2 _ hu).trans (H.target t).symm)
  let C := collar (const I 1) F G hc
  refine ⟨{ toContinuousMap := C, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro u; change (if radius u ≤ width 1 then K (0, _) else H (0, _)) = _
    split_ifs <;> simp only [K.apply_zero, H.apply_zero] <;> simp [pull, collar, *]
  · intro u; change (if radius u ≤ width 1 then K (1, _) else H (1, _)) = _
    split_ifs <;> simp only [K.apply_one, H.apply_one] <;> simp [pull, collar, *]
  · intro t u hu; exact (collar_boundary (const I 1) F G hc t hu).trans
      ((H.source t).trans ((pull γ p).2 u hu).symm)

/-- **Change of basepoint on cubical homotopy classes.** A path $\gamma$ from $x$ to $y$ induces
a function $\beta_\gamma:\pi_n(X, y)\to\pi_n(X, x)$. A representative cube is shrunk into a
concentric cube; the outer shell takes values along $\gamma$, from $x$ on the boundary to $y$
on the inner cube's boundary. In degree zero the cube is a point and has no shell.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 341–342, for positive degrees. -/
def changeBasepoint (n : ℕ) (γ : Path x y) : π_ n X y → π_ n X x :=
  Quotient.map (pull γ) fun _ _ h ↦ pull_congr (Path.Homotopic.refl _) h

theorem changeBasepoint_congr {γ δ : Path x y} (h : γ.Homotopic δ) :
    changeBasepoint n γ = changeBasepoint n δ := by
  funext a; induction a using Quotient.inductionOn with | h p => ?_
  exact Quotient.sound (pull_congr h (GenLoop.Homotopic.refl p))

-- The collar shrinks from zero thickness at t = 0 to its full thickness at t = 1. This turns a
-- homotopy with moving boundary into one with fixed boundary.
private lemma pull_of_trace (γ : Path x y) (p : GenLoop (Fin n) X x) (q : GenLoop (Fin n) X y)
    (H : p.val.Homotopy q.val) (h : ∀ t u, u ∈ Cube.boundary _ → H (t, u) = γ t) :
    GenLoop.Homotopic p (pull γ q) := by
  let G : C(I × I, X) := γ.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩
  let C := collar (ContinuousMap.id I) H.toContinuousMap G h
  refine ⟨{ toContinuousMap := C, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro u; change (if radius u ≤ width 0 then H (0, expand 0 u) else _) = p u
    rw [width_zero, ite_eq_left (radius_le u), expand_zero, H.apply_zero]; rfl
  · intro u; change (if radius u ≤ width 1 then H (1, expand 1 u) else _) = _
    split_ifs <;> simp [H.apply_one, pull, collar, G, *]
  · intro t u hu
    exact (collar_boundary (ContinuousMap.id I) _ G h t hu).trans (γ.source.trans (p.2 u hu).symm)

/-- **Tracking the boundary of a homotopy.** Suppose a homotopy of $n$-cubes starts at a loop
$p$ based at $x$ and ends at a loop $q$ based at $y$, and every boundary point follows the same
path $\gamma$ from $x$ to $y$. Then $\beta_\gamma([q])=[p]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 341 (change of basepoint for positive-dimensional cubes). -/
theorem changeBasepoint_eq_of_trace (γ : Path x y) (p : GenLoop (Fin n) X x)
    (q : GenLoop (Fin n) X y) (H : p.val.Homotopy q.val)
    (h : ∀ t u, u ∈ Cube.boundary _ → H (t, u) = γ t) :
    changeBasepoint n γ ⟦q⟧ = ⟦p⟧ := (Quotient.sound (pull_of_trace γ p q H h)).symm

-- Conversely the changed loop is joined to the original by a homotopy with exactly that trace.
private theorem trace_pull (γ : Path x y) (q : GenLoop (Fin n) X y) :
    ∃ H : (pull γ q).val.Homotopy q.val, ∀ t u, u ∈ Cube.boundary _ → H (t, u) = γ t := by
  let F : C(I × Q, X) := q.val.comp ⟨Prod.snd, continuous_snd⟩
  let G : C(I × I, X) := ⟨fun p ↦ γ (clamp ((p.1 : ℝ) + p.2)), by fun_prop⟩
  let a : C(I, I) := ⟨σ, unitInterval.continuous_symm⟩
  have hc (t : I) (u : Q) (hu : u ∈ Cube.boundary _) : F (t, u) = G (t, a t) := by
    change q u = γ (clamp ((t : ℝ) + (σ t : ℝ)))
    rw [unitInterval.coe_symm_eq, add_sub_cancel, show clamp 1 = 1 by simp [clamp], γ.target]
    exact q.2 u hu
  let C := collar a F G hc
  refine ⟨{ toContinuousMap := C, map_zero_left := ?_, map_one_left := ?_ }, ?_⟩
  · intro u; change (if radius u ≤ width (σ 0) then q (expand (σ 0) u) else
      γ (clamp ((0 : I).val + (shell u : ℝ)))) = _
    simp only [unitInterval.symm_zero, show (0 : I).val = 0 from rfl, zero_add, projIcc_val]
    rfl
  · intro u; change (if radius u ≤ width (σ 1) then q (expand (σ 1) u) else _) = q u
    rw [unitInterval.symm_one, width_zero, ite_eq_left (radius_le u), expand_zero]
  · intro t u hu
    calc C (t, u) = G (t, 0) := collar_boundary a F G hc t hu
         _ = γ t := by
           change γ (clamp ((t : ℝ) + 0)) = γ t
           rw [add_zero]; exact congrArg γ (projIcc_val _ _)

/-- **A change of basepoint is joined to its cube along the path.** For a path $\gamma$ from $x$
to $y$ and an $n$-cube $q$ based at $y$, the class $\beta_\gamma([q])$ has a representative $p$
based at $x$ joined to $q$ by a homotopy along which every boundary point follows $\gamma$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 341 (change of basepoint for positive-dimensional cubes). -/
theorem exists_trace_changeBasepoint (γ : Path x y) (q : GenLoop (Fin n) X y) :
    ∃ p : GenLoop (Fin n) X x, changeBasepoint n γ ⟦q⟧ = ⟦p⟧ ∧
      ∃ H : p.val.Homotopy q.val, ∀ t u, u ∈ Cube.boundary _ → H (t, u) = γ t :=
  ⟨pull γ q, rfl, trace_pull γ q⟩

@[simp] theorem changeBasepoint_refl (x : X) : changeBasepoint n (Path.refl x) = id := by
  funext a; induction a using Quotient.inductionOn with | h p => ?_
  exact changeBasepoint_eq_of_trace _ p p (.refl _) (fun _ u hu ↦ p.2 u hu)

theorem changeBasepoint_trans (γ : Path x y) (δ : Path y z) :
    changeBasepoint n (γ.trans δ) = changeBasepoint n γ ∘ changeBasepoint n δ := by
  funext a; induction a using Quotient.inductionOn with | h p => ?_
  obtain ⟨H, hH⟩ := trace_pull γ (pull δ p)
  obtain ⟨K, hK⟩ := trace_pull δ p
  apply changeBasepoint_eq_of_trace (γ.trans δ) (pull γ (pull δ p)) p (H.trans K)
  intro t u hu; rw [Homotopy.trans_apply, Path.trans_apply]
  split_ifs <;> first | apply hH _ _ hu | apply hK _ _ hu

private theorem changeBasepoint_leftInverse (γ : Path x y) :
    Function.LeftInverse (changeBasepoint n γ.symm) (changeBasepoint n γ) := by
  intro a; induction a using Quotient.inductionOn with | h p => ?_
  obtain ⟨H, hH⟩ := trace_pull γ p
  exact changeBasepoint_eq_of_trace γ.symm p (pull γ p) H.symm (fun t ↦ hH (σ t))

-- Concatenating two cubes at each time gives a homotopy with the same moving boundary.
private theorem concat_trace (i : Fin n) (γ : Path x y)
    {p q : GenLoop (Fin n) X x} {p' q' : GenLoop (Fin n) X y}
    (H : p.val.Homotopy p'.val) (K : q.val.Homotopy q'.val)
    (hH : ∀ t u, u ∈ Cube.boundary _ → H (t, u) = γ t)
    (hK : ∀ t u, u ∈ Cube.boundary _ → K (t, u) = γ t) :
    ∃ L : (GenLoop.transAt i p q).val.Homotopy (GenLoop.transAt i p' q').val,
      ∀ t u, u ∈ Cube.boundary _ → L (t, u) = γ t := by
  let f (t : I) : GenLoop (Fin n) X (γ t) := ⟨H.curry t, hH t⟩
  let g (t : I) : GenLoop (Fin n) X (γ t) := ⟨K.curry t, hK t⟩
  let L (v : I × Q) := GenLoop.transAt i (f v.1) (g v.1) v.2
  let u₀ (u : Q) := Function.update u i (clamp (2 * u i))
  let u₁ (u : Q) := Function.update u i (clamp (2 * u i - 1))
  have e (t : I) (u : Q) : L (t, u) =
      if (u i : ℝ) ≤ 1 / 2 then H (t, u₀ u) else K (t, u₁ u) := by
    simp only [L, GenLoop.transAt, GenLoop.coe_copy]; split_ifs <;> rfl
  refine ⟨{ toFun := L, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ },
    fun t u hu ↦ (GenLoop.transAt i (f t) (g t)).2 u hu⟩
  · have hc₀ : Continuous u₀ := continuous_id.update i (continuous_projIcc.comp (by fun_prop))
    have hc₁ : Continuous u₁ := continuous_id.update i (continuous_projIcc.comp (by fun_prop))
    have eqL : L = fun v : I × Q ↦
        if (v.2 i : ℝ) ≤ 1 / 2 then H (v.1, u₀ v.2) else K (v.1, u₁ v.2) :=
      funext fun v ↦ e v.1 v.2
    rw [eqL]
    apply (H.continuous.comp (continuous_fst.prodMk (hc₀.comp continuous_snd))).if_le
      (K.continuous.comp (continuous_fst.prodMk (hc₁.comp continuous_snd))) (by fun_prop)
      continuous_const
    intro ⟨t, u⟩ hu
    change (u i : ℝ) = 1 / 2 at hu
    refine (hH t _ ⟨i, Or.inr ?_⟩).trans (hK t _ ⟨i, Or.inl ?_⟩).symm
    · change u₀ u i = 1
      simp only [u₀, Function.update_self]; apply projIcc_eq_one.mpr; linarith
    · change u₁ u i = 0
      simp only [u₁, Function.update_self]; apply projIcc_eq_zero.mpr; linarith
  · intro u; rw [e]; change _ = GenLoop.transAt i p q u
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> first | apply H.apply_zero | apply K.apply_zero
  · intro u; rw [e]; change _ = GenLoop.transAt i p' q' u
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> first | apply H.apply_one | apply K.apply_one

/-- **Change-of-basepoint isomorphism.** If $n\ge1$, a path $\gamma$ from $x$ to $y$ induces a
group isomorphism $\pi_n(X, y)\to\pi_n(X, x)$; the reverse path supplies its inverse.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 341–342. -/
@[expose] def changeBasepointMulEquiv (n : ℕ) (γ : Path x y) :
    π_ (n + 1) X y ≃* π_ (n + 1) X x where
  toFun := changeBasepoint (n + 1) γ
  invFun := changeBasepoint (n + 1) γ.symm
  left_inv := by exact changeBasepoint_leftInverse γ
  right_inv := by
    intro a; simpa using changeBasepoint_leftInverse (n := n + 1) γ.symm a
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    obtain ⟨H, hH⟩ := trace_pull γ q
    obtain ⟨K, hK⟩ := trace_pull γ p
    obtain ⟨L, hL⟩ := concat_trace (0 : Fin (n + 1)) γ H K hH hK
    have h := changeBasepoint_eq_of_trace γ _ _ L hL
    exact (congrArg (changeBasepoint (n + 1) γ) (HomotopyGroup.mul_spec (i := 0))).trans
      (h.trans (HomotopyGroup.mul_spec (p := pull γ p) (q := pull γ q) (i := 0)).symm)

@[simp] theorem changeBasepointMulEquiv_apply (γ : Path x y) (a : π_ (n + 1) X y) :
    changeBasepointMulEquiv n γ a = changeBasepoint (n + 1) γ a := rfl

@[simp] theorem changeBasepointMulEquiv_symm_apply (γ : Path x y) (a : π_ (n + 1) X x) :
    (changeBasepointMulEquiv n γ).symm a = changeBasepoint (n + 1) γ.symm a := rfl

variable {Y : Type*} [TopologicalSpace Y]

/-- **Changing basepoint along a homotopy of maps.** If a homotopy from $f$ to $g$ traces a
path $h$ at $x$, then $f_* = \beta_h\circ g_*$ on cubical homotopy classes based at $x$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 341–342 (change of basepoint and induced maps in positive degree). -/
theorem mapOfEq_eq_changeBasepoint_comp {f g : C(X, Y)} (H : f.Homotopy g) (x : X) :
    mapOfEq (N := Fin n) f (x := x) rfl = changeBasepoint n (H.evalAt x) ∘ mapOfEq g rfl := by
  funext a; induction a using Quotient.inductionOn with | h p => ?_
  apply Eq.symm
  apply changeBasepoint_eq_of_trace (H.evalAt x) (GenLoop.mapOfEq f rfl p)
    (GenLoop.mapOfEq g rfl p) (H.compContinuousMap p.val)
  intro t u hu; exact congrArg (fun z ↦ H (t, z)) (p.2 u hu)

private theorem comp_bijective {f : C(X, Y)} {g : C(Y, X)}
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) (x : X) :
    Function.Bijective (mapOfEq (N := Fin (n + 1)) g (x := f x) rfl ∘ mapOfEq f rfl) := by
  obtain ⟨H⟩ := h
  rw [← mapOfEq_comp, mapOfEq_eq_changeBasepoint_comp H x, mapOfEq_id]
  exact (changeBasepointMulEquiv n (H.evalAt x)).bijective

/-- **Homotopy equivalences induce isomorphisms of homotopy groups.** If $f:X\to Y$ is a
homotopy equivalence, then for $n\ge1$ and every $x\in X$ the induced homomorphism
$f_*:\pi_n(X,x)\to\pi_n(Y,f(x))$ is bijective. Neither inverse homotopy has to fix a basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 342 and Exercise 2, p. 358. -/
theorem mapOfEqMonoidHom_bijective_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (n : ℕ) (x : X) : Function.Bijective (mapOfEqMonoidHom (N := Fin (n + 1)) e.toFun
      (x := x) rfl) := by
  exact (comp_bijective (n := n) e.left_inv x).of_comp_left
    (comp_bijective (n := n) e.right_inv (e x)).injective.of_comp

end HomotopyGroup
