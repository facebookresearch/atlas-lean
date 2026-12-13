/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.ShrinkingTails
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # The shrinking bouquet of tangent two-spheres -/

public noncomputable section
open Set Function Topology Filter Metric FundamentalGroup TopologicalSpace
open scoped unitInterval Topology RealInnerProductSpace

namespace ShrinkingSpheres

private lemma onto_open {X : Type*} [TopologicalSpace X] (U V : Opens X)
    (all : U ⊔ V = ⊤) (uconn : IsPathConnected (U : Set X)) (vconn : IsSimplyConnected (V : Set X))
    (over : IsPathConnected ((U : Set X) ∩ V)) (z : U) :
    Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal (U : Set X)) z) := by
  classical
  obtain ⟨a, au, av⟩ := over.nonempty
  let O : Bool → Opens X | false => U | true => V
  have mem (i : Bool) : a ∈ O i := by cases i <;> assumption
  have cov : IsOpenCover O := by simpa [IsOpenCover, iSup_bool_eq, O, sup_comm] using all
  have con (i j : Bool) : IsPathConnected ((O i : Set X) ∩ O j) := by
    cases i <;> cases j <;> simp only [O, inter_self] <;>
      first | exact uconn | exact over | exact vconn.isPathConnected | rwa [inter_comm]
  let inc := ContinuousMap.subtypeVal (U : Set X)
  let aU : U := ⟨a, au⟩
  have surj : Surjective (FundamentalGroup.map inc aU) := by
    intro g; obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    obtain ⟨w, hw⟩ :=
      FundamentalGroup.exists_prod_loops_of_openCover O mem cov (fun i j _ ↦ con i j) p
    have hmem (l : Σ i, Path (⟨a, mem i⟩ : O i) ⟨a, mem i⟩) :
        FundamentalGroup.map (ContinuousMap.subtypeVal (O l.1 : Set X)) ⟨a, mem l.1⟩
          (fromPath (.mk l.2)) ∈ (FundamentalGroup.map inc aU).range := by
      rcases l with ⟨i, q⟩; cases i
      · exact ⟨_, rfl⟩
      · have _ : SimplyConnectedSpace V := vconn
        have eq : fromPath (.mk q) = (1 : FundamentalGroup V ⟨a, av⟩) := Subsingleton.elim ..
        rw [eq, map_one]; exact Subgroup.one_mem _
    change g ∈ (FundamentalGroup.map inc aU).range
    have eq : _ = g := hw.trans (congrArg fromPath hp)
    exact eq ▸ Subgroup.list_prod_mem (FundamentalGroup.map inc aU).range (l := w.map _)
      (List.forall_mem_map.mpr fun l _ ↦ hmem l)
  let c := (uconn.joinedIn a au z z.2).joined_subtype.somePath
  let E := fundamentalGroupMulEquivOfPath (c.map inc.continuous)
  intro g; obtain ⟨k, hk⟩ := surj (E.symm g)
  refine ⟨fundamentalGroupMulEquivOfPath c k, ?_⟩
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hk]; exact E.apply_symm_apply g

section Axes
variable {S : Type*} [TopologicalSpace S] (b : S)

/- The subspace of the product consisting of tuples with at most one non-base coordinate. -/
abbrev Axes := {v : ℕ → S // ∀ i j, v i ≠ b → v j ≠ b → i = j}

def vertex : Axes b := ⟨fun _ ↦ b, by simp⟩

def arm (n : ℕ) : C(S, Axes b) where
  toFun u := ⟨fun j ↦ if j = n then u else b, by
    intro i j hi hj; by_contra hn; by_cases h : i = n <;> simp_all⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro j
    by_cases h : j = n <;> simp [h, continuous_const, continuous_id']

@[simp] theorem arm_base (n : ℕ) : arm b n b = vertex b := by
  apply Subtype.ext; funext j; simp [arm, vertex]

private theorem present (z : Axes b) : ∃ n u, arm b n u = z := by
  classical
  by_cases h : ∃ n, z.val n ≠ b
  · obtain ⟨n, hn⟩ := h; refine ⟨n, z.val n, Subtype.ext (funext fun j ↦ ?_)⟩
    change (if j = n then _ else _) = _; split_ifs with e
    · rw [e]
    · exact (by_contradiction fun a ↦ e (z.2 _ _ (Ne.symm a) hn))
  · push Not at h; exact ⟨0, b,(arm_base b 0).trans (Subtype.ext (funext fun j ↦ (h j).symm))⟩

private def shift : C(Axes b, Axes b) where
  toFun z := ⟨fun n ↦ n.casesOn b z.val, by
    rintro (_|i) (_|j) hi hj <;> first
      | exact (hi rfl).elim
      | exact (hj rfl).elim
      | exact congrArg Nat.succ (z.2 i j hi hj)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro n
    cases n with
    | zero => exact continuous_const
    | succ n => exact (continuous_apply n).comp continuous_subtype_val

private def drop : C(Axes b, Axes b) where
  toFun z := ⟨fun n ↦ z.val (n + 1), fun i j hi hj ↦ Nat.succ.inj (z.2 _ _ hi hj)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro n
    exact (continuous_apply (n + 1)).comp continuous_subtype_val

private lemma shift_base : shift b (vertex b) = vertex b := by
  apply Subtype.ext; funext n; cases n <;> rfl
private lemma drop_base : drop b (vertex b) = vertex b := rfl

private theorem small (U : Set (Axes b)) (hU : U ∈ 𝓝 (vertex b)) :
    ∀ᶠ n in atTop, ∀ z, (shift b)^[n] z ∈ U := by
  have van (n k : ℕ) (hk : k < n) (z : Axes b) : ((shift b)^[n] z).val k = b := by
    induction n generalizing k with
    | zero => omega
    | succ n ih =>
      rw [iterate_succ_apply']; cases k with | zero => rfl | succ k => exact ih k (by omega)
  by_contra! bad
  have h : ∀ n, ∃ m ≥ n, ∃ z, (shift b)^[m] z ∉ U := frequently_atTop.mp bad
  choose m hm z hz using h
  have ht : Tendsto (fun n ↦ (shift b)^[m n] (z n)) atTop (𝓝 (vertex b)) := by
    apply tendsto_subtype_rng.mpr; apply tendsto_pi_nhds.mpr; intro k
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun n hn ↦
      (van _ _ (hn.trans_le (hm n)) _).symm)
  have ev : ∀ᶠ n in atTop, (shift b)^[m n] (z n) ∈ U := ht hU
  obtain ⟨n, hn⟩ := ev.exists; exact hz n hn

end Axes

private abbrev punct {S : Type*} (p : S) := {s : S | s ≠ p}

section OpenPetal
variable {S : Type*} [TopologicalSpace S] [T2Space S] (b p : S) (bp : b ≠ p)

private abbrev patch (a : S) : Opens (Axes b) :=
  ⟨{z | z.val 0 ≠ a}, ((continuous_apply 0).comp continuous_subtype_val).isOpen_preimage _
    isOpen_compl_singleton⟩

omit [T2Space S] in
private lemma onFirst (z : Axes b) (h : z.val 0 ≠ b) : arm b 0 (z.val 0) = z := by
  apply Subtype.ext; funext j; change (if j = 0 then _ else _) = _; split_ifs with eq
  · rw [eq]
  · exact by_contradiction fun ne ↦ eq (z.2 _ _ (Ne.symm ne) h)

private def chartFirst : (patch b b : Set (Axes b)) ≃ₜ punct b := by
  let f : C((patch b b : Set (Axes b)), punct b) :=
    ⟨fun z ↦ ⟨z.val.val 0, z.2⟩, by
      apply Continuous.subtype_mk
      exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let g : C(punct b, (patch b b : Set (Axes b))) :=
    ⟨fun a ↦ ⟨arm b 0 a.val, a.2⟩, by
      apply Continuous.subtype_mk; exact (arm b 0).continuous.comp continuous_subtype_val⟩
  exact ⟨⟨f, g, fun z ↦ Subtype.ext (onFirst b z.val z.2), fun a ↦ rfl⟩, f.continuous, g.continuous⟩

include bp in
private theorem connected_patch [PathConnectedSpace S] (pc : IsPathConnected (punct p)) :
    IsPathConnected (patch b p : Set (Axes b)) := by
  let P := (patch b p : Set (Axes b))
  have hbase : vertex b ∈ P := bp
  refine ⟨vertex b, hbase, fun z hz ↦ ?_⟩
  obtain ⟨n, u, rfl⟩ := present b z
  by_cases hn : n = 0
  · subst n; have hu : u ≠ p := hz
    let a := (pc.joinedIn b bp u hu).somePath
    refine ⟨(a.map (arm b 0).continuous).cast (arm_base b 0).symm rfl, fun t ↦ ?_⟩
    exact (pc.joinedIn b bp u hu).somePath_mem t
  · let a := PathConnectedSpace.somePath b u
    refine ⟨(a.map (arm b n).continuous).cast (arm_base b n).symm rfl, fun t ↦ ?_⟩
    change (if 0 = n then a t else b) ≠ p; simpa [Ne.symm hn] using bp

private def moveHead (G : C(I × punct p, punct p))
    (fix : ∀ t, (G (t, ⟨b, bp⟩)).val = b) : C(I × (patch b p : Set (Axes b)), Axes b) where
  toFun w := ⟨fun n ↦ n.casesOn (G (w.1, ⟨w.2.val.val 0, w.2.2⟩)).val
    (fun j ↦ w.2.val.val (j + 1)), by
    have hz : (G (w.1, ⟨w.2.val.val 0, w.2.2⟩)).val ≠ b → w.2.val.val 0 ≠ b := by
      intro ne eq; apply ne
      exact (congrArg (fun a : punct p ↦ (G (w.1, a)).val) (Subtype.ext eq)).trans (fix _)
    rintro (_|i) (_|j) hi hj
    · rfl
    · exact w.2.val.2 _ _ (hz hi) hj
    · exact w.2.val.2 _ _ hi (hz hj)
    · exact w.2.val.2 _ _ hi hj⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro n
    cases n with
    | zero =>
      apply continuous_subtype_val.comp; apply G.continuous.comp
      apply continuous_fst.prodMk; apply Continuous.subtype_mk
      exact (continuous_apply 0).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    | succ j =>
      exact (continuous_apply (j + 1)).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))

include bp in
private theorem step [PathConnectedSpace S] (pc : IsPathConnected (punct p))
    (vb : SimplyConnectedSpace (punct b)) (twice : IsPathConnected (punct p ∩ punct b))
    (G : C(I × punct p, punct p)) (g0 : ∀ z, G (0, z) = z) (g1 : ∀ z, (G (1, z)).val = b)
    (fix : ∀ t, (G (t, ⟨b, bp⟩)).val = b) (l : Path (vertex b) (vertex b)) :
    ∃ q : Path (vertex b) (vertex b), l.Homotopic ((q.map (shift b).continuous).cast
      (shift_base b).symm (shift_base b).symm) := by
  let U := patch b p; let V := patch b b
  have cov : U ⊔ V = ⊤ := by
    apply SetLike.ext; intro z; change (z.val 0 ≠ p ∨ z.val 0 ≠ b) ↔ True
    by_cases h : z.val 0 = b <;> simp_all
  have ov : (U : Set (Axes b)) ∩ V = arm b 0 '' (punct p ∩ punct b) := by
    ext z; constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.val 0, ⟨h1, h2⟩, onFirst b z h2⟩
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  let o : U := ⟨vertex b, bp⟩
  have surj := onto_open U V cov (connected_patch b p bp pc)
    ((chartFirst b).toHomotopyEquiv.simplyConnectedSpace_iff.mpr vb)
    (ov ▸ twice.image (arm b 0).continuous) o
  obtain ⟨cl, hcl⟩ := surj (fromPath (.mk l))
  obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective cl.asHom
  have hl : (r.map (ContinuousMap.subtypeVal (U : Set (Axes b))).continuous).Homotopic l := by
    apply Path.Homotopic.Quotient.exact
    exact congrArg FundamentalGroup.toPath
      ((congrArg (FundamentalGroup.map _ o) (congrArg fromPath hr)).trans hcl)
  let q := (r.map ((drop b).continuous.comp continuous_subtype_val)).cast
    (drop_base b).symm (drop_base b).symm
  refine ⟨q, hl.symm.trans ⟨?_⟩⟩
  let H := moveHead b p bp G fix
  refine ⟨⟨H.comp ⟨fun w ↦ (w.1, r w.2), by fun_prop⟩, ?_, ?_⟩, ?_⟩
  · intro t; apply Subtype.ext; funext n; cases n with
    | zero => exact congrArg Subtype.val (g0 _)
    | succ j => rfl
  · intro t; apply Subtype.ext; funext n; cases n with | zero => exact g1 _ | succ j => rfl
  · intro s t ht; rcases ht with ht | ht <;> subst t <;> change H (s, r _) = (r _).val
    · rw [r.source]; apply Subtype.ext; funext n; cases n with | zero => exact fix s | succ j => rfl
    · rw [r.target]; apply Subtype.ext; funext n; cases n with | zero => exact fix s | succ j => rfl

end OpenPetal

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private def chart (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    punct q ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (Homeomorph.setCongr (show punct q = (stereographic' 2 q).source by
    rw [stereographic'_source]; rfl)).trans
    ((stereographic' 2 q).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target q)).trans (Homeomorph.Set.univ _)))

private lemma twice_connected (b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsPathConnected (punct (-b) ∩ punct b) := by
  let E := AlgebraicTopology.spherePuncturedTwoHomeo 2 b (-b) rfl
  have rank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]; norm_num
  have hp := isPathConnected_compl_singleton_of_one_lt_rank rank (0 : EuclideanSpace ℝ (Fin 2))
  have _ : PathConnectedSpace ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    isPathConnected_iff_pathConnectedSpace.mp hp
  have both : punct (-b) ∩ punct b =
      ({b, -b}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    ext x; simp [punct, and_comm]
  rw [both, isPathConnected_iff_pathConnectedSpace]
  exact E.symm.surjective.pathConnectedSpace E.symm.continuous

/-- **The product-topology union of the coordinate two-spheres is simply connected.**
In a countable product of two-spheres with common chosen mark, take the subspace of tuples
that differ from the marked tuple in at most one coordinate. Based loops may visit infinitely
many different coordinates; the nullhomotopy removes their contributions in shrinking tails.

Source: Product model derived for the tangent spheres posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 19, p. 55. -/
theorem axes_simply_connected (b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    SimplyConnectedSpace (Axes b) := by
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := -b
  have bp : b ≠ p := ne_neg_of_mem_unit_sphere ℝ b
  let E := chart p; let a := E ⟨b, bp⟩
  let G : C(I × punct p, punct p) :=
    ⟨fun w ↦ E.symm ((1 - (w.1 : ℝ)) • (E w.2 - a) + a), by fun_prop⟩
  have vb : ContractibleSpace (punct b) :=
    AlgebraicTopology.contractibleSpace_sphere_compl_singleton 2 b
  have vp : ContractibleSpace (punct p) :=
    AlgebraicTopology.contractibleSpace_sphere_compl_singleton 2 p
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_of_three_le_finrank (by simp)
  have pc : PathConnectedSpace (Axes b) := by
    have j (z : Axes b) : Joined (vertex b) z := by
      obtain ⟨n, u, rfl⟩ := present b z; rw [← arm_base b n]
      exact (PathConnectedSpace.joined b u).map (arm b n).continuous
    exact ⟨⟨vertex b⟩, fun u v ↦ (j u).symm.trans (j v)⟩
  have null (l : Path (vertex b) (vertex b)) : l.Homotopic (Path.refl _) :=
    ShrinkingTails.null_of_shrinking_image (shift b) (shift_base b)
      (step b p bp (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) inferInstance
        (twice_connected b) G (by intro z; simp [G]) (by intro z; simp [G, a])
        (by intro t; simp [G, a])) (small b) l
  have one (g : FundamentalGroup (Axes b) (vertex b)) : g = 1 := by
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    exact congrArg fromPath (hl.symm.trans (Quotient.sound (null l)))
  have sub : Subsingleton (FundamentalGroup (Axes b) (vertex b)) :=
    ⟨fun g h ↦ (one g).trans (one h).symm⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨pc, fun z l ↦ ?_⟩
  let B := fundamentalGroupMulEquivOfPathConnected (vertex b) z
  have eq := B.symm.injective (sub.elim (B.symm (fromPath (.mk l))) (B.symm 1))
  exact Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath eq)

open scoped OnePoint

/- Positive coordinate axis of the sphere centers in Euclidean three-space. -/
@[expose] def direction : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
private lemma direction_norm : ‖direction‖ = 1 := by simp [direction]
def south : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨-direction, by simp [direction_norm]⟩

@[simp] theorem south_val : (south : EuclideanSpace ℝ (Fin 3)) = -direction := by rfl

@[expose] def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
private lemma radius_inj : Injective radius := by intro i j h; simpa [radius] using h

/-- **The shrinking bouquet of tangent two-spheres in Euclidean three-space.**
For positive integers $n$, place a Euclidean two-sphere of radius $1/n$ with center at
$(1/n, 0, 0)$. Take their union with the topology induced from real three-space.

Source: Space in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 19, p. 55. -/
abbrev Space := ↥(⋃ n : ℕ, sphere (radius n • direction) (radius n))

private def point (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  radius n • (u.val + direction)
private lemma point_mem (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    point n u ∈ sphere (radius n • direction) (radius n) := by
  rw [mem_sphere, dist_eq_norm, point, smul_add, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (radius_pos n).le, norm_eq_of_mem_sphere u, mul_one]
private lemma point_zero (n : ℕ) : point n south = 0 := by simp [point, south]
private lemma point_inj (n : ℕ) : Injective (point n) := by
  intro u v h; have eq := congrArg ((radius n)⁻¹ • ·) h
  simp only [point, inv_smul_smul₀ (radius_pos n).ne', add_left_inj] at eq; exact Subtype.ext eq

private lemma point_range (n : ℕ) : range (point n) = sphere (radius n • direction) (radius n) := by
  refine subset_antisymm (range_subset_iff.mpr (point_mem n)) fun y hn ↦ ?_
  let r := radius n
  let a := r⁻¹ • (y - r • direction)
  have hu : a ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (radius_pos n)).le]
    rw [← dist_eq_norm, show dist y (r • direction) = r from hn,
      inv_mul_cancel₀ (radius_pos n).ne']
  refine ⟨⟨a, hu⟩, ?_⟩
  change r • (r⁻¹ • (y - r • direction) + direction) = y
  rw [smul_add, smul_inv_smul₀ (radius_pos n).ne', sub_add_cancel]

private lemma label_unique {x : EuclideanSpace ℝ (Fin 3)} {n m : ℕ}
    (hn : x ∈ sphere (radius n • direction) (radius n))
    (hm : x ∈ sphere (radius m • direction) (radius m)) (ne : x ≠ 0) : n = m := by
  have eq (j : ℕ) (h : x ∈ sphere (radius j • direction) (radius j)) :
      ‖x‖ ^ 2 = 2 * radius j * ⟪x, direction⟫ := by
    rw [mem_sphere, dist_eq_norm] at h; have hh := norm_sub_sq_real x (radius j • direction)
    rw [h, norm_smul, Real.norm_of_nonneg (radius_pos j).le, direction_norm, mul_one,
      real_inner_smul_right] at hh; linarith
  have hne : ⟪x, direction⟫ ≠ 0 := fun hz ↦ by
    have hn' := eq _ hn; rw [hz, mul_zero] at hn'
    exact ne (norm_eq_zero.mp (by nlinarith [norm_nonneg x] : ‖x‖ = 0))
  apply radius_inj; apply mul_right_cancel₀ hne; linarith [eq _ hn, eq _ hm]

-- A compact parameter space for both models. Escaping labels tend to the common point,
-- uniformly over the sphere parameter. No finite-support condition on compact subsets is used.
private def param : C(OnePoint ℕ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Axes south) where
  toFun a := a.1.elim (vertex south) (fun n ↦ arm south n a.2)
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro j
    let c := ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) south
    let w (n : ℕ) : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _) := if j = n then .id _ else c
    let k := OnePoint.continuousMapMkNat w c (tendsto_const_nhds.congr'
      ((eventually_gt_atTop j).mono fun n h ↦
      (ite_eq_right h.ne (t := ContinuousMap.id _) (e := c)).symm))
    have ct :=
      (k.continuous.comp (continuous_fst (X := OnePoint ℕ)
        (Y := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).eval continuous_snd
    apply ct.congr; rintro ⟨i, u⟩; induction i using OnePoint.rec with
    | infty => rfl
    | coe n => change w n u = (if j = n then u else south); by_cases h : j = n <;> simp [w, h, c]

private lemma quotient_param : IsQuotientMap param :=
  param.continuous.isClosedMap.isQuotientMap param.continuous (fun z ↦ by
    obtain ⟨n, u, hu⟩ := present south z; exact ⟨(n, u), hu⟩)

private def decode (z : Axes south) :=
  point (present south z).choose (present south z).choose_spec.choose
private lemma decode_arm (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    decode (arm south n u) = point n u := by
  let z := arm south n u; let i := (present south z).choose
  let v := (present south z).choose_spec.choose
  have eq : arm south i v = arm south n u := (present south z).choose_spec.choose_spec
  change point i v = point n u
  have read (j : ℕ) := congrArg (fun w : Axes south ↦ w.val j) eq
  change ∀ j : ℕ, (if j = i then v else south) = (if j = n then u else south) at read
  by_cases h : i = n
  · have q : v = u := by simpa [h] using read n
    rw [h, q]
  · have q : v = south := by simpa [h] using read i
    have s : south = u := by simpa [Ne.symm h] using read n
    rw [q, ← s, point_zero, point_zero]

private lemma decode_vertex : decode (vertex south) = 0 :=
  (congrArg decode (arm_base south 0)).symm.trans ((decode_arm 0 south).trans (point_zero _))

private lemma decode_continuous : Continuous decode := by
  apply quotient_param.continuous_iff.mpr
  let r := OnePoint.continuousMapMkNat radius 0 tendsto_one_div_add_atTop_nhds_zero_nat
  have ct : Continuous (fun a : OnePoint ℕ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      r a.1 • (a.2.val + direction)) := by fun_prop
  apply ct.congr; rintro ⟨i, u⟩; induction i using OnePoint.rec with
  | infty => change (0 : ℝ) • _ = decode (vertex south); rw [zero_smul, decode_vertex]
  | coe n => exact (decode_arm n u).symm

private lemma decode_mem (z : Axes south) :
    decode z ∈ ⋃ n, sphere (radius n • direction) (radius n) := by
  obtain ⟨n, u, rfl⟩ := present south z; rw [decode_arm]; exact mem_iUnion.mpr ⟨n, point_mem n u⟩

private def euclid : C(Axes south, Space) :=
  ⟨fun z ↦ ⟨decode z, decode_mem z⟩, decode_continuous.subtype_mk decode_mem⟩

private theorem euclid_bijective : Bijective euclid := by
  constructor
  · intro z w eq; obtain ⟨n, u, rfl⟩ := present south z; obtain ⟨m, v, rfl⟩ := present south w
    have h := congrArg Subtype.val eq; change decode _ = decode _ at h
    rw [decode_arm, decode_arm] at h
    by_cases h0 : point n u = 0
    · have hu := point_inj n (h0.trans (point_zero n).symm)
      have hv := point_inj m (h.symm.trans (h0.trans (point_zero m).symm)); simp [hu, hv]
    · obtain rfl := label_unique (point_mem n u) (h.symm ▸ point_mem m v) h0
      rw [point_inj n h]
  · rintro ⟨y, hy⟩; obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    obtain ⟨u, hu⟩ := (point_range n).symm ▸ hn
    exact ⟨arm south n u, Subtype.ext ((decode_arm n u).trans hu)⟩

/-- **The product-coordinate bouquet models the nested tangent two-spheres in three-space.**
For $n=0, 1,\ldots$, the $n$th coordinate sphere maps onto the sphere of radius $1/(n + 1)$
centered at $(1/(n + 1), 0, 0)$. The common marked tuple maps to the origin. This is the
subspace topology in Euclidean space, not the weak topology on an infinite CW bouquet.

Source: Model derived for the space posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 19, p. 55. -/
def model : Axes south ≃ₜ Space := by
  have _ : CompactSpace (Axes south) := quotient_param.surjective.compactSpace param.continuous
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective euclid euclid_bijective)
    euclid.continuous

/-- **The shrinking tangent two-spheres in Euclidean three-space form a simply connected space.**
The union of the spheres of radii $1/n$ centered at $(1/n, 0, 0)$ for $n\ge1$ is path
connected, and every loop contracts with endpoints fixed. A loop need not meet only
finitely many spheres away from the common point.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 19, p. 55. -/
theorem simply_connected : SimplyConnectedSpace Space :=
  model.toHomotopyEquiv.simplyConnectedSpace_iff.mp (axes_simply_connected south)

/- The marked point is the origin of the Euclidean union. -/
def origin : Space := model (vertex south)

@[simp] theorem origin_val : origin.val = 0 := decode_vertex

def inclusion (n : ℕ) : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Space) :=
  (model : C(Axes south, Space)).comp (arm south n)
def project (n : ℕ) : C(Space, (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨fun x ↦ (model.symm x).val n, (continuous_apply n).comp
    (continuous_subtype_val.comp model.symm.continuous)⟩

@[simp] theorem inclusion_south (n : ℕ) : inclusion n south = origin := by
  change model (arm south n south) = model (vertex south); rw [arm_base]

theorem inclusion_val (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (inclusion n u).val = radius n • (u.val + direction) := decode_arm n u

theorem range_inclusion (n : ℕ) : range (fun u ↦ (inclusion n u).val) =
    sphere (radius n • direction) (radius n) := by
  rw [show (fun u ↦ (inclusion n u).val) = point n from funext (inclusion_val n), point_range]

/-- **Each entire sphere of the shrinking bouquet is an ambient retract.**
The coordinate projection restricted to the sphere with the same label is the identity.
On every other sphere it is constant at the south pole, corresponding to the origin
of the Euclidean union. Thus the coordinates detect individual spheres independently.

Source: Derived for the example posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 19, p. 55. -/
theorem project_inclusion (m n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    project m (inclusion n u) = if m = n then u else south := by
  change (model.symm (model (arm south n u))).val m = _
  rw [model.symm_apply_apply]; rfl

/-- **Every neighborhood of the origin contains all but finitely many whole two-spheres.**
The shrinkage is uniform over all points of each sphere. In particular, even arbitrarily
small neighborhoods contain complete spherical retracts of the ambient space, not merely
arcs of spheres through the origin.

Source: Derived from the radii of the space posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 19, p. 55. -/
theorem eventually_spheres {U : Set Space} (hU : U ∈ 𝓝 origin) :
    ∀ᶠ n in atTop, ∀ u, inclusion n u ∈ U := by
  have e (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      (shift south)^[n] (arm south 0 u) = arm south n u := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih]; apply Subtype.ext; funext k
      cases k with
      | zero => simp [shift, arm]
      | succ k =>
        change (if k = n then u else south) = (if k + 1 = n + 1 then u else south)
        simp
  have h := small south (model ⁻¹' U) (model.continuous.tendsto _ hU)
  filter_upwards [h] with n hn u
  change model (arm south n u) ∈ U; rw [← e]; exact hn _

end ShrinkingSpheres
end
