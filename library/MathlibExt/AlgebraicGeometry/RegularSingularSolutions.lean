/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# The local system of horizontal sections

The sheaf of holomorphic solutions of a rational matrix differential equation has constant
rank on the complement of the poles.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

open CategoryTheory TopologicalSpace Opposite Metric
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

section Picard

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {B : ℂ → E →L[ℂ] E} {c : ℂ} {d K : ℝ}

private lemma disc_dist {x y : ℂ} (hx : x ∈ ball c d) (hy : y ∈ ball c d) :
    ‖y - x‖ ≤ 2 * d := by
  rw [← dist_eq_norm, two_mul]
  exact (dist_triangle y c x).trans (add_le_add (mem_ball.mp hy).le
    (by rw [dist_comm]; exact (mem_ball.mp hx).le))

private lemma exists_solution (hd : 0 < d) (hK : 0 < K) (hsmall : K * (2 * d) < 1)
    (hB : DifferentiableOn ℂ B (ball c d)) (hbound : ∀ z ∈ ball c d, ‖B z‖ ≤ K)
    (x : ℂ) (hx : x ∈ ball c d) (v : E) :
    ∃ f : ℂ → E, f x = v ∧ ∀ z ∈ ball c d, HasDerivAt f (B z (f z)) z := by
  let H := {f : ℂ → E // DifferentiableOn ℂ f (ball c d)}
  have step (f : H) : ∃ g : H, g.val x = 0 ∧
      ∀ z ∈ ball c d, HasDerivAt g.val (B z (f.val z)) z := by
    obtain ⟨g, hxg, hg⟩ := (hB.clm_apply f.property).isExactOn_ball.with_val_at x 0
    exact ⟨⟨g, fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt⟩, hxg, hg⟩
  choose T hTx hT using step
  let F : ℕ → H := Nat.rec ⟨fun _ ↦ v, differentiableOn_const _⟩ (fun _ f ↦ T f)
  let q := K * (2 * d)
  have hq : 0 ≤ q := by unfold q; positivity
  have hsum : Summable (fun n : ℕ ↦ q ^ n * ‖v‖) :=
    (summable_geometric_of_lt_one hq hsmall).mul_right _
  have bound (n : ℕ) (z : ℂ) (hz : z ∈ ball c d) : ‖(F n).val z‖ ≤ q ^ n * ‖v‖ := by
    induction n generalizing z with
    | zero => rw [pow_zero, one_mul]; exact le_rfl
    | succ n ih =>
      have h := (convex_ball c d).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := (T (F n)).val) (f' := fun t ↦ B t ((F n).val t)) (C := K * (q ^ n * ‖v‖))
        (fun t ht ↦ (hT (F n) t ht).hasDerivWithinAt)
        (fun t ht ↦ (B t).le_of_opNorm_le_of_le (hbound t ht) (ih t ht)) hx hz
      rw [hTx, sub_zero] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (disc_dist hx hz) (by positivity)).trans ?_)
      rw [pow_succ]
      dsimp [q]
      exact le_of_eq (by ring)
  let f := fun z ↦ ∑' n, (F n).val z
  refine ⟨f, ?_, fun z hz ↦ ?_⟩
  · unfold f
    rw [tsum_eq_single 0]
    · rfl
    · rintro (_ | n) hn
      · exact (hn rfl).elim
      · exact hTx (F n)
  · have hf : DifferentiableOn ℂ f (ball c d) :=
      Complex.differentiableOn_tsum_of_summable_norm hsum (fun n ↦ (F n).property)
        isOpen_ball bound
    have hderiv : HasSum (fun n ↦ deriv (F n).val z) (deriv f z) :=
      Complex.hasSum_deriv_of_summable_norm hsum (fun n ↦ (F n).property) isOpen_ball bound hz
    have hs : HasSum (fun n ↦ (F n).val z) (f z) :=
      (hsum.of_norm_bounded (fun n ↦ bound n z hz)).hasSum
    have hz0 : deriv (F 0).val z = 0 := deriv_const _ _
    have htail : HasSum (fun n : ℕ ↦ deriv (F (n + 1)).val z) (B z (f z)) :=
      ((B z).hasSum hs).congr_fun fun n ↦ (hT (F n) z hz).deriv
    have ha := (hasSum_nat_add_iff (f := fun n ↦ deriv (F n).val z) 1).mp htail
    simp only [Finset.sum_range_one, hz0, add_zero] at ha
    rw [← hderiv.unique ha]
    exact (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

omit [CompleteSpace E] in
private lemma solution_unique (hK : 0 < K) (hsmall : K * (2 * d) < 1)
    (hbound : ∀ z ∈ ball c d, ‖B z‖ ≤ K) {D : Set ℂ} (hD : Convex ℝ D) (hsub : D ⊆ ball c d)
    {f g : ℂ → E} (hf : ∀ z ∈ D, HasDerivAt f (B z (f z)) z)
    (hg : ∀ z ∈ D, HasDerivAt g (B z (g z)) z) {x : ℂ} (hx : x ∈ D) (he : f x = g x) :
    Set.EqOn f g D := by
  intro y hy
  let s := segment ℝ x y
  have hseg : s ⊆ D := hD.segment_subset hx hy
  have h (z : ℂ) (hz : z ∈ s) : HasDerivAt (f - g) (B z ((f - g) z)) z := by
    rw [Pi.sub_apply, map_sub]
    exact (hf z (hseg hz)).sub (hg z (hseg hz))
  have hcompact : IsCompact s := by
    unfold s
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨w, hw, hmax⟩ := hcompact.exists_isMaxOn
    ⟨x, left_mem_segment ℝ x y⟩ (show ContinuousOn (fun z ↦ ‖(f - g) z‖) s from
      fun z hz ↦ (h z hz).continuousAt.norm.continuousWithinAt)
  have hw' := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f - g) (f' := fun t ↦ B t ((f - g) t)) (C := K * ‖(f - g) w‖)
    (fun t ht ↦ (h t ht).hasDerivWithinAt)
    (fun t ht ↦ (B t).le_of_opNorm_le_of_le (hbound t (hsub (hseg ht))) (hmax ht))
    (left_mem_segment ℝ x y) hw
  rw [show (f - g) x = 0 by exact sub_eq_zero.mpr he, sub_zero] at hw'
  have hm : ‖(f - g) w‖ ≤ 0 := by
    by_contra! hp
    apply (lt_irrefl ‖(f - g) w‖)
    calc
      _ ≤ K * ‖(f - g) w‖ * (2 * d) := hw'.trans
        (mul_le_mul_of_nonneg_left (disc_dist (hsub hx) (hsub (hseg hw))) (by positivity))
      _ = K * (2 * d) * ‖(f - g) w‖ := by ring
      _ < _ := mul_lt_of_lt_one_left hp hsmall
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hmax (right_mem_segment ℝ x y)).trans hm))

end Picard

private lemma constant_on_open {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X)
    (U : Opens X) (V : ModuleCat.{0} ℂ) (e : V ⟶ F.obj.obj (op U))
    (h : ∀ y : X, ∀ hy : y ∈ U, Function.Bijective (e ≫ F.presheaf.germ U y hy)) :
    Nonempty ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) U.inclusion').obj F ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} ℂ)).obj V) := by
  let J := Opens.grothendieckTopology (TopCat.of U)
  let G : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of U) := U.sheafRestrict.obj F
  let P := (Functor.const (Opens U)ᵒᵖ).obj V
  let H : Opens U ⥤ Opens X := U.isOpenEmbedding.functor
  let i (W : Opens U) : H.obj W ⟶ U := homOfLE (by
    rintro _ ⟨y, _, rfl⟩
    exact y.property)
  let t : P ⟶ G.obj :=
    { app := fun W ↦ e ≫ F.obj.map (i W.unop).op
      naturality := by
        intro W W' j
        change 𝟙 V ≫ _ = (e ≫ F.obj.map (i W.unop).op) ≫ F.obj.map (H.map j.unop).op
        exact (Category.id_comp _).trans ((congrArg (e ≫ ·)
          (F.obj.map_comp (i W.unop).op (H.map j.unop).op)).trans (Category.assoc ..).symm) }
  have hti : Presheaf.IsLocallyInjective J t := by
    constructor
    intro W u v huv y hy
    have hy' : y.val ∈ H.obj W.unop := ⟨y, hy, rfl⟩
    have heq := congrArg (F.presheaf.germ _ y.val hy') huv
    change F.presheaf.germ _ y.val hy' (F.obj.map (i W.unop).op (e u)) =
      F.presheaf.germ _ y.val hy' (F.obj.map (i W.unop).op (e v)) at heq
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at heq
    have : u = v := (h y.val y.property).1 heq
    subst v
    exact ⟨W.unop, 𝟙 _, rfl, hy⟩
  have hts : Presheaf.IsLocallySurjective J t := by
    constructor
    intro W s y hy
    have hy' : y.val ∈ H.obj W := ⟨y, hy, rfl⟩
    obtain ⟨u, hu⟩ := (h y.val y.property).2 (F.presheaf.germ _ y.val hy' s)
    obtain ⟨O, hyO, j, k, hjk⟩ := F.presheaf.germ_eq y.val y.property hy' (e u) s hu
    let L : Opens U := (Opens.map U.inclusion').obj O ⊓ W
    let l : L ⟶ W := homOfLE inf_le_right
    let a : H.obj L ⟶ O := homOfLE (by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.1)
    refine ⟨L, l, ⟨u, ?_⟩, hyO, hy⟩
    exact (ConcreteCategory.congr_hom (F.obj.map_comp j.op a.op) (e u)).trans
      ((congrArg (F.obj.map a.op) hjk).trans
        (ConcreteCategory.congr_hom (F.obj.map_comp k.op a.op) s).symm)
  let φ : (constantSheaf J (ModuleCat.{0} ℂ)).obj V ⟶ G := ⟨sheafifyLift J t G.property⟩
  have hφ : toSheafify J P ≫ φ.hom = t := toSheafify_sheafifyLift _ _ _
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).mp
    ⟨(Presheaf.comp_isLocallyInjective_iff J (toSheafify J P) φ.hom).mp (hφ.symm ▸ hti),
     (Presheaf.comp_isLocallySurjective_iff J (toSheafify J P) φ.hom).mp (hφ.symm ▸ hts)⟩
  exact ⟨(U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{0} ℂ)).app F ≪≫ (asIso φ).symm⟩

variable {S : Finset ℂ} {r : ℕ} {A : Matrix (Fin r) (Fin r) RationalFunctions}

private abbrev Vec (r : ℕ) := Fin r → ℂ

private def coefficient (hA : PolesWithin S A) (z : ℂ) : Vec r →L[ℂ] Vec r :=
  (evaluatedAt hA z).mulVecLin.toContinuousLinearMap

private lemma coefficient_diff (hA : PolesWithin S A) {z : ℂ} (hz : z ∉ S) :
    DifferentiableAt ℂ (coefficient hA) z := by
  let L : (Fin r → Fin r → ℂ) →ₗ[ℂ] (Vec r →L[ℂ] Vec r) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((Matrix.mulVecBilin ℂ ℂ).comp (Matrix.ofLinearEquiv ℂ).toLinearMap)
  have h : DifferentiableAt ℂ (fun w i j ↦ evaluatedAt hA w i j) z := by
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    exact (A i j).num.differentiableAt.div (A i j).denom.differentiableAt (hA z hz i j)
  exact L.toContinuousLinearMap.differentiableAt.comp z h

private lemma ambient_open (S : Finset ℂ) (U : Opens (puncturedLine S)) :
    IsOpen (ambientOpen S U) :=
  (S.finite_toSet.isClosed.isOpen_compl.isOpenMap_subtype_val) _ U.isOpen

private def disc (S : Finset ℂ) (c : ℂ) (d : ℝ) : Opens (puncturedLine S) :=
  ⟨Subtype.val ⁻¹' ball c d, isOpen_ball.preimage continuous_subtype_val⟩

private lemma ambient_disc {c : ℂ} {d : ℝ} (h : ∀ z ∈ ball c d, z ∉ S) :
    ambientOpen S (disc S c d) = ball c d := by
  ext z
  exact ⟨fun ⟨_, hx, e⟩ ↦ e ▸ hx, fun hz ↦ ⟨⟨z, h z hz⟩, hz, rfl⟩⟩

private lemma section_deriv {hA : PolesWithin S A} {U : Opens (puncturedLine S)}
    (f : solutionSections S A hA U) (z : ℂ) (hz : z ∈ ambientOpen S U) :
    HasDerivAt (fun t ↦ (f.val t).ofLp) (coefficient hA z (f.val z).ofLp) z :=
  hasDerivAt_pi.mpr fun i ↦ (f.property.2 z hz i).hasDerivAt ((ambient_open S U).mem_nhds hz)

private def evaluation (hA : PolesWithin S A) (U : Opens (puncturedLine S)) (x : ℂ) :
    solutionSections S A hA U →ₗ[ℂ] Vec r where
  toFun f := (f.val x).ofLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev solutions (hA : PolesWithin S A) :
    TopCat.Presheaf (ModuleCat.{0} ℂ) (puncturedLine S) := solutionPresheaf S A hA

private lemma restrict_eval (hA : PolesWithin S A) {U W : Opens (puncturedLine S)}
    (i : W ⟶ U) (y : puncturedLine S) (hy : y ∈ W) (f : solutionSections S A hA U) :
    evaluation hA W y.val ((solutions hA).map i.op f) = evaluation hA U y.val f := by
  have hy' : y.val ∈ ambientOpen S W := ⟨y, hy, rfl⟩
  change ((restrictSolution S A hA i.le f).val y.val).ofLp = (f.val y.val).ofLp
  simp [restrictSolution, hy']

private lemma germ_bijective (hA : PolesWithin S A) (U : Opens (puncturedLine S))
    (hU : Convex ℝ (ambientOpen S U))
    (hinj : ∀ W ≤ U, Convex ℝ (ambientOpen S W) → ∀ y : puncturedLine S, y ∈ W →
      Function.Injective (evaluation hA W y.val))
    (y : puncturedLine S) (hy : y ∈ U) (hsurj : Function.Surjective (evaluation hA U y.val)) :
    Function.Bijective ((solutions hA).germ U y hy) := by
  let P := solutions hA
  constructor
  · intro f g hfg
    obtain ⟨W, hyW, i, j, hij⟩ := P.germ_eq y hy hy f g hfg
    apply hinj U le_rfl hU y hy
    exact (restrict_eval hA i y hyW f).symm.trans
      ((congrArg (evaluation hA W y.val) hij).trans (restrict_eval hA j y hyW g))
  · intro a
    obtain ⟨O, hO, hyO, g, rfl⟩ := P.exists_le_germ_eq a hy
    obtain ⟨f, hf⟩ := hsurj (evaluation hA O y.val g)
    obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp (ambient_open S O) y.val ⟨y, hyO, rfl⟩
    let W := disc S y.val d
    have eW : ambientOpen S W = ball y.val d := by
      apply ambient_disc
      intro z hz
      obtain ⟨w, _, rfl⟩ := hsub hz
      exact w.property
    have hW : W ≤ O := by
      intro z hz
      obtain ⟨w, hw, he⟩ := hsub (show z.val ∈ ball y.val d from hz)
      exact (Subtype.ext he : w = z) ▸ hw
    have hyW : y ∈ W := mem_ball_self hd
    let i : W ⟶ U := homOfLE (hW.trans hO)
    let j : W ⟶ O := homOfLE hW
    have he : P.map i.op f = P.map j.op g := by
      apply hinj W (hW.trans hO) (eW.symm ▸ convex_ball _ _) y hyW
      exact (restrict_eval hA i y hyW f).trans (hf.trans (restrict_eval hA j y hyW g).symm)
    exact ⟨f, (P.germ_res_apply i y hyW f).symm.trans
      ((congrArg (P.germ W y hyW) he).trans (P.germ_res_apply j y hyW g))⟩

private lemma solution_neighborhood (hA : PolesWithin S A) (x : puncturedLine S) :
    ∃ U : Opens (puncturedLine S), x ∈ U ∧ Function.Bijective (evaluation hA U x.val) ∧
      ∀ y : puncturedLine S, ∀ hy : y ∈ U,
        Function.Bijective ((solutions hA).germ U y hy) := by
  classical
  let K := ‖coefficient hA x.val‖ + 1
  have hK : 0 < K := by unfold K; positivity
  have hb : ∀ᶠ z in nhds x.val, ‖coefficient hA z‖ < K :=
    (coefficient_diff hA x.property).continuousAt.norm.eventually
      (gt_mem_nhds (by unfold K; exact lt_add_one _))
  have hp : ∀ᶠ z in nhds x.val, z ∉ S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds x.property
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp (hp.and hb)
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hε (show 0 < 1 / (K * 2) by positivity))
  have hsmall : K * (2 * d) < 1 := by
    rw [← mul_assoc, mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < K * 2)).mp (lt_min_iff.mp hd').2
  have hsub := ball_subset_ball (x := x.val) (lt_min_iff.mp hd').1.le
  have hbound (z : ℂ) (hz : z ∈ ball x.val d) : ‖coefficient hA z‖ ≤ K :=
    (hε' (hsub hz)).2.le
  have hreg (z : ℂ) (hz : z ∈ ball x.val d) : z ∉ S := (hε' (hsub hz)).1
  have hdiff : DifferentiableOn ℂ (coefficient hA) (ball x.val d) :=
    fun z hz ↦ (coefficient_diff hA (hreg z hz)).differentiableWithinAt
  let U := disc S x.val d
  have hx : x ∈ U := mem_ball_self hd
  have eU : ambientOpen S U = ball x.val d := ambient_disc hreg
  have hU : Convex ℝ (ambientOpen S U) := by rw [eU]; exact convex_ball _ _
  have hinj (W : Opens (puncturedLine S)) (hW : W ≤ U) (hw : Convex ℝ (ambientOpen S W))
      (y : puncturedLine S) (hy : y ∈ W) : Function.Injective (evaluation hA W y.val) := by
    intro f g he
    have hsub' : ambientOpen S W ⊆ ball x.val d := eU ▸ ambientOpen_mono S hW
    have hy' : y.val ∈ ambientOpen S W := ⟨y, hy, rfl⟩
    have hfg := solution_unique hK hsmall hbound hw hsub' (section_deriv f) (section_deriv g)
      hy' he
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ ambientOpen S W
    · exact congrArg (WithLp.toLp 2) (hfg hz)
    · exact (f.property.1 z hz).trans (g.property.1 z hz).symm
  have hsurj (y : puncturedLine S) (hy : y ∈ U) : Function.Surjective (evaluation hA U y.val) := by
    intro v
    obtain ⟨f, hf, hf'⟩ := exists_solution hd hK hsmall hdiff hbound y.val hy v
    let s : ℂ → EuclideanSpace ℂ (Fin r) := fun z ↦
      if z ∈ ambientOpen S U then WithLp.toLp 2 (f z) else 0
    have hs (z : ℂ) (hz : z ∈ ambientOpen S U) : s z = WithLp.toLp 2 (f z) := ite_eq_left hz
    refine ⟨⟨s, fun z hz ↦ ite_eq_right hz, fun z hz i ↦ ?_⟩, ?_⟩
    · rw [hs z hz]
      exact (hasDerivAt_pi.mp (hf' z (eU ▸ hz)) i).hasDerivWithinAt.congr
        (fun t ht ↦ by rw [hs t ht]) (by rw [hs z hz])
    · change (s y.val).ofLp = v
      rw [hs y.val ⟨y, hy, rfl⟩, hf]
  exact ⟨U, hx, ⟨hinj U le_rfl hU x hx, hsurj x hx⟩,
    fun y hy ↦ germ_bijective hA U hU hinj y hy (hsurj y hy)⟩

/-- Actual holomorphic solutions form a complex local system of rank `r` (every stalk has
dimension `r`) where all actual matrix coefficient denominators are nonzero. -/
public theorem solutions_local_system (S : Finset ℂ) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) RationalFunctions) (hA : PolesWithin S A) :
    IsFiniteRankLocalSystem ℂ (puncturedLine S) (solutionSheaf S A hA) ∧
      ∀ z : puncturedLine S, Module.finrank ℂ ((solutionSheaf S A hA).presheaf.stalk z) = r := by
  let F := solutionSheaf S A hA
  let P := solutions hA
  have h (U : Opens (puncturedLine S)) (y : puncturedLine S) (hy : y ∈ U)
      (hg : Function.Bijective (P.germ U y hy)) :
      Function.Bijective ((solutionUnit S A hA).app (op U) ≫ F.presheaf.germ U y hy) := by
    let T := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) y
    have : IsIso (T.map (solutionUnit S A hA)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y _ P
    rw [← TopCat.Presheaf.stalkFunctor_map_germ]
    exact (ConcreteCategory.bijective_of_isIso (T.map (solutionUnit S A hA))).comp hg
  constructor
  · intro x
    obtain ⟨U, hx, he, hg⟩ := solution_neighborhood hA x
    refine ⟨U, hx, P.obj (op U), ?_, constant_on_open F U _ ((solutionUnit S A hA).app (op U))
      (fun y hy ↦ h U y hy (hg y hy))⟩
    exact (LinearEquiv.ofBijective _ he).symm.finiteDimensional
  · intro x
    obtain ⟨U, hx, he, hg⟩ := solution_neighborhood hA x
    let e := LinearEquiv.ofBijective _ he
    let a := LinearEquiv.ofBijective _ (h U x hx (hg x hx))
    exact (a.symm.trans e).finrank_eq.trans (by simp [Vec])

end WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted
