/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.Lines
public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.Quasinormal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import MathlibExt.Topology.Algebra.PeterWeyl

/-!
# One-parameter subgroups that meet the normalizer

Let `Q` be a topologically quasinormal subgroup of a locally compact group. If a one-parameter
subgroup takes a value in the normalizer of `Q` at a nonzero time, then it lies in the normalizer.
-/

public section

open Filter Topology MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33Wanted
open scoped Pointwise

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

/-! ### Compact groups -/

/-- Weil's lemma: a locally compact group in which the powers of `r` are dense is compact if powers
of `r` with nonzero exponents come arbitrarily close to `1`. -/
private lemma compactSpace_of_recurrent {T : Type} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [LocallyCompactSpace T] {r : T} (hd : DenseRange fun n : ℤ => r ^ n)
    (hr : ∀ U ∈ 𝓝 (1 : T), ∃ n : ℤ, n ≠ 0 ∧ r ^ n ∈ U) : CompactSpace T := by
  classical
  have h1 : ∀ U ∈ 𝓝 (1 : T), ∀ N : ℕ, ∃ n : ℕ, N < n ∧ r ^ n ∈ U := by
    intro U hU N
    obtain ⟨n, hn, hn1, hn2⟩ := hr ({x : T | x ^ (N + 1) ∈ U} ∩ {x : T | x⁻¹ ^ (N + 1) ∈ U})
      (inter_mem ((continuous_pow (N + 1)).continuousAt.preimage_mem_nhds (by simpa))
        ((continuous_inv.pow (N + 1)).continuousAt.preimage_mem_nhds (by simpa)))
    refine ⟨n.natAbs * (N + 1), by nlinarith [Int.natAbs_pos.mpr hn], ?_⟩
    rw [pow_mul, ← zpow_natCast r]
    rcases n.natAbs_eq with h | h
    · rwa [← h]
    · rwa [show (n.natAbs : ℤ) = -n by omega, zpow_neg]
  have h2 : ∀ x : T, ∀ U ∈ 𝓝 x, ∃ n : ℕ, 0 < n ∧ r ^ n ∈ U := by
    intro x U hU
    obtain ⟨_, hy, m, rfl⟩ := mem_closure_iff_nhds.mp (hd x) _ (interior_mem_nhds.mpr hU)
    obtain ⟨n, hn, hn'⟩ := h1 ((fun y => r ^ m * y) ⁻¹' U)
      ((continuous_const_mul _).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hy)) m.natAbs
    refine ⟨(m + n).toNat, by omega, ?_⟩
    rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add, zpow_natCast]
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : T)
  obtain ⟨S, hS⟩ := hV.elim_finite_subcover (fun n : ℕ => (fun x => r ^ (n + 1) * x) ⁻¹' interior V)
    (fun n => isOpen_interior.preimage (continuous_const_mul _)) fun x _ => by
      obtain ⟨n, hn, h⟩ := h2 x⁻¹ ((fun y => y * x) ⁻¹' interior V)
        ((continuous_mul_const x).continuousAt.preimage_mem_nhds
          (by simpa using interior_mem_nhds.mpr hV1))
      exact Set.mem_iUnion.mpr ⟨n - 1, by simpa [Nat.sub_add_cancel hn] using h⟩
  refine ⟨((Finset.range (S.sup id + 2)).isCompact_biUnion (f := fun n => (fun x => r ^ n * x) '' V)
    fun n _ => hV.image (continuous_const_mul _)).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  have hex : ∃ n : ℕ, 0 < n ∧ (r ^ n)⁻¹ * x ∈ V := h2 x ((fun y => y⁻¹ * x) ⁻¹' V)
    ((continuous_inv.mul continuous_const).continuousAt.preimage_mem_nhds (by simpa))
  obtain ⟨hn, hnV⟩ := Nat.find_spec hex
  set n := Nat.find hex
  refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr ?_, _, hnV, by simp⟩
  by_contra hlt
  obtain ⟨k, hk, hk'⟩ := Set.mem_iUnion₂.mp (hS hnV)
  have hkN : k ≤ S.sup id := Finset.le_sup (f := id) hk
  refine Nat.find_min hex (show n - (k + 1) < n by omega) ⟨by omega, ?_⟩
  convert interior_subset hk' using 1
  change _ = r ^ (k + 1) * ((r ^ n)⁻¹ * x)
  rw [← mul_assoc]
  congr 1
  rw [eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← pow_add]
  congr 1
  omega

open Matrix ComplexOrder in
private lemma exists_circle_subgroup {T : Type} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [CompactSpace T] [T2Space T] {p y : T} (hpy : p * y = y * p)
    (hy : y ≠ 1) : ∃ S : Subgroup (T × Circle), IsClosed (S : Set (T × Circle)) ∧
      (∃ c, (p, c) ∈ S) ∧ (y, 1) ∉ S := by
  obtain ⟨n, _, ρ, hc, h1, hm, hu, hne⟩ :=
    MathlibExt.Topology.Algebra.PeterWeylWanted.peter_weyl_point_separation hy
  let P : T → Module.End ℂ (Fin n → ℂ) := fun z => (ρ z).toLin'
  have hP (x z : T) (v : Fin n → ℂ) : P (x * z) v = P x (P z v) := by simp [P, hm]
  have hP1 (v : Fin n → ℂ) : P 1 v = v := by simp [P, h1]
  have hin (z : T) (u v : Fin n → ℂ) : star (P z u) ⬝ᵥ P z v = star u ⬝ᵥ v := by
    simp only [P, toLin'_apply, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp (hu z), vecMul_one]
  let W := LinearMap.range (P y - 1)
  have hWp : ∀ v ∈ W, P p v ∈ W := by
    rintro _ ⟨u, rfl⟩
    exact ⟨P p u, by simp [← hP, hpy]⟩
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr fun h => hne (toLin'.injective (by
    simpa [P, h1, sub_eq_zero, Module.End.one_eq_id] using LinearMap.range_eq_bot.mp h))
  obtain ⟨c, hcv⟩ := Module.End.exists_eigenvalue ((P p).restrict hWp)
  obtain ⟨v, hv⟩ := hcv.exists_hasEigenvector
  have hpv : P p v = c • (v : Fin n → ℂ) := congrArg Subtype.val hv.apply_eq_smul
  have hvv : star (v : Fin n → ℂ) ⬝ᵥ v ≠ 0 := fun h =>
    hv.2 (Subtype.ext (dotProduct_star_self_eq_zero.mp h))
  have hc1 : ‖c‖ = 1 := by
    have h2 := hin p v v
    rw [hpv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ hvv, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at h2
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq]
    exact_mod_cast h2
  refine ⟨{ carrier := {z | P z.1 v = (z.2 : ℂ) • (v : Fin n → ℂ)}
            one_mem' := by simp [hP1]
            mul_mem' := fun {a b} ha hb => ?_
            inv_mem' := fun {a} ha => ?_ }, ?_, ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc1⟩, hpv⟩,
    fun h => ?_⟩
  · change P (a.1 * b.1) v = ((a.2 * b.2 : Circle) : ℂ) • (v : Fin n → ℂ)
    rw [hP, show P b.1 v = _ from hb, map_smul, show P a.1 v = _ from ha, smul_smul,
      Circle.coe_mul, mul_comm]
  · change P a.1⁻¹ v = ((a.2⁻¹ : Circle) : ℂ) • (v : Fin n → ℂ)
    have h2 : P a.1⁻¹ (P a.1 v) = v := by rw [← hP, inv_mul_cancel, hP1]
    rw [show P a.1 v = _ from ha, map_smul] at h2
    rw [Circle.coe_inv, ← h2, smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul, h2]
  · refine isClosed_eq ?_ (by fun_prop)
    simp only [P, toLin'_apply]
    exact (hc.comp continuous_fst).matrix_mulVec continuous_const
  · have h2 : P y v = (v : Fin n → ℂ) := by simpa using (show P y v = _ from h)
    obtain ⟨u, hu⟩ := v.2
    refine hvv ?_
    nth_rewrite 2 [← hu]
    rw [LinearMap.sub_apply, one_apply_eq_self, dotProduct_sub, ← hin y v u, h2, sub_self]

/-! ### Conjugation along one-parameter subgroups -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Q : Subgroup G}

/-- A closed subgroup containing `Q` and `a s`, `s ≠ 0`, contains all `(a t)⁻¹ * Q * a t`. -/
lemma conj_mem_of_line (hQ : IsTopologicallyQuasinormal Q) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hQK : Q ≤ K) (a : Line G) {s : ℝ} (hs : s ≠ 0) (h : a.fn s ∈ K)
    (t : ℝ) {q : G} (hq : q ∈ Q) : (a.fn t)⁻¹ * q * a.fn t ∈ K := by
  have h1 : Tendsto (fun p : ℕ => (⌊(p : ℝ) * (t / s)⌋ : ℝ) / p * s) atTop (𝓝 t) := by
    simpa [div_mul_cancel₀ t hs] using (tendsto_floor_div (t / s)).mul_const s
  have h2 : Continuous fun x => (a.fn x)⁻¹ * q * a.fn x :=
    (a.cont.inv.mul continuous_const).mul a.cont
  refine hK.mem_of_frequently_of_tendsto (Nat.frequently_atTop_iff_infinite.mpr
    (Nat.infinite_setOfPred_prime.mono fun p hp => ?_)) ((h2.tendsto t).comp h1)
  refine conj_mem_of_pow_mem hQ hK hQK hp ?_ hq
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← a.npow, show (p : ℝ) * (⌊(p : ℝ) * (t / s)⌋ / p * s) = ⌊(p : ℝ) * (t / s)⌋ * s by
    field_simp, a.zpow]
  exact zpow_mem h _

private lemma conj_mem_of_escapes (hQ : IsTopologicallyQuasinormal Q) (a : Line G)
    (h : Escapes Q (a.fn 1)) (t : ℝ) {q : G} (hq : q ∈ Q) : (a.fn t)⁻¹ * q * a.fn t ∈ Q := by
  let b : ℝ → G := fun x => (a.fn x)⁻¹ * q * a.fn x
  have hb : Continuous b := (a.cont.inv.mul continuous_const).mul a.cont
  have hbH (x : ℝ) : b x ∈ hull Q (a.fn 1) :=
    conj_mem_of_line hQ (isClosed_hull _ _) (le_hull _ _) a one_ne_zero (mem_hull _ _) x hq
  obtain ⟨V, hV, hloc⟩ := h.exists_nhds hQ
  have hcl : IsClopen {x | b x ∈ Q} := by
    refine ⟨hQ.1.preimage hb, isOpen_iff_mem_nhds.mpr fun x hx => ?_⟩
    have h1 : Tendsto (fun z => (b x)⁻¹ * b z) (𝓝 x) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (b x)⁻¹)).mul (hb.tendsto x)
    filter_upwards [h1 hV] with z hz
    simpa using mul_mem hx (hloc _ (mul_mem (inv_mem (hbH x)) (hbH z)) hz)
  have := hcl.eq_univ ⟨0, by simpa [b, a.zero] using hq⟩
  exact (this ▸ Set.mem_univ t : t ∈ {x | b x ∈ Q})

variable [LocallyCompactSpace G]

private lemma conj_mem_of_mem_normalizer (hQ : IsTopologicallyQuasinormal Q) (a : Line G)
    (h1 : a.fn 1 ∈ Subgroup.normalizer (Q : Set G)) (t : ℝ) {q : G} (hq : q ∈ Q) :
    (a.fn t)⁻¹ * q * a.fn t ∈ Q := by
  by_cases hesc : Escapes Q (a.fn 1)
  · exact conj_mem_of_escapes hQ a hesc t hq
  let H := hull Q (a.fn 1)
  have hH : IsClosed (H : Set G) := isClosed_hull _ _
  have hQH : Q ≤ H := le_hull _ _
  have hHN : H ≤ Subgroup.normalizer (Q : Set G) :=
    hull_le Subgroup.le_normalizer h1 (isClosed_normalizer hQ.1)
  let D : AddSubgroup ℝ := {
    carrier := {x | a.fn x ∈ H}
    zero_mem' := by change a.fn 0 ∈ H; rw [a.zero]; exact H.one_mem
    add_mem' := fun {x y} hx hy => by change a.fn (x + y) ∈ H; rw [a.add]; exact mul_mem hx hy
    neg_mem' := fun {x} hx => by change a.fn (-x) ∈ H; rw [a.neg]; exact inv_mem hx }
  rcases D.dense_or_isCyclic with hD | ⟨⟨d, hd⟩, hD⟩
  · have ht : a.fn t ∈ H := closure_minimal (s := (D : Set ℝ)) (t := a.fn ⁻¹' (H : Set G))
      Set.Subset.rfl (hH.preimage a.cont) (hD t)
    simpa using (Subgroup.mem_normalizer_iff''.mp (hHN ht) q).mp hq
  have hDd {x : ℝ} (hx : a.fn x ∈ H) : ∃ n : ℤ, (n : ℝ) * d = x := by
    obtain ⟨n, hn⟩ := hD ⟨x, hx⟩
    exact ⟨n, by simpa [zsmul_eq_mul] using congrArg Subtype.val hn⟩
  have hd : a.fn d ∈ H := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := hDd (mem_hull _ _)
    simp at hn
  -- the quotient of the hull by `Q` is compact
  let B := Q.subgroupOf H
  have hBn : B.Normal := Subgroup.normal_subgroupOf_of_le_normalizer hHN
  have hBc : IsClosed (B : Set H) := hQ.1.preimage continuous_subtype_val
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  let π := QuotientGroup.mk' B
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hπQ {w : H} (hw : (w : G) ∈ Q) : π w = 1 := (QuotientGroup.eq_one_iff w).mpr hw
  let r : H := ⟨a.fn 1, mem_hull _ _⟩
  have hdense : DenseRange fun n : ℤ => π r ^ n := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective B z
    obtain ⟨y', hy', he⟩ := mem_of_mem_hull hQ y.2 (hH.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_closure.preimage hπ : IsClosed (π ⁻¹' closure (Set.range fun n : ℤ => π r ^ n))))
      fun n w hw => ⟨r ^ n * ⟨w, hQH hw⟩, subset_closure ⟨n, by
        rw [map_mul, map_zpow, hπQ (w := ⟨w, hQH hw⟩) hw, mul_one]⟩, rfl⟩
    rwa [← Subtype.ext he]
  have hcomp : CompactSpace (H ⧸ B) := compactSpace_of_recurrent hdense fun U hU => by
    have hU' : π ⁻¹' U ∈ 𝓝 (1 : H) := hπ.continuousAt.preimage_mem_nhds (by simpa)
    rw [nhds_subtype_eq_comap] at hU'
    obtain ⟨W, hW, hWU⟩ := hU'
    by_contra! hn
    refine hesc ⟨W, hW, fun n w hw hnw => ?_⟩
    by_contra hn0
    refine hn n hn0 ?_
    have : π (r ^ n * ⟨w, hQH hw⟩) ∈ U := hWU hnw
    rwa [map_mul, map_zpow, hπQ (w := ⟨w, hQH hw⟩) hw, mul_one] at this
  -- a closed subgroup of the product with the circle
  let y : H := ⟨(a.fn t)⁻¹ * q * a.fn t,
    conj_mem_of_line hQ hH hQH a one_ne_zero (mem_hull _ _) t hq⟩
  by_contra hy
  have hcomm : π ⟨a.fn d, hd⟩ * π y = π y * π ⟨a.fn d, hd⟩ := by
    refine congrFun (hdense.equalizer (continuous_const_mul (π ⟨a.fn d, hd⟩))
      (continuous_mul_const _) (funext fun n => ?_)) (π y)
    simp only [Function.comp_apply, ← map_zpow, ← map_mul]
    congr 1
    refine Subtype.ext ?_
    change a.fn d * a.fn 1 ^ n = a.fn 1 ^ n * a.fn d
    rw [← a.zpow, ← a.add, ← a.add, add_comm]
  obtain ⟨S, hS, ⟨c, hc⟩, hyS⟩ := exists_circle_subgroup hcomm
    fun h => hy ((QuotientGroup.eq_one_iff y).mp h)
  let β : Line Circle := ⟨fun x => Circle.exp (x * (Complex.arg c / d)),
    fun x y => by rw [add_mul, Circle.exp_add], by fun_prop⟩
  have hβ : β.fn d = c := by simp only [β]; rw [mul_div_cancel₀ _ hd0, Circle.exp_arg]
  have hβS {x : ℝ} (hx : a.fn x ∈ H) : (π ⟨a.fn x, hx⟩, β.fn x) ∈ S := by
    obtain ⟨n, rfl⟩ := hDd hx
    have := zpow_mem hc n
    rw [Prod.pow_mk, ← map_zpow, ← hβ, ← β.zpow] at this
    convert this using 4
    exact a.zpow n d
  obtain ⟨s, hs, hβs⟩ : ∃ s : ℝ, s ≠ 0 ∧ β.fn s = 1 := by
    by_cases he : Complex.arg c / d = 0
    · exact ⟨1, one_ne_zero, by simp [β, he]⟩
    · exact ⟨2 * Real.pi / (Complex.arg c / d), div_ne_zero (by positivity) he, by
        simp only [β]; rw [div_mul_cancel₀ _ he, Circle.exp_two_pi]⟩
  -- products of powers of `a s` with elements of `Q`, up to a bounded time, lie over `S`
  have hex : ∀ g ∈ (Subgroup.zpowers (a.fn s) : Set G) * (Q : Set G), ∃ φ ∈ Set.Icc (0 : ℝ) 1,
      ∃ h : H, (h : G) = a.fn (-(φ * d)) * g ∧ (π h, β.fn (-(φ * d))) ∈ S := by
    rintro _ ⟨_, ⟨n, rfl⟩, w, hw, rfl⟩
    have he : -(Int.fract (n * s / d) * d) + n * s = ⌊n * s / d⌋ * d := by
      rw [← Int.self_sub_floor]
      linear_combination -div_mul_cancel₀ (n * s) hd0
    have hm : a.fn (⌊n * s / d⌋ * d) ∈ H := by rw [a.zpow]; exact zpow_mem hd _
    refine ⟨Int.fract (n * s / d), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨_, hm⟩ * ⟨w, hQH hw⟩, ?_, ?_⟩
    · change a.fn _ * w = a.fn _ * (a.fn s ^ n * w)
      rw [← mul_assoc, ← a.zpow, ← a.add, he]
    · rw [map_mul, hπQ (w := ⟨w, hQH hw⟩) hw, mul_one]
      convert hβS hm using 2
      rw [← he, β.add, β.zpow, hβs, one_zpow, mul_one]
  choose! φ hφ κ hκ hκS using hex
  have hys : (y : G) ∈ closure ((Subgroup.zpowers (a.fn s) : Set G) * (Q : Set G)) := by
    rw [← coe_closure_sup hQ]
    exact conj_mem_of_line hQ (isClosed_hull _ _) (le_hull _ _) a hs (mem_hull _ _) t hq
  obtain ⟨F, hF, hFy⟩ := mem_closure_iff_ultrafilter.mp hys
  obtain ⟨φ₀, -, hφ₀⟩ := isCompact_Icc.ultrafilter_le_nhds' (F.map φ)
    (show φ ⁻¹' Set.Icc 0 1 ∈ F from mem_of_superset hF fun g hg => hφ g hg)
  have hφ₀ : Tendsto (fun g => -(φ g * d)) F (𝓝 (-(φ₀ * d))) := (Tendsto.mul_const d hφ₀).neg
  have hκ₀ : Tendsto (fun g => (κ g : G)) F (𝓝 (a.fn (-(φ₀ * d)) * y)) :=
    (((a.cont.tendsto _).comp hφ₀).mul hFy).congr' (mem_of_superset hF fun g hg => (hκ g hg).symm)
  have hh₀ : a.fn (-(φ₀ * d)) * y ∈ H :=
    hH.mem_of_tendsto hκ₀ (Eventually.of_forall fun g => (κ g).2)
  have h2 : (π ⟨_, hh₀⟩, β.fn (-(φ₀ * d))) ∈ S := hS.mem_of_tendsto
    (((hπ.tendsto _).comp (tendsto_subtype_rng.mpr hκ₀)).prodMk_nhds ((β.cont.tendsto _).comp hφ₀))
    (mem_of_superset hF fun g hg => hκS g hg)
  have h3 : a.fn (-(φ₀ * d)) ∈ H := by simpa using mul_mem hh₀ (inv_mem y.2)
  refine hyS ?_
  convert mul_mem (inv_mem (hβS h3)) h2 using 1
  rw [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel, ← map_inv, ← map_mul]
  congr 2
  exact Subtype.ext (inv_mul_cancel_left _ _).symm

/-- A one-parameter subgroup that normalizes `Q` at one nonzero time normalizes it at all times. -/
theorem line_mem_normalizer (hQ : IsTopologicallyQuasinormal Q) (a : Line G) {s : ℝ} (hs : s ≠ 0)
    (h : a.fn s ∈ Subgroup.normalizer (Q : Set G)) (t : ℝ) :
    a.fn t ∈ Subgroup.normalizer (Q : Set G) := by
  have key (t : ℝ) (q : G) (hq : q ∈ Q) : (a.fn t)⁻¹ * q * a.fn t ∈ Q := by
    have := conj_mem_of_mem_normalizer hQ (s • a) (by simpa using h) (t / s) hq
    rwa [smul_fn, mul_div_cancel₀ t hs] at this
  refine Subgroup.mem_normalizer_iff.mpr fun q => ⟨fun hq => ?_, fun hq => ?_⟩
  · simpa [a.neg] using key (-t) q hq
  · simpa [mul_assoc] using key t _ hq

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
