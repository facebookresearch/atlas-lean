/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Veronese
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Pack
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PlaneBasic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.PSeries

/-!
# Primitive vectors, divisibility and sums over pairs of points
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset

variable {n : ℕ}

/-- If `K` divides `c * y i` for every coordinate of a primitive vector, then `K ∣ c`. -/
private lemma dvd_of_dvd_mul_prim {y : Fin (n + 1) → ℤ} (hy : IsPrim n y) {K c : ℤ}
    (h : ∀ i, K ∣ c * y i) : K ∣ c := by
  obtain ⟨u, hu⟩ := Planes.prim_bezout hy
  have : c = ∑ i, u i * (c * y i) := by
    rw [show ∑ i, u i * (c * y i) = c * ∑ i, u i * y i by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring, hu, mul_one]
  rw [this]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _

/-- An integer relation of a primitive vector `y` takes values divisible by `K` on vectors all of
whose minors with `y` are divisible by `K`. -/
private lemma dvd_rel {y z : Fin (n + 1) → ℤ} (hy : IsPrim n y) {K : ℤ}
    (hz : ∀ i j, K ∣ z i * y j - z j * y i) {ℓ : Fin (n + 1) → ℤ}
    (hℓ : ∑ k, ℓ k * y k = 0) : K ∣ ∑ k, ℓ k * z k := by
  refine dvd_of_dvd_mul_prim hy fun i => ?_
  have e : (∑ k, ℓ k * z k) * y i = ∑ k, ℓ k * (z k * y i - z i * y k) + z i * ∑ k, ℓ k * y k := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [e, hℓ, mul_zero, add_zero]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hz k i) _

/-- Integer vectors proportional over `ℝ` to a primitive integer vector are integer multiples of
it. -/
lemma int_multiple {y z : Fin (n + 1) → ℤ} (hy : IsPrim n y) {s : ℝ}
    (hs : ∀ i, (z i : ℝ) = s * y i) : ∃ k : ℤ, ∀ i, z i = k * y i := by
  obtain ⟨u, hu⟩ := Planes.prim_bezout hy
  refine ⟨∑ i, u i * z i, fun j => ?_⟩
  have hs' : (∑ i, u i * z i : ℝ) = s := by
    have : (∑ i, (u i : ℝ) * z i) = s * ∑ i, (u i : ℝ) * y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hs i]; ring
    rw [this]
    have h1 : (∑ i, (u i : ℝ) * y i) = 1 := by exact_mod_cast hu
    rw [h1, mul_one]
  have : (z j : ℝ) = ((∑ i, u i * z i : ℤ) : ℝ) * y j := by
    push_cast; rw [hs', hs j]
  exact_mod_cast this

private noncomputable abbrev toR := Planes.iv (n := n)

private lemma toR_sub (x x' : Fin (n + 1) → ℤ) : toR (x - x') = toR x - toR x' := by
  ext i; simp [toR, Planes.iv_apply]

private lemma norm_toR (x : Fin (n + 1) → ℤ) : ‖toR x‖ = pnorm n x := by
  rw [EuclideanSpace.norm_eq, pnorm]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp [toR, Planes.iv_apply, Real.norm_eq_abs, sq_abs]

private lemma inner_toR (x y : Fin (n + 1) → ℤ) :
    inner ℝ (toR x) (toR y) = ∑ i, (x i : ℝ) * y i := by
  simp [toR, Planes.iv_apply, PiLp.inner_apply, mul_comm]

private lemma gram_eq (x y : Fin (n + 1) → ℤ) :
    gram x y = ‖toR x‖ ^ 2 * ‖toR y‖ ^ 2 - inner ℝ (toR x) (toR y) ^ 2 := by
  rw [norm_toR, norm_toR, inner_toR, pnorm, pnorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    sq_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

variable (w : EuclideanSpace ℝ (Fin (n + 1)))

/-- Orthogonal projection onto the complement of the span of `w` (the identity for `w = 0`). -/
private noncomputable def proj (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  v - (inner ℝ v w / ‖w‖ ^ 2) • w

variable {w}

private lemma inner_proj (hw : w ≠ 0) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (proj w v) w = 0 := by
  have : ‖w‖ ^ 2 ≠ 0 := by positivity
  simp only [proj, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  field_simp; ring

private lemma proj_sub (v v' : EuclideanSpace ℝ (Fin (n + 1))) :
    proj w (v - v') = proj w v - proj w v' := by
  simp only [proj, inner_sub_left, sub_div, sub_smul]; abel

private lemma norm_proj_sq (hw : w ≠ 0) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖proj w v‖ ^ 2 * ‖w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2 := by
  have h : ‖w‖ ^ 2 ≠ 0 := by positivity
  rw [← real_inner_self_eq_norm_sq (proj w v)]
  simp only [proj, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v w, RCLike.conj_to_real]
  field_simp; ring

private lemma inner_rel_proj {c : EuclideanSpace ℝ (Fin (n + 1))} (hc : inner ℝ c w = 0)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : inner ℝ c (proj w v) = inner ℝ c v := by
  simp [proj, inner_sub_right, inner_smul_right, hc]

private lemma minor_dvd_of_pgcd {x y : Fin (n + 1) → ℤ} {K : ℤ} (h : K ∣ pgcd x y)
    (i j : Fin (n + 1)) :
    K ∣ x i * y j - x j * y i :=
  h.trans (Finset.gcd_dvd (f := fun p : Fin (n + 1) × Fin (n + 1) => x p.1 * y p.2 - x p.2 * y p.1)
    (Finset.mem_univ (i, j)))

/-- If primitive nonzero `y` has `n` independent integer relations of length at most `L`, distinct
orthogonal projections onto the complement of `y` of integer points with `K ∣ pgcd x y` satisfy
`K ≤ L` times their distance. -/
private lemma sep {y : Fin (n + 1) → ℤ} (hy : IsPrim n y) (hy0 : y ≠ 0) {L : ℝ}
    {ℓ : Fin n → Fin (n + 1) → ℤ} (hℓ : LinearIndependent ℝ (fun j i => (ℓ j i : ℝ)))
    (hℓy : ∀ j, ∑ i, ℓ j i * y i = 0 ∧ pnorm n (ℓ j) ≤ L) {K : ℕ}
    {x x' : Fin (n + 1) → ℤ} (hx : (K : ℤ) ∣ pgcd x y) (hx' : (K : ℤ) ∣ pgcd x' y)
    (hne : proj (toR y) (toR x) ≠ proj (toR y) (toR x')) :
    (K : ℝ) ≤ L * ‖proj (toR y) (toR x) - proj (toR y) (toR x')‖ := by
  set z := x - x'
  have hy0' : toR y ≠ 0 := by
    intro h; apply hy0; funext i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i) h
    simpa [toR, Planes.iv_apply] using this
  have hz : ∀ i j, (K : ℤ) ∣ z i * y j - z j * y i := by
    intro i j
    have e : z i * y j - z j * y i = (x i * y j - x j * y i) - (x' i * y j - x' j * y i) := by
      simp only [z, Pi.sub_apply]; ring
    rw [e]; exact dvd_sub (minor_dvd_of_pgcd hx i j) (minor_dvd_of_pgcd hx' i j)
  have hdiv : ∀ j, (K : ℤ) ∣ ∑ k, ℓ j k * z k := fun j => dvd_rel hy hz (hℓy j).1
  set v := proj (toR y) (toR z)
  have hv : v = proj (toR y) (toR x) - proj (toR y) (toR x') := by
    simp only [v, z, toR_sub, proj_sub]
  have hv0 : v ≠ 0 := by rw [hv]; exact sub_ne_zero.mpr hne
  have hrel : ∀ j, inner ℝ (toR (ℓ j)) (toR y) = 0 := fun j => by
    rw [inner_toR]; exact_mod_cast (hℓy j).1
  obtain ⟨j, hj⟩ : ∃ j, ∑ k, ℓ j k * z k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hv0
    have hperp : (fun i => (WithLp.ofLp v) i) ∈ FanoAlg.Perp (fun i => (y i : ℝ)) := by
      have := inner_proj hy0' (toR z)
      simp only [FanoAlg.Perp, Set.mem_ofPred_eq]
      simpa [PiLp.inner_apply, toR, Planes.iv_apply, mul_comm, v] using this
    have hspan := perp_span hy0 hℓ (fun j => (hℓy j).1) hperp
    have hzero : ∑ i, (WithLp.ofLp v) i * (z i : ℝ) = 0 := by
      let φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun c => ∑ i, c i * (z i : ℝ)
          map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r a => by simp [Finset.mul_sum, mul_assoc] }
      have hle : Submodule.span ℝ (Set.range fun j i => (ℓ j i : ℝ)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk]
        exact_mod_cast hall j
      exact LinearMap.mem_ker.mp (hle hspan)
    have hinner : inner ℝ v (toR z) = 0 := by
      simpa [PiLp.inner_apply, toR, Planes.iv_apply, mul_comm] using hzero
    have : inner ℝ v v = 0 := by
      have e : toR z = v + (inner ℝ (toR z) (toR y) / ‖toR y‖ ^ 2) • toR y := by
        simp [v, proj]
      rw [e, inner_add_right, inner_smul_right, real_inner_comm, inner_proj hy0' (toR z),
        mul_zero, add_zero] at hinner
      exact hinner
    exact inner_self_eq_zero.mp this
  have hK' : (K : ℝ) ≤ |(∑ k, ℓ j k * z k : ℤ)| := by
    have := Int.le_of_dvd (abs_pos.mpr hj) ((dvd_abs _ _).mpr (hdiv j))
    exact_mod_cast this
  calc (K : ℝ) ≤ |((∑ k, ℓ j k * z k : ℤ) : ℝ)| := by exact_mod_cast hK'
    _ = |inner ℝ (toR (ℓ j)) v| := by
        rw [inner_rel_proj (hrel j), inner_toR]; push_cast; rfl
    _ ≤ ‖toR (ℓ j)‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ L * ‖v‖ := by
        rw [norm_toR]; exact mul_le_mul_of_nonneg_right (hℓy j).2 (norm_nonneg _)
    _ = _ := by rw [hv]

/-- For `D ≥ 0`, a finite set of integers of diameter at most `D` has at most `D + 1` elements. -/
private lemma card_int_le {T : Finset ℤ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ T, ∀ b ∈ T, |((a - b : ℤ) : ℝ)| ≤ D) :
    (T.card : ℝ) ≤ D + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp; linarith
  set a₀ := T.min' hT
  have hsub : T ⊆ Finset.Icc a₀ (a₀ + ⌊D⌋) := by
    intro b hb
    rw [Finset.mem_Icc]
    refine ⟨T.min'_le b hb, ?_⟩
    have := h b hb a₀ (T.min'_mem hT)
    have hb0 : a₀ ≤ b := T.min'_le b hb
    rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hb0)] at this
    have : b - a₀ ≤ ⌊D⌋ := Int.le_floor.mpr (by exact_mod_cast this)
    omega
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have : ((a₀ + ⌊D⌋ + 1 - a₀).toNat : ℝ) ≤ D + 1 := by
    rw [show a₀ + ⌊D⌋ + 1 - a₀ = ⌊D⌋ + 1 by ring]
    have hz : 0 ≤ ⌊D⌋ + 1 := by have := Int.floor_nonneg.mpr hD; omega
    have e : (((⌊D⌋ + 1).toNat : ℕ) : ℝ) = ((⌊D⌋ + 1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
    rw [e]; push_cast; linarith [Int.floor_le D]
  exact (by exact_mod_cast hc : (T.card : ℝ) ≤ ((a₀ + ⌊D⌋ + 1 - a₀).toNat : ℝ)).trans this

private lemma proj_eq_iff_multiple {y : Fin (n + 1) → ℤ} (hy : IsPrim n y)
    {x x' : Fin (n + 1) → ℤ} (h : proj (toR y) (toR x) = proj (toR y) (toR x')) :
    ∃ k : ℤ, ∀ i, x i - x' i = k * y i := by
  have h0 : proj (toR y) (toR (x - x')) = 0 := by rw [toR_sub, proj_sub, h, sub_self]
  set c := inner ℝ (toR (x - x')) (toR y) / ‖toR y‖ ^ 2
  have hc : toR (x - x') = c • toR y := by
    have := h0; simp only [proj, sub_eq_zero] at this; exact this
  refine int_multiple hy (s := c) fun i => ?_
  have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i) hc
  simpa [toR, Planes.iv_apply] using this

open Classical in
/-- For primitive nonzero `y` with `n` independent relations of length at most `L > 0`, `K ≥ 1` and
`B,t ≥ 0`, a finite set of integer points of norm at most `B` with `K ∣ pgcd x y` and distance in
`(0,t]` from the line through `y` has at most `(2B/|y| + 1)(1 + 2tL/K)^n` elements. -/
private theorem count_near {y : Fin (n + 1) → ℤ} (hy : IsPrim n y) (hy0 : y ≠ 0)
    {L : ℝ} (hL : 0 < L)
    {ℓ : Fin n → Fin (n + 1) → ℤ} (hℓ : LinearIndependent ℝ (fun j i => (ℓ j i : ℝ)))
    (hℓy : ∀ j, ∑ i, ℓ j i * y i = 0 ∧ pnorm n (ℓ j) ≤ L) {K : ℕ} (hK : 1 ≤ K) {B t : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t) (S : Finset (Fin (n + 1) → ℤ))
    (hS : ∀ x ∈ S, pnorm n x ≤ B ∧ (K : ℤ) ∣ pgcd x y ∧ proj (toR y) (toR x) ≠ 0 ∧
      ‖proj (toR y) (toR x)‖ ≤ t) :
    (S.card : ℝ) ≤ (2 * B / pnorm n y + 1) * (1 + 2 * t * L / K) ^ n := by
  have hy0' : toR y ≠ 0 := by
    intro h; apply hy0; funext i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i) h
    simpa [toR, Planes.iv_apply] using this
  have hny : 0 < pnorm n y := by rw [← norm_toR]; exact norm_pos_iff.mpr hy0'
  set U : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := (ℝ ∙ toR y)ᗮ
  have hmem : ∀ v, proj (toR y) v ∈ U := fun v => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact inner_proj hy0' v
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  have hdim : Module.finrank ℝ U = n := Submodule.finrank_orthogonal_span_singleton hy0'
  let f : (Fin (n + 1) → ℤ) → U := fun x => ⟨proj (toR y) (toR x), hmem _⟩
  set P := S.image f
  have hKL : 0 < (K : ℝ) / L := by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    positivity
  have hP : (P.card : ℝ) ≤ (1 + 2 * t / (K / L)) ^ Module.finrank ℝ U := by
    refine FanoPack.card_le_of_separated (Module.finBasis ℝ U).addHaar P hKL ht ?_ ?_
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact (hS x hx).2.2.2
    · intro p hp q hq hpq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hq
      have hne : proj (toR y) (toR x) ≠ proj (toR y) (toR x') := fun h => hpq (Subtype.ext h)
      have := sep hy hy0 hℓ hℓy (hS x hx).2.1 (hS x' hx').2.1 hne
      rw [div_le_iff₀ hL]
      have e : ‖f x - f x'‖ = ‖proj (toR y) (toR x) - proj (toR y) (toR x')‖ := rfl
      rw [e]; linarith
  rw [hdim, show 2 * t / (K / L) = 2 * t * L / K by field_simp] at hP
  set D := 2 * B / pnorm n y
  have hD : 0 ≤ D := by positivity
  have hfib : ∀ b ∈ P, (S.filter fun x => f x = b).card ≤ ⌊D⌋₊ + 1 := by
    intro b hb
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hb
    set Fb := S.filter fun x => f x = f x₀
    have hk : ∀ x ∈ Fb, ∃ k : ℤ, ∀ i, x₀ i - x i = k * y i := by
      intro x hx
      have := (Finset.mem_filter.mp hx).2
      exact proj_eq_iff_multiple hy (congrArg Subtype.val this).symm
    choose! kf hkf using hk
    have hinj : Set.InjOn kf Fb := by
      intro x hx x' hx' h
      funext i
      have := hkf x hx i; have := hkf x' hx' i
      rw [h] at *; linarith
    have hdiam : ∀ a ∈ Fb.image kf, ∀ b ∈ Fb.image kf, |((a - b : ℤ) : ℝ)| ≤ D := by
      intro a ha b hb'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hb'
      have hxB := (hS x (Finset.mem_filter.mp hx).1).1
      have hxB' := (hS x' (Finset.mem_filter.mp hx').1).1
      have hrel : toR (x' - x) = ((kf x - kf x' : ℤ) : ℝ) • toR y := by
        ext i; simp only [toR, Planes.iv_apply, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 := hkf x hx i; have h2 := hkf x' hx' i
        push_cast
        have : (x' i : ℝ) - x i = ((kf x : ℝ) - kf x') * y i := by
          have e1 : (x₀ i : ℝ) - x i = kf x * y i := by exact_mod_cast h1
          have e2 : (x₀ i : ℝ) - x' i = kf x' * y i := by exact_mod_cast h2
          linarith
        exact this
      have hnorm : ‖toR (x' - x)‖ = |((kf x - kf x' : ℤ) : ℝ)| * pnorm n y := by
        rw [hrel, norm_smul, Real.norm_eq_abs, norm_toR]
      have htri : ‖toR (x' - x)‖ ≤ 2 * B := by
        rw [toR_sub]
        calc ‖toR x' - toR x‖ ≤ ‖toR x'‖ + ‖toR x‖ := norm_sub_le _ _
          _ ≤ 2 * B := by rw [norm_toR, norm_toR]; linarith
      rw [le_div_iff₀ hny]
      linarith
    have hc := card_int_le hD hdiam
    rw [Finset.card_image_of_injOn hinj] at hc
    have : Fb.card ≤ ⌊D⌋₊ + 1 := by
      have h' : (Fb.card : ℝ) < ⌊D⌋₊ + 1 + 1 := by
        linarith [Nat.lt_floor_add_one D]
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h')
    exact this
  have hcard := Finset.card_le_mul_card_image S (⌊D⌋₊ + 1) hfib
  calc (S.card : ℝ) ≤ ((⌊D⌋₊ + 1 : ℕ) : ℝ) * P.card := by exact_mod_cast hcard
    _ ≤ (D + 1) * (1 + 2 * t * L / K) ^ n := by
        gcongr
        · push_cast; linarith [Nat.floor_le hD]

private lemma gram_eq_proj {y : Fin (n + 1) → ℤ} (hy0' : toR y ≠ 0) (x : Fin (n + 1) → ℤ) :
    gram x y = ‖proj (toR y) (toR x)‖ ^ 2 * ‖toR y‖ ^ 2 := by
  rw [gram_eq, norm_proj_sq hy0']

open Classical in
/-- For `n ≥ 3`, `B,L,θ > 0`, `K ≥ 1` and primitive `L`-balanced `y` with `B/2 < |y|`, a bound on
the sum of `1 / gram x y` over a finite set with `|x| ≤ B`, `K ∣ pgcd x y` and
`0 < gram x y ≤ θ²B²|y|²`. -/
private theorem pair_sum_y {y : Fin (n + 1) → ℤ} (hn : 3 ≤ n) (hy : IsPrim n y) (hy0 : y ≠ 0)
    {B : ℝ} (hB : 0 < B) (hyB : B / 2 < pnorm n y) {L : ℝ} (hL : 0 < L)
    {ℓ : Fin n → Fin (n + 1) → ℤ} (hℓ : LinearIndependent ℝ (fun j i => (ℓ j i : ℝ)))
    (hℓy : ∀ j, ∑ i, ℓ j i * y i = 0 ∧ pnorm n (ℓ j) ≤ L) {K : ℕ} (hK : 1 ≤ K) {θ : ℝ}
    (hθ : 0 < θ) (X : Finset (Fin (n + 1) → ℤ)) (hX : ∀ x ∈ X, pnorm n x ≤ B) :
    ∑ x ∈ X.filter (fun x => (K : ℤ) ∣ pgcd x y ∧ 0 < gram x y ∧
        gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2), 1 / gram x y ≤
      8 * (5 * 3 ^ n) * (θ * B * L / K) ^ n / (θ * B) ^ 2 / pnorm n y ^ 2 := by
  have hy0' : toR y ≠ 0 := by
    intro h; apply hy0; funext i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i) h
    simpa [toR, Planes.iv_apply] using this
  have hny : 0 < pnorm n y := by rw [← norm_toR]; exact norm_pos_iff.mpr hy0'
  set S := X.filter (fun x => (K : ℤ) ∣ pgcd x y ∧ 0 < gram x y ∧
      gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2)
  set r : (Fin (n + 1) → ℤ) → ℝ := fun x => ‖proj (toR y) (toR x)‖
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  set m := (K : ℝ) / L
  have hm : 0 < m := by positivity
  have hgr : ∀ x, gram x y = r x ^ 2 * pnorm n y ^ 2 := fun x => by
    rw [gram_eq_proj hy0', norm_toR]
  have hrng : ∀ x ∈ S, m ≤ r x ∧ r x ≤ θ * B := by
    intro x hx
    obtain ⟨hxX, hK', hg0, hg1⟩ := Finset.mem_filter.mp hx
    have hpne : proj (toR y) (toR x) ≠ 0 := by
      intro h
      have h0 : r x = 0 := by simp only [r]; rw [h, norm_zero]
      rw [hgr x, h0] at hg0; simp at hg0
    constructor
    · have hz0 : toR (0 : Fin (n + 1) → ℤ) = 0 := Planes.iv_zero
      have hz : proj (toR y) (toR (0 : Fin (n + 1) → ℤ)) = 0 := by
        rw [hz0]; simp [proj]
      have h0 : (K : ℤ) ∣ pgcd 0 y := by
        have : pgcd 0 y = 0 := Finset.gcd_eq_zero_iff.mpr fun p _ => by simp
        rw [this]; exact dvd_zero _
      have := sep hy hy0 hℓ hℓy hK' h0 (by rw [hz]; exact hpne)
      rw [hz, sub_zero] at this
      rw [div_le_iff₀ hL]; linarith
    · rw [hgr x] at hg1
      have h2 : r x ^ 2 ≤ (θ * B) ^ 2 := by
        have := le_of_mul_le_mul_right (by nlinarith [hg1] :
          r x ^ 2 * pnorm n y ^ 2 ≤ (θ * B) ^ 2 * pnorm n y ^ 2) (by positivity)
        exact this
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp h2
  rcases S.eq_empty_or_nonempty with hSe | ⟨x₀, hx₀⟩
  · rw [hSe, Finset.sum_empty]; positivity
  have hmt : m ≤ θ * B := (hrng x₀ hx₀).1.trans (hrng x₀ hx₀).2
  have hN : ∀ t, m ≤ t → ((S.filter fun x => r x ≤ t).card : ℝ) ≤ (5 * 3 ^ n) * (t / m) ^ n := by
    intro t ht
    have ht0 : 0 ≤ t := hm.le.trans ht
    have hc := count_near hy hy0 hL hℓ hℓy hK (B := B) hB.le ht0 (S.filter fun x => r x ≤ t)
      (fun x hx => by
        obtain ⟨hxS, hxt⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxX, hK', hg0, -⟩ := Finset.mem_filter.mp hxS
        refine ⟨hX x hxX, hK', ?_, hxt⟩
        intro h
        have h0 : r x = 0 := by simp only [r]; rw [h, norm_zero]
        rw [hgr x, h0] at hg0; simp at hg0)
    refine hc.trans ?_
    have h1 : 2 * B / pnorm n y + 1 ≤ 5 := by
      have : 2 * B / pnorm n y ≤ 4 := by rw [div_le_iff₀ hny]; linarith
      linarith
    have h2 : 1 + 2 * t * L / K ≤ 3 * (t / m) := by
      have h1m : 1 ≤ t / m := (one_le_div hm).mpr ht
      have e : 2 * t * L / K = 2 * (t / m) := by simp only [m]; field_simp
      rw [e]; linarith
    calc (2 * B / pnorm n y + 1) * (1 + 2 * t * L / K) ^ n ≤ 5 * (3 * (t / m)) ^ n := by
          gcongr
    _ = 5 * 3 ^ n * (t / m) ^ n := by rw [mul_pow]; ring
  have hd := FanoPack.dyadic_sum_pow (s := 2) S r hm hmt (by positivity) hn hrng hN
  rw [show (2 : ℝ) ^ (2 + 1 : ℕ) = 8 by norm_num] at hd
  calc ∑ x ∈ S, 1 / gram x y = (∑ x ∈ S, 1 / r x ^ 2) / pnorm n y ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by rw [hgr x]; field_simp
    _ ≤ 8 * (5 * 3 ^ n) * (θ * B / m) ^ n / (θ * B) ^ 2 / pnorm n y ^ 2 := by gcongr
    _ = 8 * (5 * 3 ^ n) * (θ * B * L / K) ^ n / (θ * B) ^ 2 / pnorm n y ^ 2 := by
        congr 4; simp only [m]; field_simp

/-- If `gram x y > 0`, the gcd of the point minors is nonzero. -/
lemma pgcd_ne_zero {x y : Fin (n + 1) → ℤ} (h : 0 < gram x y) : pgcd x y ≠ 0 := by
  intro h0
  have hall : ∀ i j, x i * y j - x j * y i = 0 := fun i j =>
    Finset.gcd_eq_zero_iff.mp h0 (i, j) (Finset.mem_univ _)
  have hl := lagrange (fun _ : Fin (n + 1) => (1 : ℝ)) (fun i => (x i : ℝ)) (fun i => (y i : ℝ))
  have : gram x y = 0 := by
    unfold gram
    simp only [one_mul] at hl
    rw [show (∑ i, (x i : ℝ) * y i) = ∑ i, (x i : ℝ) * y i from rfl, hl]
    have : ∀ i j, ((x i : ℝ) * y j - x j * y i) = 0 := fun i j => by exact_mod_cast hall i j
    simp [this]
  linarith

open Classical in
/-- For `n ≥ 4`, `B,L,θ > 0`, `q ≥ 1` and primitive `L`-balanced `y` with `B/2 < |y|`, a bound on
the sum of `pgcd² / gram` over a finite set with `|x| ≤ B`, `q ∣ pgcd x y` and
`0 < gram x y ≤ θ²B²|y|²`. -/
theorem pair_sum_y_weighted {y : Fin (n + 1) → ℤ} (hn : 4 ≤ n) (hy : IsPrim n y) (hy0 : y ≠ 0)
    {B : ℝ} (hB : 0 < B) (hyB : B / 2 < pnorm n y) {L : ℝ} (hL : 0 < L)
    {ℓ : Fin n → Fin (n + 1) → ℤ} (hℓ : LinearIndependent ℝ (fun j i => (ℓ j i : ℝ)))
    (hℓy : ∀ j, ∑ i, ℓ j i * y i = 0 ∧ pnorm n (ℓ j) ≤ L) {q : ℕ} (hq : 1 ≤ q) {θ : ℝ}
    (hθ : 0 < θ) (X : Finset (Fin (n + 1) → ℤ)) (hX : ∀ x ∈ X, pnorm n x ≤ B) :
    ∑ x ∈ X.filter (fun x => (q : ℤ) ∣ pgcd x y ∧ 0 < gram x y ∧
        gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2), (pgcd x y : ℝ) ^ 2 / gram x y ≤
      2 * (8 * (5 * 3 ^ n) * (θ * B * L) ^ n / (θ * B) ^ 2 / pnorm n y ^ 2) *
        (q : ℝ) ^ 2 / (q : ℝ) ^ n := by
  set Xf := X.filter (fun x => (q : ℤ) ∣ pgcd x y ∧ 0 < gram x y ∧
      gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2)
  set c := 8 * (5 * 3 ^ n) * (θ * B * L) ^ n / (θ * B) ^ 2 / pnorm n y ^ 2
  have hc : 0 ≤ c := by
    have : 0 ≤ pnorm n y := Real.sqrt_nonneg _
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  -- the reduced gcd
  let g : (Fin (n + 1) → ℤ) → ℕ := fun x => (pgcd x y).natAbs / q
  have hg : ∀ x ∈ Xf, (pgcd x y).natAbs = q * g x ∧ 1 ≤ g x := by
    intro x hx
    obtain ⟨-, hqd, hg0, -⟩ := Finset.mem_filter.mp hx
    have hqd' : q ∣ (pgcd x y).natAbs := Int.natCast_dvd.mp hqd
    have hne := pgcd_ne_zero hg0
    refine ⟨(Nat.mul_div_cancel' hqd').symm, ?_⟩
    have : 0 < (pgcd x y).natAbs := Int.natAbs_pos.mpr hne
    exact Nat.div_pos (Nat.le_of_dvd this hqd') hq
  set T := Xf.image g
  have hT : ∀ D ∈ T, 1 ≤ D := by
    intro D hD; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hD; exact (hg x hx).2
  calc ∑ x ∈ Xf, (pgcd x y : ℝ) ^ 2 / gram x y
      = ∑ D ∈ T, ∑ x ∈ Xf.filter (fun x => g x = D), (pgcd x y : ℝ) ^ 2 / gram x y := by
        rw [Finset.sum_fiberwise_of_maps_to]; intro x hx; exact Finset.mem_image_of_mem g hx
    _ ≤ ∑ D ∈ T, ((q : ℝ) * D) ^ 2 * (c / ((q : ℝ) * D) ^ n) := by
        refine Finset.sum_le_sum fun D hD => ?_
        have hsub : Xf.filter (fun x => g x = D) ⊆ X.filter (fun x => ((q * D : ℕ) : ℤ) ∣ pgcd x y ∧
            0 < gram x y ∧ gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2) := by
          intro x hx
          obtain ⟨hxf, hgD⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxX, -, h1, h2⟩ := Finset.mem_filter.mp hxf
          refine Finset.mem_filter.mpr ⟨hxX, ?_, h1, h2⟩
          have := (hg x hxf).1
          rw [hgD] at this
          exact Int.natCast_dvd.mpr (this ▸ dvd_refl _)
        have hD1 := hT D hD
        have hK : 1 ≤ q * D := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hps := pair_sum_y (by omega) hy hy0 hB hyB hL hℓ hℓy hK hθ X hX
        calc ∑ x ∈ Xf.filter (fun x => g x = D), (pgcd x y : ℝ) ^ 2 / gram x y
            = ∑ x ∈ Xf.filter (fun x => g x = D), ((q : ℝ) * D) ^ 2 * (1 / gram x y) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              obtain ⟨hxf, hgD⟩ := Finset.mem_filter.mp hx
              have h1 := (hg x hxf).1
              rw [hgD] at h1
              have : (pgcd x y : ℝ) ^ 2 = ((q : ℝ) * D) ^ 2 := by
                rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, h1]; push_cast; ring
              rw [this]; ring
          _ = ((q : ℝ) * D) ^ 2 * ∑ x ∈ Xf.filter (fun x => g x = D), 1 / gram x y := by
              rw [Finset.mul_sum]
          _ ≤ ((q : ℝ) * D) ^ 2 * ∑ x ∈ X.filter (fun x => ((q * D : ℕ) : ℤ) ∣ pgcd x y ∧
              0 < gram x y ∧ gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2), 1 / gram x y := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun x hx _ => ?_) (by positivity)
              have := (Finset.mem_filter.mp hx).2.2.1
              positivity
          _ ≤ ((q : ℝ) * D) ^ 2 * (c / ((q : ℝ) * D) ^ n) := by
              gcongr
              refine hps.trans (le_of_eq ?_)
              simp only [c]; push_cast; rw [div_pow]; ring
    _ = c * (q : ℝ) ^ 2 / (q : ℝ) ^ n * ∑ D ∈ T, ((D : ℝ) ^ 2 / (D : ℝ) ^ n) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D hD => ?_
        have : (0 : ℝ) < D := by exact_mod_cast hT D hD
        rw [mul_pow, mul_pow]; field_simp
    _ ≤ c * (q : ℝ) ^ 2 / (q : ℝ) ^ n * 2 := by
        gcongr
        calc ∑ D ∈ T, ((D : ℝ) ^ 2 / (D : ℝ) ^ n) ≤ ∑ D ∈ T, ((D : ℝ) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun D hD => ?_
              have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hT D hD
              rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
                ← pow_add]
              exact pow_le_pow_right₀ h1 (by omega)
          _ ≤ ∑ D ∈ Finset.Ioo 0 (T.sup id + 1), ((D : ℝ) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
              intro D hD
              rw [Finset.mem_Ioo]
              exact ⟨hT D hD, Nat.lt_succ_of_le (Finset.le_sup (f := id) hD)⟩
          _ ≤ 2 := (sum_Ioo_inv_sq_le (α := ℝ) 0 _).trans (by norm_num)
    _ = 2 * c * (q : ℝ) ^ 2 / (q : ℝ) ^ n := by ring

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
