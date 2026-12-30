/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PairSum

/-!
# Counts of forms with a prescribed value at one integer point
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset MvPolynomial
open MathlibExt.AlgebraicGeometry.Bezout (linearForm linearForm_isHomogeneous)

variable {d n : ℕ}

/-- The value at one point, as a real linear form. -/
private noncomputable def val1 (x : Fin (n + 1) → ℤ) : Sp d n →ₗ[ℝ] ℝ where
  toFun u := inner ℝ u (toE (nu (d := d) x))
  map_add' u v := by simp [inner_add_left]
  map_smul' r u := by simp [inner_smul_left]

/-- Degree-`d` parts of the coefficient vectors of products of a linear form from the given family
and a monomial of degree `d - 1` (natural subtraction). -/
private noncomputable def S1 (ℓ : Fin n → Fin (n + 1) → ℤ) : Set (Sp d n) :=
  Set.range fun p : Fin n × Mon (d - 1) n =>
    toE (cvecZ (d := d) (linZ (ℓ p.1) * monomial p.2.1 1))

private lemma map_prod1 (c : Fin (n + 1) → ℤ) (μ : Fin (n + 1) →₀ ℕ) :
    map (Int.castRingHom ℝ) (linZ c * monomial μ 1) =
      linearForm (fun i => (c i : ℝ)) * monomial μ 1 := by
  rw [map_mul, map_linZ, map_monomial]; simp

private lemma prod1_isHomogeneous (hd : 1 ≤ d) (c : Fin (n + 1) → ℝ) (μ : Mon (d - 1) n) :
    (linearForm c * monomial μ.1 (1 : ℝ)).IsHomogeneous d := by
  have := (linearForm_isHomogeneous c).mul (isHomogeneous_monomial (R := ℝ) 1 μ.2)
  rwa [show 1 + (d - 1) = d by omega] at this

private lemma S1_sub_ker (hd : 1 ≤ d) {x : Fin (n + 1) → ℤ} {ℓ : Fin n → Fin (n + 1) → ℤ}
    (hℓx : ∀ j, ∑ i, ℓ j i * x i = 0) :
    S1 (d := d) ℓ ⊆ (LinearMap.ker (val1 (d := d) x) : Set (Sp d n)) := by
  rintro _ ⟨⟨i, μ⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [val1, LinearMap.coe_mk, AddHom.coe_mk]
  rw [toE_cvecZ, map_prod1, inner_cvec_eq_eval (prod1_isHomogeneous hd _ μ)]
  simp only [eval_mul, FanoAlg.eval_lin]
  rw [show (∑ i_1, (ℓ i i_1 : ℝ) * x i_1) = 0 by exact_mod_cast hℓx i]; simp

private lemma gen1_mem {ℓ : Fin n → Fin (n + 1) → ℤ} {c : Fin (n + 1) → ℝ}
    (hc : c ∈ Submodule.span ℝ (Set.range fun j i => (ℓ j i : ℝ)))
    {w : MvPolynomial (Fin (n + 1)) ℝ} (hw : w.IsHomogeneous (d - 1)) :
    cvec (d := d) (linearForm c * w) ∈ Submodule.span ℝ (S1 (d := d) ℓ) := by
  classical
  have base : ∀ i, cvec (d := d) (linearForm (fun k => (ℓ i k : ℝ)) * w) ∈
      Submodule.span ℝ (S1 (d := d) ℓ) := by
    intro i
    have hw' : w = ∑ μ ∈ w.support, C (w.coeff μ) * monomial μ 1 := by
      conv_lhs => rw [w.as_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [C_mul_monomial, mul_one]
    rw [hw', Finset.mul_sum]
    have hs : cvec (d := d) (∑ μ ∈ w.support, linearForm (fun k => (ℓ i k : ℝ)) *
        (C (w.coeff μ) * monomial μ 1)) = ∑ μ ∈ w.support, cvec (d := d)
          (linearForm (fun k => (ℓ i k : ℝ)) * (C (w.coeff μ) * monomial μ 1)) :=
      map_sum (cvecL (d := d) (n := n)) _ _
    rw [hs]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    rw [show linearForm (fun k => (ℓ i k : ℝ)) * (C (w.coeff μ) * monomial μ 1) =
      C (w.coeff μ) * (linearForm (fun k => (ℓ i k : ℝ)) * monomial μ 1) by ring, cvec_C_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hdeg : μ.degree = d - 1 := by
      have := hw (mem_support_iff.mp hμ); rwa [Finsupp.degree_eq_weight_one]
    exact ⟨⟨i, ⟨μ, hdeg⟩⟩, by simp only; rw [toE_cvecZ, map_prod1]⟩
  induction hc using Submodule.span_induction with
  | mem c hc => obtain ⟨i, rfl⟩ := hc; exact base i
  | zero =>
    have : linearForm (0 : Fin (n + 1) → ℝ) = 0 := by simp [linearForm]
    rw [this, zero_mul]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [FanoAlg.lin_add, add_mul, cvec_add]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [FanoAlg.lin_smul, mul_assoc, cvec_C_mul]; exact Submodule.smul_mem _ _ ha

/-- For `d ≥ 1`, if the family consists of `n` independent integer relations of a nonzero point `x`,
`S1` spans the kernel of evaluation at `x`. -/
private theorem span_S1 (hd : 1 ≤ d) {x : Fin (n + 1) → ℤ} (hx : x ≠ 0)
    {ℓ : Fin n → Fin (n + 1) → ℤ}
    (hℓ : LinearIndependent ℝ (fun j i => (ℓ j i : ℝ))) (hℓx : ∀ j, ∑ i, ℓ j i * x i = 0) :
    Submodule.span ℝ (S1 (d := d) ℓ) = LinearMap.ker (val1 (d := d) x) := by
  refine le_antisymm (Submodule.span_le.mpr (S1_sub_ker hd hℓx)) ?_
  intro u hu
  set X' : Fin (n + 1) → ℝ := fun i => (x i : ℝ)
  set a := ∑ i, (x i : ℝ) ^ 2
  have ha : a ≠ 0 := by
    have : 0 < a := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
      have : (0 : ℝ) < (x i : ℝ) ^ 2 := by positivity
      exact this.trans_le (Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact this.ne'
  let α : Fin (n + 1) → ℝ := fun j => X' j / a
  have h1 : ∑ j, α j * X' j = 1 := by
    simp only [α, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_eq_one_iff_eq ha]; simp [X', a, sq]
  have hux : eval X' (formOf u) = 0 := by
    rw [eval_formOf]; simpa [val1] using LinearMap.mem_ker.mp hu
  have hT := FanoAlg.mem_T1 h1 hd (formOf_isHomogeneous u) hux
  rw [← cvec_formOf (d := d) u]
  change cvecL (formOf u) ∈ _
  refine (Submodule.span_le.mpr ?_ : FanoAlg.T1 X' (d - 1) ≤
    (Submodule.span ℝ (S1 (d := d) ℓ)).comap cvecL) hT
  rintro _ ⟨c₁, hc₁, w, hw, rfl⟩
  exact gen1_mem (d := d) (perp_span hx hℓ hℓx hc₁) hw

open Classical in
/-- Fibre counts of the value at one point. -/
noncomputable def cnt1 (F : Finset (Vec d n)) (x : Fin (n + 1) → ℤ) (s : ℤ) : ℝ :=
  ((F.filter fun a => ev d n a x = s).card : ℝ)

private lemma val1_toE (x : Fin (n + 1) → ℤ) (g : Vec d n) : val1 x (toE g) = (ev d n g x : ℝ) := by
  simp [val1, ev_eq_inner]

open Classical in
private lemma cnt1_eq (A : ℝ) (x : Fin (n + 1) → ℤ) (g : Vec d n) :
    cnt1 (forms d n A) x (ev d n g x) =
      ({u : Sp d n | u ∈ Zint d n ∧ u - toE g ∈ LinearMap.ker (val1 x) ∧ ‖u‖ ≤ A}.ncard : ℝ) := by
  unfold cnt1
  congr 1
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun u hu => (hu.1.choose)) ?_ ?_ ?_
  · rintro u ⟨hZ, hk, hA⟩
    have hc' : toE hZ.choose = u := hZ.choose_spec
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, forms, Set.Finite.mem_toFinset]
    refine ⟨by rw [← norm_toE, hc']; exact hA, ?_⟩
    have := LinearMap.mem_ker.mp hk
    rw [map_sub, sub_eq_zero, ← hc', val1_toE, val1_toE] at this
    exact_mod_cast this
  · intro u v hu hv h
    rw [← hu.1.choose_spec, ← hv.1.choose_spec]
    change toE _ = toE _
    rw [h]
  · intro a ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, forms, Set.Finite.mem_toFinset] at ha
    obtain ⟨hA, hx⟩ := ha
    have hZ : toE a ∈ Zint d n := ⟨a, rfl⟩
    refine ⟨toE a, ⟨hZ, ?_, by rw [norm_toE]; exact hA⟩, toE_injective hZ.choose_spec⟩
    rw [LinearMap.mem_ker, map_sub, val1_toE, val1_toE, hx, sub_self]

private lemma val1_surjective {x : Fin (n + 1) → ℤ} (hx : x ≠ 0) :
    Function.Surjective (val1 (d := d) x) := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  have hv : val1 (d := d) x (toE (fun m => if m = powMon k then 1 else 0)) = (x k : ℝ) ^ d := by
    rw [val1_toE]; simp [ev_eq_sum, nu_powMon]
  intro t
  refine ⟨(t / (x k : ℝ) ^ d) • toE (fun m => if m = powMon k then 1 else 0), ?_⟩
  rw [map_smul, hv, smul_eq_mul]
  have : (x k : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk)
  field_simp

private lemma finrank_ker_val1 {x : Fin (n + 1) → ℤ} (hx : x ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (val1 (d := d) x)) = Fintype.card (Mon d n) - 1 := by
  have := LinearMap.finrank_range_add_finrank_ker (val1 (d := d) x)
  rw [LinearMap.range_eq_top.mpr (val1_surjective (d := d) hx), finrank_top, Module.finrank_self,
    finrank_euclideanSpace] at this
  omega

private lemma norm_prod1_le (c : Fin (n + 1) → ℤ) (μ : Fin (n + 1) →₀ ℕ) :
    ‖toE (cvecZ (d := d) (linZ c * monomial μ 1))‖ ≤ (n + 1) * pnorm n c := by
  classical
  rw [toE_cvecZ, map_prod1]
  have hexp : linearForm (fun i => (c i : ℝ)) * monomial μ (1 : ℝ) =
      ∑ i, C (c i : ℝ) * (X i * monomial μ 1) := by
    rw [linearForm, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  have hs : cvec (d := d) (∑ i, C (c i : ℝ) * (X i * monomial μ 1)) =
      ∑ i, cvecL (d := d) (n := n) (C (c i : ℝ) * (X i * monomial μ 1)) :=
    map_sum (cvecL (d := d) (n := n)) _ _
  rw [hs]
  calc ‖∑ i, cvecL (d := d) (n := n) (C (c i : ℝ) * (X i * monomial μ 1))‖
      ≤ ∑ i : Fin (n + 1), pnorm n c := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        change ‖cvec _‖ ≤ _
        rw [cvec_C_mul, norm_smul, Real.norm_eq_abs]
        have : X i * monomial μ (1 : ℝ) = monomial (μ + Finsupp.single i 1) 1 := by
          rw [X, monomial_mul_monomial, mul_one]; congr 1; abel
        rw [this]
        calc |(c i : ℝ)| * ‖cvec (d := d) (monomial (μ + Finsupp.single i 1) (1 : ℝ))‖
            ≤ |(c i : ℝ)| * 1 := by gcongr; exact norm_cvec_monomial _
          _ ≤ pnorm n c := by rw [mul_one]; exact abs_le_pnorm c i
    _ = (n + 1) * pnorm n c := by simp

/-- A primitive point admits a coefficient vector with value `1`. -/
private lemma exists_val_one {x : Fin (n + 1) → ℤ} (hx : IsPrim n x) :
    ∃ g : Vec d n, ev d n g x = 1 := by
  obtain ⟨u, hu⟩ := Planes.prim_bezout hx
  refine ⟨fun m => (mult m : ℤ) * ∏ i, u i ^ (m.1 i), ?_⟩
  have h := sum_mult (d := d) (n := n) (fun i => (u i : ℝ) * x i)
  have h1 : (∑ i, (u i : ℝ) * x i) = 1 := by exact_mod_cast hu
  rw [h1, one_pow] at h
  have : (ev d n (fun m => (mult m : ℤ) * ∏ i, u i ^ (m.1 i)) x : ℝ) = 1 := by
    rw [← h]; simp only [ev_eq_sum, nu]; push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ => by ring
  exact_mod_cast this

/-- For `d ≥ 1`, `K ≥ 0` and a `K`-balanced primitive point, a uniform upper bound on the fibre
counts for `A > 0` and a bound on the common constant when `2ρ < A`. -/
theorem single_bound (hd : 1 ≤ d) {x : Fin (n + 1) → ℤ} (hx : IsPrim n x) {K : ℝ} (hK : 0 ≤ K)
    (hbx : Bal n K x) :
    let r := Fintype.card (Mon d n) - 1
    let ρ : ℝ := (r : ℝ) * ((n + 1) * K)
    ∃ κ : ℝ, 0 ≤ κ ∧
      (∀ A : ℝ, 0 < A → ∀ s : ℤ, cnt1 (forms d n A) x s ≤ κ * (2 * A + ρ) ^ r) ∧
      (∀ A : ℝ, 0 < A → 2 * ρ < A →
        κ * (A / 2 - ρ) ^ r * (A * ‖toE (nu (d := d) x)‖ / 2) ≤ (forms d n A).card) := by
  classical
  intro r ρ
  have hx0 : x ≠ 0 := prim_ne n hx
  obtain ⟨ℓ, hℓ, hℓx⟩ := hbx
  have hspan := span_S1 hd hx0 hℓ (fun j => (hℓx j).1)
  have hSZ : S1 (d := d) ℓ ⊆ Zint d n := by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hD : ∀ v ∈ S1 (d := d) ℓ, ‖v‖ ≤ (n + 1) * K := by
    rintro _ ⟨⟨i, μ⟩, rfl⟩
    exact (norm_prod1_le _ _).trans (by gcongr; exact (hℓx i).2)
  obtain ⟨r', Φ, hinj, hrange, hint, hρ, hr⟩ := exists_param _ _ hspan hSZ hD
  rw [finrank_ker_val1 (d := d) hx0] at hr
  have hrr : r' = r := hr
  subst hrr
  have hρ0 : 0 ≤ ρ := by positivity
  have hFfin : {t : Fin r → ℝ | Φ t ∈ Zint d n ∧ ∀ i, 0 ≤ t i ∧ t i < 1}.Finite := by
    refine Set.Finite.of_finite_image ?_ hinj.injOn
    refine (zint_finite (d := d) (n := n) ρ).subset ?_
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    exact ⟨ht, hρ t ht'⟩
  set F := hFfin.toFinset
  have hF : ∀ t, t ∈ F ↔ Φ t ∈ Zint d n ∧ ∀ i, 0 ≤ t i ∧ t i < 1 := fun t => by simp [F]
  have hfin := zint_finite (d := d) (n := n)
  have hgZ : ∀ g : Vec d n, toE g ∈ Zint d n := fun g => ⟨g, rfl⟩
  have hz : toE (0 : Vec d n) = (0 : Sp d n) := by ext m; simp [toE]
  have hω : MeasureTheory.volume {t : Fin r → ℝ | ‖Φ t‖ ≤ 1} ≠ ⊤ := by
    intro htop
    have h0 : (0 : Sp d n) - toE 0 ∈ LinearMap.range Φ := by
      rw [hz, sub_zero]; exact Submodule.zero_mem _
    have hρdef : ρ = (r : ℝ) * ((n + 1) * K) := rfl
    have h := FanoCount.le_fibre (Zint d n) Φ hinj hint F hF hfin hρ (hgZ 0) h0 (ρ + 1)
      (by rw [norm_zero, sub_zero, ← hρdef]; linarith)
    rw [show ρ + 1 - (r : ℝ) * ((n + 1) * K) - ‖(0 : Sp d n)‖ = 1 by rw [← hρdef]; simp] at h
    simp only [one_pow, ENNReal.ofReal_one, one_mul] at h
    have hcard : F.card ≠ 0 := Finset.card_ne_zero.mpr
      ⟨0, (hF 0).mpr ⟨by simp [(Zint d n).zero_mem],
        fun i => by simp⟩⟩
    rw [htop, ENNReal.mul_top (by exact_mod_cast hcard)] at h
    exact ENNReal.natCast_ne_top _ (top_le_iff.mp h)
  set κ := F.card * (MeasureTheory.volume {t : Fin r → ℝ | ‖Φ t‖ ≤ 1}).toReal
  set a := toE (nu (d := d) x)
  have ha : a ≠ 0 := by
    intro h
    have := val1_surjective (d := d) hx0 1
    obtain ⟨u, hu⟩ := this
    simp [val1, a, h] at hu
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  -- the fibre over a value, through its minimal preimage
  have hfib : ∀ (A : ℝ) (g : Vec d n), 0 < A →
      cnt1 (forms d n A) x (ev d n g x) ≤ κ * (A + ρ + |(ev d n g x : ℝ)| / ‖a‖) ^ r ∧
      (0 < A - ρ - |(ev d n g x : ℝ)| / ‖a‖ →
        κ * (A - ρ - |(ev d n g x : ℝ)| / ‖a‖) ^ r ≤ cnt1 (forms d n A) x (ev d n g x)) := by
    intro A g hA
    set u := ((ev d n g x : ℝ) / ‖a‖ ^ 2) • a
    have hu : u - toE g ∈ LinearMap.range Φ := by
      rw [hrange, LinearMap.mem_ker, map_sub, val1_toE]
      simp only [u, val1, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left,
        RCLike.conj_to_real]
      rw [show toE (nu (d := d) x) = a from rfl, real_inner_self_eq_norm_sq]
      field_simp; ring
    have hnu : ‖u‖ = |(ev d n g x : ℝ)| / ‖a‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖a‖ ^ 2)]
      field_simp
    rw [cnt1_eq, ← hrange, ← hnu]
    constructor
    · have h := FanoCount.fibre_le (Zint d n) Φ hinj hint F hF hfin hρ (hgZ g) hu A (by positivity)
      have hne : (F.card : ENNReal) * (ENNReal.ofReal ((A + ρ + ‖u‖) ^ r) *
          MeasureTheory.volume {t : Fin r → ℝ | ‖Φ t‖ ≤ 1}) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω)
      have := ENNReal.toReal_mono hne h
      rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at this
      simp only [κ]; linarith
    · intro hA'
      have h := FanoCount.le_fibre (Zint d n) Φ hinj hint F hF hfin hρ (hgZ g) hu A hA'
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
      rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at this
      simp only [κ]; linarith
  obtain ⟨g₁, hg₁⟩ := exists_val_one (d := d) hx
  have hval : ∀ t : ℤ, ev d n (t • g₁) x = t := fun t => by
    simp only [ev_eq_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← ev_eq_sum, hg₁, mul_one]
  refine ⟨κ, by positivity, fun A hA t => ?_, fun A hA hA2 => ?_⟩
  · have h1 := (hfib A (t • g₁) hA).1
    rw [hval] at h1
    by_cases hbig : A < |(t : ℝ)| / ‖a‖
    · -- no form of length at most `A` takes this value
      have : cnt1 (forms d n A) x t = 0 := by
        unfold cnt1
        rw [Finset.filter_false_of_mem]
        · simp
        · intro b hb hbt
          have hbA : lengthVec d n b ≤ A := by simpa [forms] using hb
          have : |(t : ℝ)| ≤ ‖toE b‖ * ‖a‖ := by
            rw [← hbt]
            have := abs_real_inner_le_norm (toE b) a
            rwa [← ev_eq_inner] at this
          rw [norm_toE] at this
          have := (div_le_iff₀ hna).mpr this
          linarith
      rw [this]; positivity
    · push Not at hbig
      refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) r)
        (by positivity))
  · set m := ⌊A * ‖a‖ / 2⌋₊
    have hL : ∀ i ∈ Finset.Icc (-(m : ℤ)) m, κ * (A / 2 - ρ) ^ r ≤ cnt1 (forms d n A) x i := by
      intro i hi
      have hi' : |(i : ℝ)| ≤ m := by
        rw [Finset.mem_Icc] at hi; rw [abs_le]; constructor <;> exact_mod_cast (by omega)
      have hm : (m : ℝ) ≤ A * ‖a‖ / 2 := Nat.floor_le (by positivity)
      have hle : |(i : ℝ)| / ‖a‖ ≤ A / 2 := by
        rw [div_le_iff₀ hna]; nlinarith
      have h1 := (hfib A (i • g₁) hA).2 (by rw [hval]; linarith)
      rw [hval] at h1
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) r)
        (by positivity)) h1
    have hsum : ∑ i ∈ Finset.Icc (-(m : ℤ)) m, cnt1 (forms d n A) x i ≤ (forms d n A).card := by
      unfold cnt1
      have : ∑ i ∈ Finset.Icc (-(m : ℤ)) m,
          (((forms d n A).filter fun b => ev d n b x = i).card : ℝ) =
          (((Finset.Icc (-(m : ℤ)) m).biUnion fun i =>
            (forms d n A).filter fun b => ev d n b x = i).card : ℝ) := by
        rw [Finset.card_biUnion]
        · push_cast; rfl
        · intro i _ j _ hij
          refine Finset.disjoint_left.mpr fun b hb hb' => hij ?_
          exact (Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp hb').2
      rw [this]
      exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
        Finset.filter_subset _ _)
    have hcount : ((Finset.Icc (-(m : ℤ)) m).card : ℝ) = 2 * m + 1 := by
      rw [Int.card_Icc]
      have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
      rw [this]; push_cast; ring
    have hz2 : A * ‖a‖ / 2 ≤ 2 * m + 1 := by
      have := Nat.lt_floor_add_one (A * ‖a‖ / 2); linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hL0 : 0 ≤ κ * (A / 2 - ρ) ^ r := mul_nonneg (by positivity) (pow_nonneg (by linarith) r)
    calc κ * (A / 2 - ρ) ^ r * (A * ‖a‖ / 2) ≤ κ * (A / 2 - ρ) ^ r * (2 * m + 1) := by gcongr
      _ = ∑ _i ∈ Finset.Icc (-(m : ℤ)) m, κ * (A / 2 - ρ) ^ r := by
          rw [Finset.sum_const, nsmul_eq_mul, hcount]; ring
      _ ≤ ∑ i ∈ Finset.Icc (-(m : ℤ)) m, cnt1 (forms d n A) x i := Finset.sum_le_sum hL
      _ ≤ _ := hsum

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
