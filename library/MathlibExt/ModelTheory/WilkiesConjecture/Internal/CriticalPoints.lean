/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.ExponentialPolynomials
public import MathlibExt.Analysis.Calculus.DotProductGradient
public import MathlibExt.Analysis.Convex.ConditionalGradient
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Critical points and connected components of exponential zero sets
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set MvPolynomial

variable {ι : Type*}

-- The partial derivative `∂/∂x_i` acting on exponential polynomials.
noncomputable def dX (i : ι) (P : MvPolynomial (ι ⊕ ι) ℝ) : MvPolynomial (ι ⊕ ι) ℝ :=
  pderiv (Sum.inl i) P + X (Sum.inr i) * pderiv (Sum.inr i) P

private theorem dX_add (i : ι) (P Q : MvPolynomial (ι ⊕ ι) ℝ) : dX i (P + Q) = dX i P + dX i Q := by
  simp only [dX, map_add]; ring

private theorem dX_mul (i : ι) (P Q : MvPolynomial (ι ⊕ ι) ℝ) :
    dX i (P * Q) = dX i P * Q + P * dX i Q := by
  simp only [dX, Derivation.leibniz, smul_eq_mul]; ring

private theorem dX_C (i : ι) (a : ℝ) : dX i (C a : MvPolynomial (ι ⊕ ι) ℝ) = 0 := by
  simp [dX]

private theorem dotL_sum [Fintype ι] (a v : ι → ℝ) : Real.dotL a v = ∑ i, a i * v i := by
  rw [Real.dotL_apply, dotProduct_comm]; rfl

private theorem hasFDerivAt_expPolyEval_X [Fintype ι] (v : ι ⊕ ι) (z : ι → ℝ) :
    HasFDerivAt (fun y => expPolyEval (X v : MvPolynomial (ι ⊕ ι) ℝ) y)
      (Real.dotL fun i => expPolyEval (dX i (X v)) z) z := by
  classical
  rcases v with j | j
  · have h : (fun y : ι → ℝ => expPolyEval (X (Sum.inl j) : MvPolynomial (ι ⊕ ι) ℝ) y) =
        fun y => y j := by funext y; simp
    rw [h]
    convert hasFDerivAt_apply j z using 1
    ext v
    simp only [dotL_sum, dX, pderiv_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · have h : (fun y : ι → ℝ => expPolyEval (X (Sum.inr j) : MvPolynomial (ι ⊕ ι) ℝ) y) =
        fun y => Real.exp (y j) := by funext y; simp
    rw [h]
    convert (hasFDerivAt_apply j z).exp using 1
    ext v
    simp only [dotL_sum, dX, pderiv_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp

-- In finitely many variables, the partial derivatives give the derivative of an exponential
-- polynomial.
theorem hasFDerivAt_expPolyEval [Fintype ι] (P : MvPolynomial (ι ⊕ ι) ℝ) (z : ι → ℝ) :
    HasFDerivAt (fun y => expPolyEval P y) (Real.dotL fun i => expPolyEval (dX i P) z) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : (fun y : ι → ℝ => expPolyEval (C a : MvPolynomial (ι ⊕ ι) ℝ) y) = fun _ => a := by
      funext y; simp
    rw [h]
    convert hasFDerivAt_const a z using 1
    ext v; simp [dX_C]
  | add P Q hP hQ =>
    have h : (fun y => expPolyEval (P + Q) y) = fun y => expPolyEval P y + expPolyEval Q y := by
      funext y; simp
    rw [h]
    convert hP.add hQ using 1
    ext v
    simp only [dotL_sum, dX_add, expPolyEval_add, add_apply, add_mul,
      Finset.sum_add_distrib]
  | mul_X P v hP =>
    have h : (fun y => expPolyEval (P * X v) y) =
        fun y => expPolyEval P y * expPolyEval (X v : MvPolynomial (ι ⊕ ι) ℝ) y := by
      funext y; simp
    rw [h]
    convert hP.mul (hasFDerivAt_expPolyEval_X v z) using 1
    ext w
    simp only [dotL_sum, dX_mul, expPolyEval_add, expPolyEval_mul,
      add_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

-- A positive lower bound for finitely many positive reals.
private theorem exists_pos_le_fin {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ > 0, ∀ i, δ ≤ f i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, fun i => i.elim0⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact ⟨Finset.univ.inf' hne f, (Finset.lt_inf'_iff _).2 fun i _ => hf i,
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩

-- In a compact Hausdorff space, finitely many points in pairwise distinct connected components
-- lie in pairwise disjoint clopen sets.
private theorem exists_disjoint_clopen {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {m : ℕ} (p : Fin m → X) (hp : ∀ i j, i ≠ j → p j ∉ connectedComponent (p i)) :
    ∃ T : Fin m → Set X, (∀ i, IsClopen (T i)) ∧ (∀ i, p i ∈ T i) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) := by
  have hsep : ∀ i j, i ≠ j → ∃ S : Set X, IsClopen S ∧ p i ∈ S ∧ p j ∉ S := by
    intro i j hij
    have h := hp i j hij
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at h
    push Not at h
    obtain ⟨⟨S, hS, hiS⟩, hjS⟩ := h
    exact ⟨S, hS, hiS, hjS⟩
  classical
  choose S hS hiS hjS using hsep
  let A : Fin m → Set X := fun i => ⋂ j, ⋂ (h : i ≠ j), S i j h
  have hA : ∀ i, IsClopen (A i) := fun i =>
    isClopen_iInter_of_finite fun j => isClopen_iInter_of_finite fun h => hS i j h
  have hpA : ∀ i, p i ∈ A i := fun i => mem_iInter.2 fun j => mem_iInter.2 fun h => hiS i j h
  have hpA' : ∀ i j, i ≠ j → p j ∉ A i := fun i j h hm =>
    hjS i j h (mem_iInter.1 (mem_iInter.1 hm j) h)
  refine ⟨fun i => A i ∩ ⋂ j, ⋂ (_ : j < i), (A j)ᶜ, fun i => (hA i).inter
    (isClopen_iInter_of_finite fun j => isClopen_iInter_of_finite fun _ => (hA j).compl),
    fun i => ⟨hpA i, mem_iInter.2 fun j => mem_iInter.2 fun hji => hpA' j i (ne_of_lt hji)⟩, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  rintro x ⟨hxi, hxi'⟩ ⟨hxj, hxj'⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact mem_iInter.1 (mem_iInter.1 hxj' i) h hxi
  · exact mem_iInter.1 (mem_iInter.1 hxi' j) h hxj

-- In a compact subset of a metric space, finitely many points in pairwise distinct connected
-- components lie in pairwise disjoint compact pieces, each at positive distance from the rest.
private theorem exists_separated_pieces {E : Type*} [MetricSpace E] {K : Set E} (hK : IsCompact K)
    {m : ℕ} (p : Fin m → E) (hpK : ∀ i, p i ∈ K)
    (hp : ∀ i j, i ≠ j → p j ∉ connectedComponentIn K (p i)) :
    ∃ T : Fin m → Set E, (∀ i, IsCompact (T i)) ∧ (∀ i, T i ⊆ K) ∧ (∀ i, p i ∈ T i) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      ∃ δ > 0, ∀ i, ∀ x ∈ T i, ∀ y ∈ K, y ∉ T i → δ ≤ dist x y := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let p' : Fin m → K := fun i => ⟨p i, hpK i⟩
  have hp' : ∀ i j, i ≠ j → p' j ∉ connectedComponent (p' i) := by
    intro i j hij hm
    apply hp i j hij
    rw [connectedComponentIn_eq_image (hpK i)]
    exact ⟨p' j, hm, rfl⟩
  obtain ⟨T', hT', hpT', hdisj'⟩ := exists_disjoint_clopen p' hp'
  have hcomp : ∀ i, IsCompact (((↑) : K → E) '' T' i) := fun i =>
    ((hT' i).isClosed.isCompact).image continuous_subtype_val
  have hcomp' : ∀ i, IsCompact (((↑) : K → E) '' (T' i)ᶜ) := fun i =>
    ((hT' i).isOpen.isClosed_compl.isCompact).image continuous_subtype_val
  have hsep : ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ((↑) : K → E) '' T' i,
      ∀ y ∈ ((↑) : K → E) '' (T' i)ᶜ, r ≤ dist x y := by
    intro i
    have hd : Disjoint (((↑) : K → E) '' T' i) (((↑) : K → E) '' (T' i)ᶜ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact hb (Subtype.ext hab ▸ ha)
    obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist (hcomp i) (hcomp' i).isClosed hd
    refine ⟨r, by exact_mod_cast hr, fun x hx y hy => ?_⟩
    have := h x hx y hy
    rw [edist_nndist, ENNReal.coe_lt_coe] at this
    exact le_of_lt (by exact_mod_cast this)
  choose r hr hrsep using hsep
  obtain ⟨δ, hδ, hδr⟩ := exists_pos_le_fin r hr
  refine ⟨fun i => ((↑) : K → E) '' T' i, hcomp, fun i => by rintro _ ⟨a, -, rfl⟩; exact a.2,
    fun i => ⟨p' i, hpT' i, rfl⟩, fun i j hij => ?_, δ, hδ, fun i x hx y hy hyT => ?_⟩
  · exact (hdisj' i j hij).image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)
  · refine (hδr i).trans (hrsep i x hx y ⟨⟨y, hy⟩, fun h => hyT ⟨⟨y, hy⟩, h, rfl⟩, rfl⟩)

-- Exponential polynomials in finitely many variables are continuous.
theorem continuous_expPolyEval [Finite ι] (P : MvPolynomial (ι ⊕ ι) ℝ) :
    Continuous fun y : ι → ℝ => expPolyEval P y := by
  let _ := Fintype.ofFinite ι
  exact continuous_iff_continuousAt.2 fun z => (hasFDerivAt_expPolyEval P z).continuousAt

export MathlibExt.Analysis.Convex.ConditionalGradient (sumSq)

-- A sum of squares is nonnegative.
theorem sumSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sumSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

-- The sum of coordinate squares is continuous.
theorem continuous_sumSq {n : ℕ} : Continuous (sumSq (d := n)) := by
  unfold sumSq; fun_prop

-- The squared distance is at most twice the sum of squared norms.
theorem sumSq_sub_le {n : ℕ} (x a : Fin n → ℝ) : sumSq (x - a) ≤ 2 * sumSq x + 2 * sumSq a := by
  unfold sumSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x j + a j)]

-- The squared norm is at most twice the squared distance plus twice the centre's squared norm.
theorem sumSq_le_sub {n : ℕ} (x a : Fin n → ℝ) : sumSq x ≤ 2 * sumSq (x - a) + 2 * sumSq a := by
  have := sumSq_sub_le (x - a) (-a)
  simp only [sub_neg_eq_add, sub_add_cancel] at this
  have h : sumSq (-a) = sumSq a := by simp [sumSq]
  linarith

private theorem abs_le_of_sumSq_le {n : ℕ} {x : Fin n → ℝ} {M : ℝ} (h : sumSq x ≤ M) (j : Fin n) :
    |x j| ≤ Real.sqrt M := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  calc x j ^ 2 ≤ sumSq x := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    _ ≤ M := h

-- A closed set cut off by an upper bound on the sum of squares is compact.
theorem isCompact_sumSq_le {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsClosed S) (M : ℝ) :
    IsCompact (S ∩ {x | sumSq x ≤ M}) := by
  apply Metric.isCompact_of_isClosed_isBounded (hS.inter (isClosed_le continuous_sumSq
    continuous_const))
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := Real.sqrt M)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg M)).2 fun j => by
    rw [Real.norm_eq_abs]; exact abs_le_of_sumSq_le hx.2 j

-- For `m` zeros of an exponential polynomial `P` in pairwise distinct connected components of its
-- zero set, some `ε > 0` gives, for every `a` with `|a|² ≤ 1`, `m` distinct local minima of
-- `ε * |y - a|² + P(y)²`.
private theorem exists_local_minima {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ) {m : ℕ}
    (p : Fin m → (Fin n → ℝ)) (hpZ : ∀ i, expPolyEval P (p i) = 0)
    (hp : ∀ i j, i ≠ j → p j ∉ connectedComponentIn {z | expPolyEval P z = 0} (p i)) :
    ∃ ε > 0, ∀ a : Fin n → ℝ, sumSq a ≤ 1 → ∃ x : Fin m → (Fin n → ℝ), Function.Injective x ∧
      ∀ i, IsLocalMin (fun y => ε * sumSq (y - a) + expPolyEval P y ^ 2) (x i) := by
  set Z := {z : Fin n → ℝ | expPolyEval P z = 0} with hZdef
  have hZc : IsClosed Z := isClosed_eq (continuous_expPolyEval P) continuous_const
  set R2 := ∑ i, sumSq (p i) with hR2
  have hR2nn : 0 ≤ R2 := Finset.sum_nonneg fun i _ => sumSq_nonneg _
  have hpR : ∀ i, sumSq (p i) ≤ R2 := fun i =>
    Finset.single_le_sum (fun j _ => sumSq_nonneg (p j)) (Finset.mem_univ i)
  set M := 4 * R2 + 8 with hM
  set K := Z ∩ {x | sumSq x ≤ M} with hKdef
  have hK : IsCompact K := isCompact_sumSq_le hZc M
  have hpK : ∀ i, p i ∈ K := fun i => ⟨hpZ i, by
    have := hpR i; simp only [mem_ofPred_eq]; linarith⟩
  have hpK' : ∀ i j, i ≠ j → p j ∉ connectedComponentIn K (p i) := fun i j hij hm =>
    hp i j hij (connectedComponentIn_mono (p i) inter_subset_left hm)
  obtain ⟨T, hTc, hTK, hpT, hTdisj, δ, hδ, hδsep⟩ := exists_separated_pieces hK p hpK hpK'
  have hTne : ∀ i, (T i).Nonempty := fun i => ⟨p i, hpT i⟩
  have hinner : ∀ i, ∃ c > 0, ∀ x, Metric.infDist x (T i) = δ / 3 → sumSq x ≤ M →
      c ≤ expPolyEval P x ^ 2 := by
    intro i
    set Wi := {x : Fin n → ℝ | Metric.infDist x (T i) = δ / 3} ∩ {x | sumSq x ≤ M}
    have hW : IsCompact Wi :=
      isCompact_sumSq_le (isClosed_eq (Metric.continuous_infDist_pt (T i)) continuous_const) M
    have hpos : ∀ x ∈ Wi, 0 < expPolyEval P x ^ 2 := by
      rintro x ⟨hx1, hx2⟩
      have hx1' : Metric.infDist x (T i) = δ / 3 := hx1
      have hne : expPolyEval P x ≠ 0 := by
        intro hPx
        have hxK : x ∈ K := ⟨hPx, hx2⟩
        have hxT : x ∉ T i := by
          intro hxT
          rw [Metric.infDist_zero_of_mem hxT] at hx1'
          linarith
        have hle : δ ≤ Metric.infDist x (T i) :=
          (Metric.le_infDist (hTne i)).2 fun t ht => by
            rw [dist_comm]; exact hδsep i t ht x hxK hxT
        linarith
      positivity
    rcases Wi.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x h1 h2 => ?_⟩
      have : x ∈ Wi := ⟨h1, h2⟩
      rw [he] at this; exact this.elim
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        hW.exists_isMinOn hne ((continuous_expPolyEval P).pow 2).continuousOn
      exact ⟨_, hpos x₀ hx₀, fun x h1 h2 => hmin ⟨h1, h2⟩⟩
  choose c hc hcle using hinner
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_le_fin c hc
  set ε := c₀ / (2 * (2 * R2 + 3)) with hε
  have hεpos : 0 < ε := by positivity
  refine ⟨ε, hεpos, fun a ha => ?_⟩
  set h : (Fin n → ℝ) → ℝ := fun y => ε * sumSq (y - a) + expPolyEval P y ^ 2 with hh
  have hcont : Continuous h := by
    have : Continuous fun y : Fin n → ℝ => sumSq (y - a) :=
      continuous_sumSq.comp (continuous_id.sub continuous_const)
    exact (continuous_const.mul this).add ((continuous_expPolyEval P).pow 2)
  have hhp : ∀ i, h (p i) ≤ ε * (2 * R2 + 2) := by
    intro i
    have h1 := sumSq_sub_le (p i) a
    have h2 := hpR i
    simp only [hh, hpZ i]
    nlinarith
  have hεc : ε * (2 * R2 + 2) < c₀ := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hmin : ∀ i, ∃ x, (Metric.infDist x (T i) < δ / 3 ∧ sumSq x < M) ∧
      ∀ y, Metric.infDist y (T i) ≤ δ / 3 → sumSq y ≤ M → h x ≤ h y := by
    intro i
    set Vi := {x : Fin n → ℝ | Metric.infDist x (T i) ≤ δ / 3} ∩ {x | sumSq x ≤ M}
    have hV : IsCompact Vi :=
      isCompact_sumSq_le (isClosed_le (Metric.continuous_infDist_pt (T i)) continuous_const) M
    have hpV : p i ∈ Vi := ⟨by
      change Metric.infDist (p i) (T i) ≤ δ / 3
      rw [Metric.infDist_zero_of_mem (hpT i)]; positivity, (hpK i).2⟩
    obtain ⟨x, hxV, hxmin⟩ := hV.exists_isMinOn ⟨p i, hpV⟩ hcont.continuousOn
    have hxp : h x ≤ h (p i) := hxmin hpV
    have hxV1 : Metric.infDist x (T i) ≤ δ / 3 := hxV.1
    have hxV2 : sumSq x ≤ M := hxV.2
    refine ⟨x, ⟨?_, ?_⟩, fun y hy1 hy2 => hxmin ⟨hy1, hy2⟩⟩
    · rcases lt_or_eq_of_le hxV1 with hlt | heq
      · exact hlt
      · exfalso
        have h1 := (hc₀le i).trans (hcle i x heq hxV2)
        have h2 : expPolyEval P x ^ 2 ≤ h x := by
          simp only [hh]; have := sumSq_nonneg (x - a); nlinarith
        linarith [hhp i]
    · rcases lt_or_eq_of_le hxV2 with hlt | heq
      · exact hlt
      · exfalso
        have h1 := sumSq_le_sub x a
        have h2 : ε * sumSq (x - a) ≤ h x := by
          simp only [hh]; nlinarith [sq_nonneg (expPolyEval P x)]
        have h3 : 2 * R2 + 3 ≤ sumSq (x - a) := by rw [heq] at h1; linarith
        have h4 : ε * (2 * R2 + 3) ≤ h x := le_trans (mul_le_mul_of_nonneg_left h3 hεpos.le) h2
        have := hhp i
        nlinarith
  choose x hxint hxmin using hmin
  refine ⟨x, ?_, fun i => ?_⟩
  · intro i j hij
    by_contra hne
    obtain ⟨t, ht, hdt⟩ := (Metric.infDist_lt_iff (hTne i)).1 (hxint i).1
    obtain ⟨t', ht', hdt'⟩ := (Metric.infDist_lt_iff (hTne j)).1 (hxint j).1
    have hsep := hδsep i t ht t' (hTK j ht') (Set.disjoint_right.1 (hTdisj i j hne) ht')
    have hlt : dist t t' < δ := by
      calc dist t t' ≤ dist t (x i) + dist (x i) t' := dist_triangle _ _ _
        _ = dist (x i) t + dist (x j) t' := by rw [dist_comm t, hij]
        _ < δ / 3 + δ / 3 := add_lt_add hdt hdt'
        _ < δ := by linarith
    linarith
  · have hO : IsOpen {y : Fin n → ℝ | Metric.infDist y (T i) < δ / 3 ∧ sumSq y < M} :=
      (isOpen_lt (Metric.continuous_infDist_pt (T i)) continuous_const).inter
        (isOpen_lt continuous_sumSq continuous_const)
    filter_upwards [hO.mem_nhds (hxint i)] with y hy
    exact hxmin i y hy.1.le hy.2.le

-- Sard's theorem in equal dimensions gives regular values of a differentiable self-map of `ℝⁿ`
-- arbitrarily close to `0`.
private theorem exists_regular_value {n : ℕ} {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {Φ' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hΦ : ∀ x, HasFDerivAt Φ (Φ' x) x)
    {r : ℝ} (hr : 0 < r) : ∃ b, ‖b‖ < r ∧ ∀ x, Φ x = b → (Φ' x).det ≠ 0 := by
  set s := {x | (Φ' x).det = 0}
  have h0 : MeasureTheory.volume (Φ '' s) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (fun x _ => (hΦ x).hasFDerivWithinAt) (fun x hx => hx)
  have hpos : 0 < MeasureTheory.volume (Metric.ball (0 : Fin n → ℝ) r) :=
    Metric.measure_ball_pos _ _ hr
  have hns : ¬ Metric.ball (0 : Fin n → ℝ) r ⊆ Φ '' s := fun hsub =>
    hpos.ne' (MeasureTheory.measure_mono_null hsub h0)
  obtain ⟨b, hb, hbs⟩ := Set.not_subset.1 hns
  exact ⟨b, by simpa using hb, fun x hx hdet => hbs ⟨x, hdet, hx⟩⟩

-- The value map of a square system of exponential polynomials.
noncomputable def sysMap {k : ℕ} (G : Fin k → MvPolynomial (Fin k ⊕ Fin k) ℝ) (x : Fin k → ℝ) :
    Fin k → ℝ := fun i => expPolyEval (G i) x

-- At a local minimum of `ε * |y - a|² + P(y)²`, half the gradient vanishes, coordinate by
-- coordinate.
theorem grad_eq_of_isLocalMin {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ) (ε : ℝ)
    (a x : Fin n → ℝ) (hmin : IsLocalMin (fun y => ε * sumSq (y - a) + expPolyEval P y ^ 2) x)
    (i : Fin n) : ε * x i + expPolyEval (P * dX i P) x = ε * a i := by
  have hterm : ∀ j, HasFDerivAt (fun y : Fin n → ℝ => (y j - a j) ^ 2)
      ((2 * (x j - a j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
    intro j
    have h0 : HasFDerivAt (fun y : Fin n → ℝ => y j - a j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
      (hasFDerivAt_apply j x).sub_const (a j)
    convert h0.pow 2 using 2
    simp
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have hd := (h1.const_mul ε).add ((hasFDerivAt_expPolyEval P x).pow 2)
  have hmin' : IsLocalMin (fun y : Fin n → ℝ =>
      ε * (∑ j ∈ Finset.univ, (y j - a j) ^ 2) + expPolyEval P y ^ 2) x := hmin
  have hL := hmin'.hasFDerivAt_eq_zero hd
  have := congrArg (fun L => L (Pi.single i 1)) hL
  simp only [add_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    dotL_sum, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_apply] at this
  simp only [expPolyEval_mul]
  norm_num at this
  linarith

-- For `m` zeros of an exponential polynomial `P` in pairwise distinct connected components of its
-- zero set, one square system of exponential polynomials, with degrees bounded in terms of `P`
-- alone, has at least `m` nondegenerate zeros.
theorem le_encard_nondeg {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℝ) {m : ℕ}
    (p : Fin m → (Fin n → ℝ)) (hpZ : ∀ i, expPolyEval P (p i) = 0)
    (hp : ∀ i j, i ≠ j → p j ∉ connectedComponentIn {z | expPolyEval P z = 0} (p i)) :
    ∃ G : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ,
      (∀ i, (G i).totalDegree ≤ max 1 (P.totalDegree + ∑ j, (dX j P).totalDegree)) ∧
      (∃ (ε : ℝ) (b : Fin n → ℝ), ∀ x i,
        sysMap G x i = ε * x i + expPolyEval (P * dX i P) x - b i) ∧
      (m : ℕ∞) ≤ {x | sysMap G x = 0 ∧ (fderiv ℝ (sysMap G) x).det ≠ 0}.encard := by
  obtain ⟨ε, hε, hmin⟩ := exists_local_minima P p hpZ hp
  set Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => ε * y i + expPolyEval (P * dX i P) y with hΦ
  set Φ' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun y =>
    ContinuousLinearMap.pi fun i =>
      ε • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
        Real.dotL (fun j => expPolyEval (dX j (P * dX i P)) y) with hΦ'
  have hΦd : ∀ y, HasFDerivAt Φ (Φ' y) y := fun y =>
    hasFDerivAt_pi.2 fun i =>
      ((hasFDerivAt_apply i y).const_mul ε).add (hasFDerivAt_expPolyEval _ y)
  have hr : 0 < ε / (n + 1) := by positivity
  obtain ⟨b, hb, hreg⟩ := exists_regular_value hΦd hr
  set a : Fin n → ℝ := ε⁻¹ • b with ha
  have hj : ∀ j, |a j| ≤ 1 / (n + 1) := by
    intro j
    have h1 : |b j| ≤ ‖b‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm b j
    simp only [ha, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hε]
    rw [inv_mul_le_iff₀ hε]
    calc |b j| ≤ ‖b‖ := h1
      _ ≤ ε / (n + 1) := hb.le
      _ = ε * (1 / (n + 1)) := by ring
  have hasumSq : sumSq a ≤ 1 := by
    unfold sumSq
    calc ∑ j, a j ^ 2 ≤ ∑ _j : Fin n, (1 / (n + 1 : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hj j) 2
      _ = n * (1 / (n + 1)) ^ 2 := by simp
      _ ≤ 1 := by
          rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
          nlinarith
  obtain ⟨x, hxinj, hxmin⟩ := hmin a hasumSq
  set G : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ :=
    fun i => C ε * X (Sum.inl i) + P * dX i P - C (b i) with hG
  have hsys : sysMap G = fun y => Φ y - b := by
    funext y i
    simp only [sysMap, hG, hΦ, expPolyEval_sub, expPolyEval_add, expPolyEval_mul, expPolyEval_C,
      expPolyEval_X_inl, Pi.sub_apply]
  refine ⟨G, fun i => ?_, ⟨ε, b, fun x i => by rw [hsys]; rfl⟩, ?_⟩
  · have hdi : (dX i P).totalDegree ≤ ∑ j, (dX j P).totalDegree :=
      Finset.single_le_sum (f := fun j => (dX j P).totalDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    calc (G i).totalDegree
        ≤ max (C ε * X (Sum.inl i) + P * dX i P).totalDegree (C (b i) :
            MvPolynomial (Fin n ⊕ Fin n) ℝ).totalDegree := totalDegree_sub _ _
      _ ≤ max (max (C ε * X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) ℝ).totalDegree
            (P * dX i P).totalDegree) 0 := by
          rw [totalDegree_C]; exact max_le_max (totalDegree_add _ _) le_rfl
      _ ≤ max (max 1 (P.totalDegree + (dX i P).totalDegree)) 0 := by
          refine max_le_max (max_le_max ?_ (totalDegree_mul _ _)) le_rfl
          calc (C ε * X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) ℝ).totalDegree
              ≤ (C ε : MvPolynomial (Fin n ⊕ Fin n) ℝ).totalDegree +
                  (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) ℝ).totalDegree :=
                totalDegree_mul _ _
            _ = 1 := by rw [totalDegree_C, totalDegree_X]
      _ ≤ max 1 (P.totalDegree + ∑ j, (dX j P).totalDegree) := by
          rw [max_eq_left (Nat.zero_le _)]; omega
  · have hsub : Set.range x ⊆ {y | sysMap G y = 0 ∧ (fderiv ℝ (sysMap G) y).det ≠ 0} := by
      rintro _ ⟨i, rfl⟩
      have hsol : Φ (x i) = b := by
        funext j
        have h1 := grad_eq_of_isLocalMin P ε a (x i) (hxmin i) j
        simp only [hΦ]
        rw [h1]
        simp only [ha, Pi.smul_apply, smul_eq_mul]
        field_simp
      have hfd : fderiv ℝ (sysMap G) (x i) = Φ' (x i) := by
        rw [hsys]; exact ((hΦd (x i)).sub_const b).fderiv
      refine ⟨by rw [hsys]; simp [hsol], by rw [hfd]; exact hreg (x i) hsol⟩
    calc (m : ℕ∞) = (Set.range x).encard := by
          rw [← Set.image_univ, hxinj.injOn.encard_image, Set.encard_univ,
              ENat.card_eq_coe_fintype_card,
            Fintype.card_fin]
      _ ≤ _ := Set.encard_le_encard hsub

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set MvPolynomial

noncomputable section

-- Real coordinate space of dimension `n`.
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n m d e : ℕ} {s : Finset (Fin n)} {f g : Vec n → ℝ}

-- A degree bound using exponentials only at the specified coordinates.
inductive Cost (s : Finset (Fin n)) : ℕ → (Vec n → ℝ) → Prop
  | const (a : ℝ) : Cost s 0 (fun _ => a)
  | proj (i : Fin n) : Cost s 1 (fun x => x i)
  | exp {i : Fin n} (hi : i ∈ s) : Cost s 1 (fun x => Real.exp (x i))
  | add {d : ℕ} {f g : Vec n → ℝ} (hf : Cost s d f) (hg : Cost s d g) :
      Cost s d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : Vec n → ℝ} (hf : Cost s d f) (hg : Cost s e g) :
      Cost s (d + e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : Vec n → ℝ} (hf : Cost s d f) (h : d ≤ e) : Cost s e f

-- Constants satisfy any degree bound.
theorem Cost.constant (a : ℝ) : Cost s d (fun _ => a) := (Cost.const a).mono (Nat.zero_le d)

-- Scalar multiplication preserves the degree bound.
theorem Cost.const_mul (hf : Cost s d f) (a : ℝ) : Cost s d (fun x => a * f x) := by
  simpa only [zero_add] using (Cost.const a).mul hf

-- Subtracting a constant preserves the degree bound.
theorem Cost.sub_const (hf : Cost s d f) (a : ℝ) : Cost s d (fun x => f x - a) := by
  simpa only [sub_eq_add_neg] using hf.add (.constant (-a))

-- Subtracting two functions preserves their common degree bound.
theorem Cost.sub (hf : Cost s d f) (hg : Cost s d g) : Cost s d (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.const_mul (-1))

-- Taking a natural power multiplies the degree bound by the exponent.
theorem Cost.pow (hf : Cost s d f) (k : ℕ) : Cost s (k * d) (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using (Cost.const (s := s) 1)
  | succ k ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul hf

-- Finite sums preserve a common degree bound.
theorem Cost.sum {ι : Type*} (t : Finset ι) {F : ι → Vec n → ℝ}
    (h : ∀ i ∈ t, Cost s d (F i)) : Cost s d (fun x => ∑ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .constant _
  | @insert i t hi ih =>
    rw [show (fun x => ∑ j ∈ insert i t, F j x) = fun x => F i x + ∑ j ∈ t, F j x by
      funext; rw [Finset.sum_insert hi]]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

-- The degree bound for a product is the sum of the individual bounds.
theorem Cost.prod {ι : Type*} (t : Finset ι) {F : ι → Vec n → ℝ} {w : ι → ℕ}
    (h : ∀ i ∈ t, Cost s (w i) (F i)) : Cost s (∑ i ∈ t, w i) (fun x => ∏ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact .const _
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

-- A determinant has degree at most its order times the entry degree bound.
theorem Cost.det {A : Vec n → Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ i j, Cost s d (fun x => A x i j)) : Cost s (m * d) (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  refine Cost.sum _ (F := fun σ x => (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
    ∏ i : Fin m, A x (σ i) i) fun σ _ => ?_
  apply Cost.const_mul
  simpa using (Cost.prod Finset.univ (w := fun _ => d) (F := fun i x => A x (σ i) i)
    (fun i _ => h _ _))

-- Substitution of functions of degree at most one preserves a total degree bound.
theorem Cost.eval {ι : Type} (P : MvPolynomial ι ℝ) (a : Vec n → ι → ℝ)
    (ha : ∀ i, Cost s 1 (fun x => a x i)) :
    Cost s P.totalDegree (fun x => MvPolynomial.eval (a x) P) := by
  have he : (fun x => MvPolynomial.eval (a x) P) = fun x =>
      ∑ v ∈ P.support, P.coeff v * v.prod (fun i k => a x i ^ k) := by
    funext x
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, eval_monomial]
  rw [he]
  refine Cost.sum _ (F := fun v x => P.coeff v * v.prod (fun i k => a x i ^ k)) fun v hv => ?_
  apply Cost.const_mul
  refine Cost.mono ?_ (le_totalDegree hv)
  exact Cost.prod v.support (F := fun i x => a x i ^ v i) (w := v) (fun i _ => by
    simpa only [mul_one] using (ha i).pow (v i))

-- An exponential polynomial has cost at most its total degree.
theorem Cost.expPoly (P : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    Cost Finset.univ P.totalDegree (fun x => expPolyEval P x) := by
  apply Cost.eval P (fun x => Sum.elim x (Real.exp ∘ x))
  rintro (i | i)
  · exact Cost.proj i
  · exact Cost.exp (Finset.mem_univ i)

-- Every function of bounded cost is represented by an exponential polynomial.
theorem Cost.exists_expPoly (hf : Cost s d f) :
    ∃ P : MvPolynomial (Fin n ⊕ Fin n) ℝ, ∀ x, f x = expPolyEval P x := by
  induction hf with
  | const a => exact ⟨C a, by simp⟩
  | proj i => exact ⟨X (Sum.inl i), by simp⟩
  | @exp i _ => exact ⟨X (Sum.inr i), by simp⟩
  | add _ _ ih jh =>
    obtain ⟨P, hp⟩ := ih
    obtain ⟨Q, hq⟩ := jh
    exact ⟨P + Q, by simp [hp, hq]⟩
  | mul _ _ ih jh =>
    obtain ⟨P, hp⟩ := ih
    obtain ⟨Q, hq⟩ := jh
    exact ⟨P * Q, by simp [hp, hq]⟩
  | mono _ _ ih => exact ih

-- A function of bounded cost is continuously differentiable.
theorem Cost.smooth (hf : Cost s d f) : ContDiff ℝ 1 f := by
  induction hf with
  | const => exact contDiff_const
  | proj i => exact contDiff_apply ℝ (fun _ : Fin n => ℝ) i
  | @exp i _ => exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).exp
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ _ ih => exact ih

-- A function of bounded cost is differentiable.
theorem Cost.diff (hf : Cost s d f) : Differentiable ℝ f := hf.smooth.differentiable one_ne_zero

-- Differentiation in a constant direction preserves the degree bound.
theorem Cost.direction (hf : Cost s d f) (v : Vec n) :
    Cost s d (fun x => fderiv ℝ f x v) := by
  induction hf with
  | const a => simpa using (Cost.const (s := s) 0)
  | proj i =>
    simp only [(hasFDerivAt_apply i _ (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ)).fderiv]
    exact .constant _
  | @exp i hi =>
    have he : (fun x : Vec n => fderiv ℝ (fun z => Real.exp (z i)) x v) =
        fun x => v i * Real.exp (x i) := by
      funext x
      rw [((hasFDerivAt_apply i x (𝕜 := ℝ)).exp).fderiv]
      simp [mul_comm]
    rw [he]
    exact (Cost.exp hi).const_mul _
  | @add d f g hf hg ih jh =>
    have he : (fun x => fderiv ℝ (f + g) x v) =
        fun x => fderiv ℝ f x v + fderiv ℝ g x v := by
      funext x
      rw [((hf.diff x).hasFDerivAt.add (hg.diff x).hasFDerivAt).fderiv]
      rfl
    change Cost s d (fun x => fderiv ℝ (f + g) x v)
    rw [he]
    exact ih.add jh
  | @mul d e f g hf hg ih jh =>
    have he : (fun x => fderiv ℝ (fun z => f z * g z) x v) =
        fun x => f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
      funext x
      change fderiv ℝ (f * g) x v = _
      rw [((hf.diff x).hasFDerivAt.mul (hg.diff x).hasFDerivAt).fderiv]
      simp [mul_comm]
    rw [he]
    exact (hf.mul jh).add (ih.mul hg)
  | mono _ h ih => exact ih.mono h

-- The zeros of a map at which its derivative is invertible.
def SimpleZeros (F : Vec n → Vec n) : Set (Vec n) :=
  {x | F x = 0 ∧ (fderiv ℝ F x).det ≠ 0}

-- Square systems of degree at most `d`, with exponentials only at the coordinates in `s`, have at
-- most `N` simple zeros.
def SimpleBound (s : Finset (Fin n)) (d N : ℕ) : Prop :=
  ∀ F : Vec n → Vec n, (∀ i, Cost s d (fun x => F x i)) → (SimpleZeros F).encard ≤ N

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
