/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.Selectors

/-!
# Projection and dimension descent on finite samples
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {m n k e d B g H N : ℕ}

private theorem covered_count {ι α : Type} [Fintype ι] {A : Set α} (U : ι → Set α)
    (hc : ∀ z ∈ A, ∃ i, z ∈ U i) (hu : ∀ i, (A ∩ U i).encard ≤ B) :
    A.encard ≤ ↑(Fintype.card ι * B) := by
  have hs : A ⊆ ⋃ i, A ∩ U i := by
    intro z hz
    obtain ⟨i, hi⟩ := hc _ hz
    exact mem_iUnion.mpr ⟨i, hz, hi⟩
  refine (encard_le_encard hs).trans ((encard_iUnion_le_of_fintype _).trans ?_)
  exact (Finset.sum_le_sum (fun i _ => hu i)).trans_eq (by simp)

-- Every set of the given sample format has at most `B` points of degree at most `g` and height at
-- most `H` in its transcendental part.
def Count (n m k e g H B : ℕ) : Prop :=
  ∀ X : Set (Vec n), SampleFormat X m k e → (degreeHeightLE (transPart X) g H).encard ≤ B

-- In fixed dimension `n`: for each fixed presentation dimension `m` and bounds `K` and `E` of
-- polynomial growth on the number and degree of tests, `Count` holds with a bound of polynomial
-- growth.
def UniformCount (n : ℕ) : Prop :=
  ∀ m (K E : ℕ → ℕ → ℕ), Growth K → Growth E → ∃ B : ℕ → ℕ → ℕ, Growth B ∧
    ∀ g H, Count n m (K g H) (E g H) g H (B g H)

-- In fixed dimension `n`: for each fixed presentation dimension `m` and bounds `K` and `E` of
-- polynomial growth on the number and degree of tests, finite sets of points of degree at most `g`
-- and height at most `H` in the transcendental part have hypersurface covers whose number and
-- degree have polynomial growth.
def ThinCover (n : ℕ) : Prop :=
  ∀ m (K E : ℕ → ℕ → ℕ), Growth K → Growth E → ∃ N D : ℕ → ℕ → ℕ, Growth N ∧ Growth D ∧
    ∀ g H (X : Set (Vec n)), SampleFormat X m (K g H) (E g H) →
      ∀ A ⊆ degreeHeightLE (transPart X) g H, A.Finite → Hypersurfaces A (N g H) (D g H)

variable {X A : Set (Vec (n + 1))}

-- The number of projection cases for a hypersurface of bounded degree.
private def projectionFactor (n d : ℕ) := d * (n * signCount n (d + 1) d)

private theorem count_hypersurface (hX : SampleFormat X m k e)
    (h : Count n m (enlarge (n + 1) k d) (max e (max 1 d)) g H B)
    (hA : A ⊆ degreeHeightLE (transPart X) g H) (ha : A.Finite)
    {p : Vec (n + 1) → ℝ} (hp : Cost ∅ d p) (hp' : ∃ z, p z ≠ 0) (hz : ∀ z ∈ A, p z = 0) :
    A.encard ≤ ↑(projectionFactor (n + 1) d * B) := by
  obtain ⟨v, hv⟩ := generic_direction hp hp' ha
  let q := fun j : Fin d => (directional v)^[j.val] p
  have hq : ∀ j, Cost ∅ d (q j) := fun j => hp.jet_cost v j.val
  choose σ hσ using fun j (i : Fin (n + 1)) => selector_cover (hq j) (Pi.single i 1)
  let R := (H : ℝ) ^ g + 1
  let Idx := Fin d × Fin (n + 1) × Fin (signCount (n + 1) (d + 1) d)
  let U := fun a : Idx => selected (q a.1) (Pi.single a.2.1 1) (σ a.1 a.2.1 a.2.2) R
  have hc : ∀ z ∈ A, ∃ a, z ∈ U a := by
    intro z hza
    obtain ⟨j, hj, hj'⟩ := exists_regular_order hp (hz z hza) (hv z hza)
    obtain ⟨i, hi⟩ := coordinate_nonzero hj'
    obtain ⟨l, hl⟩ := hσ j i z
    refine ⟨(j, i, l), ⟨⟨?_, hj⟩, mem_iInter.mpr fun r => hl r⟩, hi⟩
    intro r _
    exact abs_le.mp ((abs_coord_le (hA hza) r).trans (le_add_of_nonneg_right zero_le_one))
  have hu : ∀ a, (A ∩ U a).encard ≤ B := by
    rintro ⟨j, i, l⟩
    have h₁ := descent_count (g := g) (H := H) (X := X) (i := i) (hq j)
      (show 0 < R by unfold R; positivity) (σ j i l)
    exact (encard_le_encard (inter_subset_inter_left _ hA : A ∩ U (j, i, l) ⊆ _)).trans
      (h₁.trans (h _ (hX.descent (hq j) _)))
  simpa only [Idx, Fintype.card_prod, Fintype.card_fin, projectionFactor] using
    covered_count U hc hu

private theorem count_via_projection (hX : SampleFormat X m k e)
    (h : Count n m (enlarge (n + 1) k d) (max e (max 1 d)) g H B)
    (hA : A ⊆ degreeHeightLE (transPart X) g H) (ha : A.Finite)
    (hc : Hypersurfaces A N d) : A.encard ≤ ↑(N * (projectionFactor (n + 1) d * B)) := by
  obtain ⟨q, hq, hcov⟩ := hc
  have h' : ∀ i, (A ∩ {z | q i z = 0}).encard ≤ ↑(projectionFactor (n + 1) d * B) := fun i =>
    count_hypersurface hX h (inter_subset_left.trans hA) (ha.subset inter_subset_left)
      (hq i).1 (hq i).2 (fun _ hz => hz.2)
  simpa only [Fintype.card_fin] using covered_count (fun i => {z | q i z = 0}) hcov h'

-- The test count after adjoining a selector preserves polynomial growth.
private theorem Growth.enlarge {K D : ℕ → ℕ → ℕ} (hK : Growth K) (hD : Growth D) (n : ℕ) :
    Growth (fun g H => Internal.enlarge n (K g H) (D g H)) :=
  hK.add ((Growth.const _).add ((hD.add (.const 1)).add (.const 2)))

private theorem Growth.factor {D : ℕ → ℕ → ℕ} (hD : Growth D) (n : ℕ) :
    Growth (fun g H => projectionFactor n (D g H)) :=
  hD.mul ((Growth.const _).mul ((hD.add (.const 1)).signCount hD n))

-- Counting in dimension `n` and a cover in dimension `n + 1` give counting in `n + 1`.
private theorem UniformCount.step (h : UniformCount n) (hcov : ThinCover (n + 1)) : UniformCount
    (n + 1) := by
  intro m K E hk he
  obtain ⟨N, D, hn, hd, hc⟩ := hcov m K E hk he
  obtain ⟨B, hb, hcount⟩ := h m _ _ (hk.enlarge hd (n + 1)) (he.max ((Growth.const 1).max hd))
  refine ⟨_, hn.mul ((hd.factor (n + 1)).mul hb), fun g H X hX => encard_le_all_finite ?_⟩
  intro A ha hfin
  exact count_via_projection hX (hcount g H) ha hfin (hc g H X hX A ha hfin)

private theorem uniform_zero : UniformCount 0 := by
  intro m K E _ _
  refine ⟨_, Growth.const 1, fun g H X _ => ?_⟩
  rw [Nat.cast_one]
  exact encard_le_one_iff_subsingleton.mpr Set.subsingleton_of_subsingleton

-- Uniform covers in positive dimensions imply uniform counts in all dimensions.
theorem count_of_covers (h : ∀ n, ThinCover (n + 1)) : ∀ n, UniformCount n := by
  intro n
  induction n with
  | zero => exact uniform_zero
  | succ n ih => exact ih.step (h n)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {n m k e : ℕ} {X T : Set (Vec n)} {x : Vec n}

private theorem coordinate_arc (i : Fin n) (x : Vec n) {a b : ℝ} (hab : a < b) :
    IsSemialgebraic ((fun t => Function.update x i t) '' Icc a b) := by
  let U := fun j : {j // j ≠ i} => {z : Vec n | z j.val - x j.val = 0}
  have hu : ∀ j, IsSemialgebraic (U j) := fun j =>
    ((Cost.proj (s := ∅) j.val).sub_const (x j.val)).semialg_zero
  have he : (fun t => Function.update x i t) '' Icc a b =
      {z : Vec n | z i ∈ Icc a b} ∩ ⋂ j, U j := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simpa, mem_iInter.mpr fun j => by simp [U, Function.update_of_ne j.property]⟩
    · rintro ⟨hz, hu⟩
      refine ⟨z i, hz, ?_⟩
      funext j
      by_cases h : j = i
      · simp [h]
      · have hj : z j - x j = 0 := mem_iInter.mp hu ⟨j, h⟩
        simp only [Function.update_of_ne h]; exact (sub_eq_zero.mp hj).symm
  rw [he]
  exact (semialg_interval i hab).inter (Set.definable_iInter_of_finite hu)

-- A preconnected subset of `X` along one coordinate through a point of the transcendental part is
-- that point alone.
theorem coordinate_fibre (i : Fin n) (hc : IsPreconnected T) (hs : T ⊆ X) (hx : x ∈ T)
    (ht : x ∈ transPart X) (hfix : ∀ z ∈ T, ∀ j, j ≠ i → z j = x j) : T ⊆ {x} := by
  intro z hz
  have he : ∀ y ∈ T, Function.update x i (y i) = y := by
    intro y hy
    funext j
    by_cases h : j = i
    · simp [h]
    rw [Function.update_of_ne h, hfix _ hy _ h]
  have hne : z i = x i := by
    by_contra h
    let J := uIcc (x i) (z i)
    let u := fun t => Function.update x i t
    have h₁ : J ⊆ (fun y => y i) '' T :=
      (hc.image _ (continuous_apply i).continuousOn).ordConnected.uIcc_subset
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)
    have h₂ : u '' J ⊆ T := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨y, hy, rfl⟩ := h₁ ht
      change Function.update x i (y i) ∈ T
      rwa [he y hy]
    have hcont : Continuous u := by
      apply continuous_pi; intro j
      by_cases h : j = i
      · simp only [u, h, Function.update_self]; exact continuous_id
      · simp only [u, Function.update_of_ne h]; exact continuous_const
    have hsem : IsSemialgebraic (u '' J) := by
      rcases lt_or_gt_of_ne h with h | h
      · unfold J; rw [uIcc_of_ge h.le]; exact coordinate_arc i x h
      · unfold J; rw [uIcc_of_le h.le]; exact coordinate_arc i x h
    have hx' : x ∈ u '' J := ⟨x i, left_mem_uIcc, he x hx⟩
    have hz' : z ∈ u '' J := ⟨z i, right_mem_uIcc, he z hz⟩
    have hpc : IsPreconnected (u '' J) := isPreconnected_uIcc.image _ hcont.continuousOn
    exact ht.2 (mem_algPart_iff.mpr ⟨_, h₂.trans hs, hsem,
      hpc.infinite_of_nontrivial ⟨z, hz', x, hx', fun e => h (congrFun e i)⟩, ⟨⟨x, hx'⟩, hpc⟩, hx'⟩)
  exact (he z hz).symm.trans ((congrArg (Function.update x i) hne).trans (he x hx))

private theorem FixedSigns.match_sign {ι : Type} {P : ι → Vec n → ℝ} (h : FixedSigns P T)
    {x y : Vec n} (hx : x ∈ T) (hy : y ∈ T) (i : ι) : MatchSign (P i x) (P i y) := by
  rcases h i with h | h | h
  · simp [MatchSign, h _ hx, h _ hy]
  · simp [MatchSign, (h _ hx).ne', (h _ hy).ne', (h _ hx).le, (h _ hy).le]
  · simp [MatchSign, (h _ hx).ne, (h _ hy).ne, (h _ hx).not_ge, (h _ hy).not_ge]

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {m n k e d t g H N : ℕ} {ι : Type} [Fintype ι] {P : ι → Vec m → ℝ}
  {S : Set (Vec m)} {π : Fin n → Fin m}

-- The image of the part of the set with a specified number of active tests.
def stratumImage (P : ι → Vec m → ℝ) (S : Set (Vec m)) (π : Fin n → Fin m) (j : ℕ) :=
  (fun u => u ∘ π) '' {u ∈ S | (active P u).card = j}

-- The projection after ignoring an added initial coordinate.
def projectDrop (π : Fin n → Fin m) : Fin n → Fin (m + 1) := fun i => (π i).succ

-- For tests of bounded degree and a set `S` saturated under their sign classes, each point of a
-- projected stratum has a lift to a zero of the stratum equation such that every preconnected
-- subset of the zero set through this lift projects into the projection of `S`.
theorem component_stratum (hp : ∀ i, Cost Finset.univ e (P i)) (hs : Saturated P S)
    (π : Fin n → Fin m) (j : ℕ) {x : Vec n} (hx : x ∈ stratumImage P S π j) :
    ∃ w, levelWitness P j w = 0 ∧ w ∘ projectDrop π = x ∧
      ∀ T : Set (Vec (m + 1)), w ∈ T → IsPreconnected T → T ⊆ {z | levelWitness P j z = 0} →
        (fun z => z ∘ projectDrop π) '' T ⊆ (fun z => z ∘ π) '' S := by
  obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := hx
  have hyj : y ∈ drop '' {z | levelWitness P j z = 0} := by rw [← active_image]; exact hy'
  obtain ⟨w, hw, rfl⟩ := hyj
  refine ⟨w, hw, rfl, fun T hwt hc ht => ?_⟩
  have hT : ∀ z ∈ drop '' T, (active P z).card = j := by
    intro z hz
    exact (show z ∈ {z | (active P z).card = j} by
      rw [active_image]; exact image_mono ht hz)
  have hsign := signs_of_active (fun i => (hp i).diff.continuous)
    (hc.image drop continuous_id.finTail.continuousOn) hT
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨drop z, hs _ hy _ (hsign.match_sign (mem_image_of_mem _ hwt) (mem_image_of_mem _ hz)), rfl⟩

-- The degree bound of the stratum equation with frozen coordinates.
def sampleDegree (k e : ℕ) := 2 * max (levelCost k e) 1

-- The degree bound for the regular perturbation of a stratum.
def regularDegree (k e : ℕ) := max 1 (sampleDegree k e + sampleDegree k e)

-- If finitely many sets cover `A` and each has a cover by `N` hypersurfaces of degree at most `d`,
-- then `A` has one by their number times `N`.
theorem hypersurfaces_union {A : Set (Vec n)} {C : ι → Set (Vec n)}
    (h : ∀ z ∈ A, ∃ j, z ∈ C j) (hc : ∀ j, Hypersurfaces (C j) N d) :
    Hypersurfaces A (Fintype.card ι * N) d := by
  choose p hp hq using hc
  let E : ι × Fin N ≃ Fin (Fintype.card ι * N) :=
    (Equiv.prodCongr (Fintype.equivFin ι) (Equiv.refl _)).trans finProdFinEquiv
  refine ⟨fun j => p (E.symm j).1 (E.symm j).2, fun j => hp _ _, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := h z hz
  obtain ⟨j, hj⟩ := hq i z hi
  exact ⟨E (i, j), by simpa⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set NumberField

noncomputable section

-- The grid of exponents below a common bound in each variable.
abbrev Exps (n d : ℕ) := Fin n → Fin d

variable {n d g H : ℕ} {K : Type*} [CommRing K]

-- The monomial with a specified grid exponent.
def feature (i : Exps n d) (z : Fin n → K) := ∏ j, z j ^ (i j).val

-- An integer linear combination of the grid monomials.
private def combo (c : Exps n d → ℤ) (z : Fin n → K) := ∑ i, (c i : K) * feature i z

-- The degree of a grid monomial is bounded by the dimension times the side length.
theorem feature_cost (i : Exps n d) : Cost ∅ (n * d) (feature (K := ℝ) i) := by
  have h := Cost.prod (s := (∅ : Finset (Fin n))) Finset.univ (w := fun _ => d)
    (F := fun j z => z j ^ (i j).val) fun j _ => ((Cost.proj j).pow (i j).val).mono
      (by simp)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

private theorem combo_cost (c : Exps n d → ℤ) : Cost ∅ (n * d) (combo (K := ℝ) c) :=
  Cost.sum _ (F := fun i z => (c i : ℝ) * feature i z) fun i _ => (feature_cost i).const_mul _

private theorem map_combo {L : Type*} [CommRing L] (φ : K →+* L) (c : Exps n d → ℤ)
    (x : Fin n → K) :
    φ (combo c x) = combo c (φ ∘ x) := by simp [combo, feature]

private theorem combo_nonzero {c : Exps n d → ℤ} (hc : c ≠ 0) : ∃ z : Vec n, combo c z ≠ 0 := by
  classical
  let a := fun i : Exps n d => Finsupp.equivFunOnFinite.symm (fun j => (i j).val)
  have ha : Function.Injective a := by
    intro i j h
    funext k
    exact Fin.ext (congrArg (fun v : Fin n →₀ ℕ => v k) h)
  let P := ∑ i : Exps n d, MvPolynomial.monomial (a i) (c i : ℝ)
  by_contra! he
  have hp : P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← he x]
    unfold P combo
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    rfl
  apply hc
  funext i
  have h : P.coeff (a i) = 0 := by rw [hp]; rfl
  unfold P at h
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · simpa using h
  · intro j _ hji
    simp [MvPolynomial.coeff_monomial, ha.ne hji]

private theorem integral_combo (c : Exps n d → ℤ) (x : Fin n → K) (a : Fin n → ℕ)
    (h : ∀ j, IsIntegral ℤ ((a j : K) * x j)) :
    IsIntegral ℤ (((∏ j, a j : ℕ) : K) ^ d * combo c x) := by
  rw [Nat.cast_prod, ← Finset.prod_pow, combo, Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [mul_left_comm, feature, ← Finset.prod_mul_distrib]
  exact (isIntegral_intCast _).mul (IsIntegral.prod _ fun j _ => clear_factor (h j) (i j).isLt.le)

private theorem feature_bound {R : ℝ} (hR : 1 ≤ R) {z : Fin n → ℂ} (hz : ∀ j, ‖z j‖ ≤ R)
    (i : Exps n d) : ‖feature i z‖ ≤ R ^ (n * d) := by
  rw [feature, norm_prod]
  calc ∏ j, ‖z j ^ (i j).val‖ ≤ ∏ _j : Fin n, R ^ d := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hz j) _).trans
          (pow_le_pow_right₀ hR (i j).isLt.le)
    _ = _ := by simp [← pow_mul, mul_comm d n]

private theorem norm_combo {R M : ℝ} (hR : 1 ≤ R) (hM : 1 ≤ M) {z : Fin n → ℂ} (hz : ∀ j, ‖z j‖ ≤ R)
    {c : Exps n d → ℤ} (hc : ∀ i, |(c i : ℝ)| ≤ M) :
    ‖combo c z‖ ≤ d ^ n * M * R ^ (n * d) := by
  unfold combo
  apply (norm_sum_le _ _).trans
  calc ∑ i, ‖(c i : ℂ) * feature i z‖ ≤ ∑ _i : Exps n d, M * R ^ (n * d) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (by simpa using hc i) (feature_bound hR hz i) (norm_nonneg _)
          (zero_le_one.trans hM)
    _ = _ := by simp [Exps, mul_assoc]

-- The conjugate bound for a cleared integer combination of monomials.
private def barrier (n d : ℕ) (R M : ℝ) := 1 + (d : ℝ) ^ n * M * R ^ (2 * (n * d))

private theorem barrier_ge (n d : ℕ) {R M : ℝ} (hR : 1 ≤ R) (hM : 1 ≤ M) : 1 ≤ barrier n d R M := by
  have := zero_le_one.trans hR
  have := zero_le_one.trans hM
  unfold barrier
  exact le_add_of_nonneg_right (by positivity)

private theorem denominator_bound {R : ℝ} (a : Fin n → ℕ) (ha : ∀ j, (a j : ℝ) ≤ R)
    (d : ℕ) : ((∏ j, a j : ℕ) : ℝ) ^ d ≤ R ^ (n * d) := by
  rw [Nat.cast_prod, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun j => (a j : ℝ)) (g := fun _ => R) (fun j _ => Nat.cast_nonneg _) (fun j _ => ha j)

private theorem scaled_embedding_bound {L : Type*} [Field L] {x : Fin n → L} {R M : ℝ}
    (hR : 1 ≤ R) (hM : 1 ≤ M) {c : Exps n d → ℤ}
    (hc : ∀ i, |(c i : ℝ)| ≤ M) (a : Fin n → ℕ) (ha : ∀ j, (a j : ℝ) ≤ R)
    (hx : ∀ j (σ : L →+* ℂ), ‖σ (x j)‖ ≤ R) (σ : L →+* ℂ) :
    ‖σ (((∏ j, a j : ℕ) : L) ^ d * combo c x)‖ ≤ barrier n d R M := by
  have hr := zero_le_one.trans hR
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, map_combo]
  refine (mul_le_mul (denominator_bound a ha d) (norm_combo hR hM (fun j => hx j σ) hc)
    (norm_nonneg _) (by positivity)).trans ?_
  unfold barrier
  rw [two_mul, pow_add]
  linarith

private theorem combo_lower {X : Set (Vec n)} {z : Vec n} (hz : z ∈ degreeHeightLE X g H)
    {c : Exps n d → ℤ} {R M : ℝ} (hR : 1 ≤ R) (hM : 1 ≤ M) (hh : (H : ℝ) ^ g ≤ R)
    (hc : ∀ i, |(c i : ℝ)| ≤ M) (hne : combo c z ≠ 0) :
    1 ≤ |combo c z| * (R ^ (n * d) * barrier n d R M ^ g) := by
  obtain ⟨L, hL, hl, x, hx, hσ, hi⟩ := coordinates hz
  have : NumberField L := {}
  choose a ha hb hxa using hi
  let φ := Complex.ofRealHom.comp L.val.toRingHom
  have hS := barrier_ge n d hR hM
  have hB := norm_inv_le_of_integral (integral_combo c x a hxa) hS
    (scaled_embedding_bound hR hM hc a (fun i => (hb i).trans hh)
      (fun i σ => (hσ i σ).trans hh)) φ
  have hφ : ‖φ (combo c x)‖ = |combo c z| := by
    change ‖((L.val.toRingHom (combo c x) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, map_combo,
      show L.val.toRingHom ∘ x = z from funext hx]
  rw [map_mul, map_pow, map_natCast, norm_mul, hφ, norm_pow, Complex.norm_natCast] at hB
  have hn : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  have hp : 0 < ((∏ i, a i : ℕ) : ℝ) ^ d * |combo c z| := by positivity
  rw [inv_le_iff_one_le_mul₀ hp] at hB
  rw [mul_comm _ (barrier _ _ _ _ ^ g), mul_left_comm, mul_comm |combo c z|]
  have hS' := zero_le_one.trans hS
  exact hB.trans (mul_le_mul (pow_le_pow_right₀ hS hl)
    (mul_le_mul_of_nonneg_right (denominator_bound a (fun i => (hb i).trans hh) d)
      (abs_nonneg _)) hp.le (by positivity))

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {α ι : Type} {n d r k W M g H : ℕ} {A : Set α} {L : ι → α → ℝ} {B : ℝ}

-- The functions `L i` on `A` are within `δ` of combinations of `r` functions bounded by one, with
-- coefficients bounded by `B`.
def Factors (A : Set α) (L : ι → α → ℝ) (r : ℕ) (B δ : ℝ) : Prop :=
  ∃ (a : ι → Fin r → ℝ) (φ : Fin r → α → ℝ), (∀ i j, |a i j| ≤ B) ∧
    (∀ j, ∀ z ∈ A, |φ j z| ≤ 1) ∧
    ∀ i, ∀ z ∈ A, |L i z - ∑ j, a i j * φ j z| ≤ δ

-- A bounded factorisation pulls back under a map into its domain.
theorem Factors.pullback {β : Type} {δ : ℝ} (h : Factors A L r B δ) (u : β → α)
    {C : Set β} (hu : MapsTo u C A) : Factors C (fun i x => L i (u x)) r B δ := by
  obtain ⟨a, φ, ha, hφ, hL⟩ := h
  exact ⟨a, fun j x => φ j (u x), ha, fun j _ hx => hφ j _ (hu hx), fun i _ hx => hL i _ (hu hx)⟩

-- Perturbing the observables adds the perturbation bound to the factorisation error.
theorem Factors.approx {δ ε : ℝ} (h : Factors A L r B δ) {G : ι → α → ℝ}
    (he : ∀ i, ∀ x ∈ A, |G i x - L i x| ≤ ε) : Factors A G r B (ε + δ) := by
  obtain ⟨a, φ, ha, hφ, hL⟩ := h
  exact ⟨a, φ, ha, hφ, fun i x hx => (abs_sub_le _ (L i x) _).trans
    (add_le_add (he i _ hx) (hL i _ hx))⟩

variable [Fintype ι]

private theorem integer_kernel (hW : 2 ≤ W) (hm : Fintype.card ι * M ≤ W)
    (hcard : (W ^ 5) ^ r < M ^ Fintype.card ι) {a : ι → Fin r → ℝ}
    (ha : ∀ i j, |a i j| ≤ W) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ M) ∧
      ∀ j, |∑ i, (c i : ℝ) * a i j| ≤ (W : ℝ)⁻¹ := by
  classical
  obtain ⟨code, hcode⟩ := bins hW
  let f := fun (u : ι → Fin M) j => ∑ i, ((u i).val : ℝ) * a i j
  have h₀ : ∀ u j, |f u j| ≤ (W : ℝ) ^ 2 := by
    intro u j
    calc |f u j| ≤ (Fintype.card ι : ℝ) * (M * (W : ℝ)) := by
          refine bounded_sum fun i => ?_
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul (Nat.cast_le.mpr (u i).isLt.le) (ha i j) (abs_nonneg _)
              (Nat.cast_nonneg _)
      _ ≤ _ := by rw [sq (W : ℝ), ← mul_assoc]; gcongr; exact_mod_cast hm
  have hcard' : Fintype.card (Fin r → Fin (W ^ 5)) < Fintype.card (ι → Fin M) := by
    simpa [Fintype.card_fun] using hcard
  obtain ⟨u, v, huv, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u j => code (f u j)) hcard'
  let c := fun i => ((u i).val : ℤ) - (v i).val
  refine ⟨c, ?_, fun i => ?_, fun j => ?_⟩
  · intro hzero
    apply huv
    funext i
    have he := congrFun hzero i
    simp only [c, Pi.zero_apply, sub_eq_zero, Int.natCast_inj] at he
    exact Fin.ext he
  · have hu : ((u i).val : ℝ) ≤ M := Nat.cast_le.mpr (u i).isLt.le
    have hv : ((v i).val : ℝ) ≤ M := Nat.cast_le.mpr (v i).isLt.le
    simp only [c, Int.cast_sub, Int.cast_natCast, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α :=
      ℝ) (u i).val, Nat.cast_nonneg (α := ℝ) (v i).val]
  · simp only [c, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    exact hcode _ _ (h₀ u j) (h₀ v j) (congrFun h j)

private theorem small_sum {W M : ℝ} (hW : 0 < W) (hM : 1 ≤ M)
    {c : ι → ℤ} {a : ι → Fin r → ℝ} {v : Fin r → ℝ} {z : ι → ℝ}
    (hc : ∀ i, |(c i : ℝ)| ≤ M) (hv : ∀ j, |v j| ≤ 1)
    (he : ∀ i, |z i - ∑ j, a i j * v j| ≤ W⁻¹)
    (hs : ∀ j, |∑ i, (c i : ℝ) * a i j| ≤ W⁻¹) :
    |∑ i, (c i : ℝ) * z i| ≤ (Fintype.card ι * M + r) * W⁻¹ := by
  let err := fun i => z i - ∑ j, a i j * v j
  have h₁ : |∑ i, (c i : ℝ) * err i| ≤ (Fintype.card ι : ℝ) * (M * W⁻¹) := by
    refine bounded_sum fun i => ?_
    rw [abs_mul]; exact mul_le_mul (hc i) (he i) (abs_nonneg _) (zero_le_one.trans hM)
  have h₂ : |∑ j, (∑ i, (c i : ℝ) * a i j) * v j| ≤ (r : ℝ) * W⁻¹ := by
    calc _ ≤ (Fintype.card (Fin r) : ℝ) * W⁻¹ := by
            refine bounded_sum fun j => ?_
            rw [abs_mul]
            exact (mul_le_mul (hs j) (hv j) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
         _ = _ := by rw [Fintype.card_fin]
  have hsum : ∑ i, (c i : ℝ) * z i = (∑ i, (c i : ℝ) * err i) +
      ∑ j, (∑ i, (c i : ℝ) * a i j) * v j := by
    simp only [err, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (f := fun j i => (c i : ℝ) * (a i j * v j))]
    ring
  rw [hsum, add_mul, mul_assoc]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private theorem Factors.hypersurface {X A : Set (Vec n)} {R : ℝ}
    (h : Factors A (feature (n := n) (d := d)) r W (W : ℝ)⁻¹)
    (hs : A ⊆ degreeHeightLE X g H) (hR : 1 ≤ R) (hh : (H : ℝ) ^ g ≤ R)
    (hM : 1 ≤ M) (hW : 2 ≤ W) (hm : d ^ n * M ≤ W) (hc : (W ^ 5) ^ r < M ^ (d ^ n))
    (hsize : (d ^ n * (M : ℝ) + r) * (R ^ (n * d) * barrier n d R M ^ g) < W) :
    ∃ q : Vec n → ℝ, Cost ∅ (n * d) q ∧ (∃ z, q z ≠ 0) ∧ ∀ z ∈ A, q z = 0 := by
  obtain ⟨a, φ, ha, hφ, he⟩ := h
  have hj : Fintype.card (Exps n d) = d ^ n := by simp [Exps]
  obtain ⟨c, hne, hcm, hc'⟩ := integer_kernel (M := M) hW (by rwa [hj]) (by rwa [hj]) ha
  refine ⟨combo c, combo_cost c, combo_nonzero hne, fun z hz => ?_⟩
  by_contra h₀
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hS := zero_le_one.trans (barrier_ge n d hR hM')
  have hr := zero_le_one.trans hR
  have h₁ := combo_lower (hs hz) hR hM' hh hcm h₀
  have h₂ := small_sum (a := a) (v := fun j => φ j z) (z := fun i => feature i z)
    (by positivity : (0 : ℝ) < W) hM' hcm (fun j => hφ j z hz) (fun i => he i _ hz) hc'
  rw [hj, Nat.cast_pow] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity)] at h₃
  exact hsize.not_ge h₃

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {n d t g H b r C : ℕ}

-- The binary scale multiplied by the ambient dimension.
def stepBits (n t : ℕ) := (n + 1) * t

-- The precision multiplier used for a monomial grid.
def accuracy (n t : ℕ) := 10 * t * stepBits n t

-- The chosen side length of the grid of monomials.
def degreeN (n C t : ℕ) := 1 + 5 * accuracy n t * (C * accuracy n t) ^ n

-- The binary precision required for the chosen grid.
def precisionN (n C t : ℕ) := accuracy n t * degreeN n C t

-- The rank bound for the chosen precision.
def rankN (n C t : ℕ) := (C * precisionN n C t) ^ n

private theorem growth_accuracy (n : ℕ) : Growth (fun g H => accuracy n (bits g H)) :=
  ((Growth.const 10).mul growth_bits).mul ((Growth.const (n + 1)).mul growth_bits)

-- The side length grows polynomially in degree and logarithmic height.
theorem growth_degreeN (n C : ℕ) : Growth (fun g H => degreeN n C (bits g H)) :=
  (Growth.const 1).add (((Growth.const 5).mul (growth_accuracy n)).mul
    (((Growth.const C).mul (growth_accuracy n)).pow n))

-- The precision grows polynomially in degree and logarithmic height.
theorem growth_precisionN (n C : ℕ) : Growth (fun g H => precisionN n C (bits g H)) :=
  (growth_accuracy n).mul (growth_degreeN n C)

private theorem capacityN (ht : 0 < t) (n C : ℕ) :
    ((2 ^ precisionN n C t : ℕ) ^ 5) ^ rankN n C t <
      (2 ^ (stepBits n t * degreeN n C t)) ^ (degreeN n C t ^ (n + 1)) := by
  let d := degreeN n C t
  let a := accuracy n t
  have hd : 0 < d := by unfold d degreeN; positivity
  have hb : 0 < stepBits n t := by unfold stepBits; positivity
  have h₁ : 5 * a * (C * a) ^ n < stepBits n t * d :=
    lt_of_lt_of_le (by unfold d degreeN a; omega : 5 * a * (C * a) ^ n < d)
        (Nat.le_mul_of_pos_left _ hb)
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  change a * d * (5 * (C * (a * d)) ^ n) < stepBits n t * d * d ^ (n + 1)
  rw [← mul_assoc C a d, mul_pow, pow_succ]
  convert Nat.mul_lt_mul_of_pos_right h₁ (show 0 < d ^ n * d by positivity) using 1; ring

private theorem rankN_bound (ht : 0 < t) (n C : ℕ) : rankN n C t ≤ degreeN n C t ^ (n + 1) := by
  have ha : 0 < 5 * accuracy n t := by unfold accuracy stepBits; positivity
  unfold rankN precisionN
  rw [← mul_assoc C, mul_pow, pow_succ, mul_comm _ (degreeN _ _ _ ^ n)]
  exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_left _ 1))

private theorem inputBound (ht : 0 < t) (d n : ℕ) :
    d ^ (n + 1) ≤ 2 ^ (stepBits n t * d) := by
  calc d ^ (n + 1) ≤ (2 ^ d) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((n + 1) * d) := by rw [← pow_mul, Nat.mul_comm d]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_right _ ht))

private theorem barrierBound (ht : 0 < t) (d n : ℕ) (hd : 0 < d) :
    barrier (n + 1) d (2 ^ t) (2 ^ (stepBits n t * d)) ≤ 2 ^ (5 * (stepBits n t * d)) := by
  let b := stepBits n t * d
  have hb : 0 < b := by unfold b stepBits; positivity
  have hd' : (d : ℝ) ^ (n + 1) ≤ 2 ^ b := by exact_mod_cast inputBound ht d n
  have he : ((2 : ℝ) ^ t) ^ (2 * ((n + 1) * d)) = 2 ^ (2 * b) := by
    rw [← pow_mul]; unfold b stepBits; congr 1; ring
  unfold barrier
  rw [he]
  calc _ ≤ 1 + (2 : ℝ) ^ b * 2 ^ b * 2 ^ (2 * b) := by gcongr
    _ = 1 + 2 ^ (4 * b) := by rw [← pow_add, ← pow_add, show b + b + 2 * b = 4 * b by omega]
    _ ≤ 2 ^ (4 * b + 1) := by
      rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 4 * b)]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (show 4 * b + 1 ≤ 5 * b by omega)

private theorem sizeBound (hg : g + 1 ≤ t) (hd : 0 < d) (hr : r ≤ d ^ (n + 1)) :
    ((d : ℝ) ^ (n + 1) * 2 ^ (stepBits n t * d) + r) * ((2 ^ t) ^ ((n + 1) * d) *
      barrier (n + 1) d (2 ^ t) (2 ^ (stepBits n t * d)) ^ g) < 2 ^ (accuracy n t * d) := by
  have ht : 0 < t := by omega
  let b := stepBits n t * d
  have hb : 0 < b := by unfold b stepBits; positivity
  have h₁ : (d : ℝ) ^ (n + 1) ≤ 2 ^ b := by exact_mod_cast inputBound ht d n
  have h₂ : (r : ℝ) ≤ 2 ^ b := by exact_mod_cast hr.trans (inputBound ht d n)
  have he : ((2 : ℝ) ^ t) ^ ((n + 1) * d) = 2 ^ b := by
    rw [← pow_mul]; unfold b stepBits; congr 1; ring
  have h₃ : (d : ℝ) ^ (n + 1) * 2 ^ b + r ≤ 2 ^ (3 * b) := by
    have h₀ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := b)
    calc _ ≤ (2 : ℝ) ^ b * 2 ^ b + 2 ^ b := by gcongr
      _ ≤ 2 ^ (b + b + 1) := by rw [pow_succ, pow_add]; nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : 0 ≤ barrier (n + 1) d (2 ^ t) (2 ^ b) := by unfold barrier; positivity
  rw [he]
  refine (mul_le_mul h₃ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs
    (barrierBound ht d n hd) g) (by positivity)) (by positivity) (by positivity)).trans_lt ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  change 3 * b + (b + 5 * b * g) < 10 * t * stepBits n t * d
  rw [mul_assoc (10 * t) (stepBits n t) d]
  change 3 * b + (b + 5 * b * g) < 10 * t * b
  nlinarith

-- If the grid monomials have a rank `rankN` approximation of the stated precision on a set of
-- points of degree at most `g` and height at most `H`, that set lies on a nonzero polynomial
-- hypersurface.
theorem feature_hypersurface {A X : Set (Vec (n + 1))} (ha : A ⊆ degreeHeightLE X g H)
    (ht : t = bits g H)
    (hf : Factors A (feature (d := degreeN n C t)) (rankN n C t)
      (2 ^ precisionN n C t) ((2 : ℝ) ^ precisionN n C t)⁻¹) :
    ∃ q : Vec (n + 1) → ℝ, Cost ∅ ((n + 1) * degreeN n C t) q ∧ (∃ z, q z ≠ 0) ∧
      ∀ z ∈ A, q z = 0 := by
  have ht' : 0 < t := ht.symm ▸ bits_pos g H
  let d := degreeN n C t
  let b := stepBits n t * d
  let k := precisionN n C t
  have hd : 0 < d := by unfold d degreeN; positivity
  have hb : 0 < b := by unfold b stepBits; positivity
  have hk : k = 10 * t * b := by unfold k precisionN accuracy b d; ring
  have hw : 2 ≤ (2 : ℕ) ^ k := by
    have hk' : 1 ≤ k := by rw [hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hk')
  have h₁ : d ^ (n + 1) * 2 ^ b ≤ 2 ^ k := by
    refine (Nat.mul_le_mul_right _ (inputBound ht' d n)).trans ?_
    rw [← pow_add, hk]; apply Nat.pow_le_pow_right (by decide)
    change b + b ≤ 10 * t * b; nlinarith
  have hf' : Factors A (feature (d := d)) (rankN n C t) (↑(2 ^ k : ℕ)) (↑(2 ^ k : ℕ) : ℝ)⁻¹ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hf
  refine hf'.hypersurface (M := 2 ^ b) ha (one_le_pow₀ (by norm_num)) (bits_bound g H)
    (one_le_pow₀ (by decide)) hw h₁ (capacityN ht' n C) ?_
  rw [← ht]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, k, precisionN, b, d] using
    sizeBound (show g + 1 ≤ t by rw [ht]; exact bits_ge _ _) hd (rankN_bound ht' n C)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
