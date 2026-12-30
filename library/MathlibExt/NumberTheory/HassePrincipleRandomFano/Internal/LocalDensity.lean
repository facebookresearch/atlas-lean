/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PrimitiveLimit

/-!
# Random Fano hypersurfaces: local densities at finitely many primes

For a positive modulus, an existing limit for an open convex radial region gives equidistribution
in residue classes. Residue-class limits also exist for `soluble d n`, which expresses real
solubility for `n ≥ 2`. For `d ≥ 1`, there are bounds on the number of forms admitting a singular
projective zero modulo a prime power. For `2 ≤ d ≤ n`, the primitive lattice proportion of forms
soluble over `ℝ` and at all primes up to a fixed bound has a limit.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

set_option autoImplicit false

namespace HassePrincipleRandomFano

open MvPolynomial Filter NumberField Real

open scoped LinearAlgebra.Projectivization

variable (d n : ℕ)

open IsDedekindDomain

open scoped Pointwise

/-! ### Equidistribution in open convex radial regions and limits for `soluble d n` -/

namespace Residues

open PrimitiveLimit MeasureTheory

/-- Residue vectors of degree-`d` coefficients modulo `m`. -/
abbrev Test (m : ℕ) := Mon d n → ZMod m

/-- Coefficientwise reduction of an integer vector modulo `m`. -/
def residue (m : ℕ) (a : Vec d n) : Test d n m := fun i => (a i : ZMod m)

private def cell {m : ℕ} (b : Test d n m) (C : Set (Space d n)) (a : Vec d n) :=
  residue d n m a = b ∧ castVec d n a ∈ C

variable {d n} {m : ℕ}

private lemma length_add (a b : Vec d n) :
    lengthVec d n (a + b) ≤ lengthVec d n a + lengthVec d n b := by
  unfold lengthVec
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  simp only [Pi.add_apply, Int.cast_add, add_sq, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => (a i : ℝ)) (fun i => (b i : ℝ))
  linarith

private lemma cast_mult (k : ℕ) (a : Vec d n) :
    castVec d n (mult d n k a) = (k : ℝ) • castVec d n a := by
  funext i; simp [castVec, mult]

private lemma cast_add (a b : Vec d n) : castVec d n (a + b) = castVec d n a + castVec d n b := by
  funext i; simp [castVec]

private lemma get_shift (hm : 0 < m) (b : Test d n m) {C : Set (Space d n)}
    (hC : IsOpen C) (hr : radial d n C) (he : ∃ a, castVec d n a ∈ C) :
    ∃ w : Vec d n, cell d n b C w := by
  obtain ⟨a, ha⟩ := he
  let z := fun i => (b i).cast (R := ℤ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : Tendsto (fun k : ℕ => (m : ℝ) * k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hm'
  have hlim : Tendsto (fun k : ℕ => castVec d n a + ((m : ℝ) * k)⁻¹ • castVec d n z)
      atTop (nhds (castVec d n a)) := by
    simpa using (tendsto_const_nhds (x := castVec d n a)).add
      (ht.inv_tendsto_atTop.smul (tendsto_const_nhds (x := castVec d n z)))
  obtain ⟨k, hk, hh⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (hC.mem_nhds ha))).exists
  refine ⟨mult d n (m*k) a + z, ?_, ?_⟩
  · funext i
    simp [residue, mult, z]
  · rw [cast_add, cast_mult, Nat.cast_mul, ← hr _ ((m : ℝ) * k)⁻¹ (by positivity),
      smul_add, inv_smul_smul₀ (by positivity)]
    exact hh

private lemma cell_compare (hm : 0 < m) (b : Test d n m) {C : Set (Space d n)}
    (hC : IsOpen C) (hr : radial d n C) (hc : Convex ℝ C) :
    ∃ B : ℝ, ∀ x : ℝ, (region d n (fun a => castVec d n a ∈ C) ((x - B) / m)).ncard ≤
      (region d n (cell d n b C) x).ncard ∧ (region d n (cell d n b C) x).ncard ≤
      (region d n (fun a => castVec d n a ∈ C) ((x + B) / m)).ncard := by
  by_cases he : ∃ a, castVec d n a ∈ C
  swap
  · push Not at he
    exact ⟨0, fun x => by simp [region, cell, he]⟩
  obtain ⟨w, hw, hwc⟩ := get_shift hm b hC hr he
  obtain ⟨v, hv, hvc⟩ := get_shift hm (-b) hC hr he
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hadd {a b : Vec d n} (ha : castVec d n a ∈ C) (hb : castVec d n b ∈ C) :
      castVec d n (a + b) ∈ C := by
    rw [cast_add, ← hr _ (1/2) (by norm_num), smul_add]
    exact hc ha hb (by norm_num) (by norm_num) (by norm_num)
  let B := max (lengthVec d n w) (lengthVec d n v)
  refine ⟨B, fun x => ⟨?_, ?_⟩⟩
  · refine Set.ncard_le_ncard_of_injOn (fun a => w + mult d n m a) ?_
      ((add_right_injective w).comp (mult_inj d n hm)).injOn (finite_region d n _ _)
    rintro a ⟨ha, hc'⟩
    refine ⟨(length_add _ _).trans ?_, ?_, hadd hwc ?_⟩
    · rw [length_mult]
      rw [le_div_iff₀ hm'] at ha
      linarith [show lengthVec d n w ≤ B from le_max_left _ _]
    · rw [← hw]
      funext i
      simp [residue, mult]
    · rwa [cast_mult, hr _ _ hm']
  · let U := region d n (fun a => castVec d n a ∈ C) ((x + B) / m)
    have hU : U.Finite := finite_region d n _ _
    rw [← Set.ncard_image_of_injective U (mult_inj d n hm)]
    refine Set.ncard_le_ncard_of_injOn (fun a => v + a) ?_ (add_right_injective v).injOn
      (hU.image _)
    rintro a ⟨ha, har, hac⟩
    have hdv (i) : (m : ℤ) ∣ (v+a) i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Pi.add_apply, Int.cast_add]
      change residue d n m v i + residue d n m a i = 0
      rw [hv, har, Pi.neg_apply, neg_add_cancel]
    obtain ⟨u, hu⟩ := (multiple_iff d n m (v+a)).mp hdv
    refine ⟨u, ⟨?_, ?_⟩, hu⟩
    · rw [le_div_iff₀ hm', mul_comm, ← length_mult, hu]
      exact (length_add _ _).trans (by linarith [show lengthVec d n v ≤ B from le_max_right _ _])
    · have hh := hadd hvc hac
      rw [← hu, cast_mult, hr _ _ hm'] at hh
      exact hh

private lemma cell_limit (hm : 0 < m) (b : Test d n m) {C : Set (Space d n)}
    (hC : IsOpen C) (hr : radial d n C) (hc : Convex ℝ C)
    {l : ℝ} (hl : Tendsto (ratio d n (fun a => castVec d n a ∈ C)) atTop (nhds l)) :
    Tendsto (ratio d n (cell d n b C)) atTop (nhds (l / m ^ Dim d n)) := by
  obtain ⟨B, hb⟩ := cell_compare hm b hC hr hc
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let P := fun a => castVec d n a ∈ C
  have shift (r : ℝ) : Tendsto (fun x : ℝ =>
      ((region d n P ((x + r) / m)).ncard : ℝ) / x ^ Dim d n) atTop (nhds (l / m ^ Dim d n)) := by
    have hdiv : Tendsto (fun x : ℝ => (x+r) / m) atTop atTop :=
      (tendsto_atTop_add_const_right _ r tendsto_id).atTop_div_const hm'
    have hs : Tendsto (fun x : ℝ => (1 + r/x) / m) atTop (nhds (1 / (m : ℝ))) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := r)).div_atTop
          (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))).div_const
          (m : ℝ)
    have hlim := (hl.comp hdiv).mul (hs.pow (Dim d n))
    rw [div_pow, one_pow, one_div, ← div_eq_mul_inv] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hdiv.eventually (eventually_gt_atTop 0)]
      with x hx hj
    change ratio d n P ((x + r) / m) * ((1 + r / x) / m) ^ Dim d n = _
    rw [ratio, show (1 + r / x) / m = (x + r) / m / x by field_simp,
      div_pow ((x+r) / (m : ℝ)) x, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hj.ne')]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift (-B)) (shift B) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hb x).1) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hb x).2) (by positivity)

private lemma pos_radial (t : ℝ) : radial d n (positive d n t) := by
  intro a r hr
  have hh (x) : t * value d n (r • a) x = r * (t * value d n a x) := by
    simp only [value, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  simp only [positive, Set.mem_ofPred_eq, hh, mul_pos_iff_of_pos_left hr]

private lemma real_cell_limit (hm : 0 < m) (b : Test d n m) :
    limitExists d n (cell d n b (soluble d n)) := by
  have hp (t : ℝ) : limitExists d n (cell d n b (positive d n t)) := by
    obtain ⟨l, hl⟩ := full_limit d n _ (pos_radial t) (positive_open d n t).measurableSet
      ((positive_convex d n t).addHaar_frontier volume)
    exact ⟨_, cell_limit hm b (positive_open d n t) (pos_radial t) (positive_convex d n t) hl⟩
  obtain ⟨l, hl⟩ := full_limit d n Set.univ (fun _ _ _ => Iff.rfl) MeasurableSet.univ (by simp)
  have ht := cell_limit hm b isOpen_univ (fun _ _ _ => Iff.rfl) convex_univ hl
  obtain ⟨lp, hpos⟩ := hp 1
  obtain ⟨ln, hneg⟩ := hp (-1)
  refine ⟨_, (ht.sub (hpos.add hneg)).congr' (Eventually.of_forall fun A => ?_)⟩
  let F := fun C => region d n (cell d n b C) A
  have hdis : Disjoint (F (positive d n 1)) (F (positive d n (-1))) := by
    apply Set.disjoint_left.mpr
    intro a ha ha'
    let x : Fin (n + 1) → ℝ := fun _ => 1
    have hx : x ∈ Sphere n := by simp [Sphere, x]
    have h := ha.2.2 x hx
    have h' := ha'.2.2 x hx
    linarith
  have hs : F (positive d n 1) ∪ F (positive d n (-1)) ⊆ F Set.univ := by
    rintro a (h | h) <;> exact ⟨h.1, h.2.1, trivial⟩
  have he : F (soluble d n) = F Set.univ \ (F (positive d n 1) ∪ F (positive d n (-1))) := by
    ext a
    simp only [F, region, cell, soluble, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union,
      Set.mem_sdiff, Set.mem_univ]
    tauto
  have hc := Set.ncard_sdiff_add_ncard_of_subset hs (finite_region d n _ A)
  rw [← he, Set.ncard_union_eq hdis (finite_region d n _ A) (finite_region d n _ A)] at hc
  change ((F Set.univ).ncard : ℝ) / A ^ Dim d n -
    (((F (positive d n 1)).ncard : ℝ) / A ^ Dim d n +
    ((F (positive d n (-1))).ncard : ℝ) / A ^ Dim d n) = ((F (soluble d n)).ncard : ℝ) / A ^ Dim d n
  rw [← hc, Nat.cast_add, Nat.cast_add, add_div, add_div, add_sub_cancel_right]

private lemma residue_limit (hm : 0 < m) (S : Finset (Test d n m)) :
    limitExists d n (fun a => residue d n m a ∈ S ∧ castVec d n a ∈ soluble d n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    exact Eventually.of_forall fun A => by simp [ratio, region]
  | @insert b S hb ih =>
    obtain ⟨l, hl⟩ := real_cell_limit hm b
    obtain ⟨k, hk⟩ := ih
    refine ⟨_, (hl.add hk).congr' (Eventually.of_forall fun A => ?_)⟩
    let F := fun T : Finset (Test d n m) => region d n
      (fun a => residue d n m a ∈ T ∧ castVec d n a ∈ soluble d n) A
    let U := region d n (cell d n b (soluble d n)) A
    have hdis : Disjoint U (F S) := Set.disjoint_left.mpr fun a ha hs =>
      hb (ha.2.1 ▸ hs.2.1)
    have he : F (insert b S) = U ∪ F S := by
      ext a
      simp only [F, U, region, cell, Finset.mem_insert, Set.mem_ofPred_eq, Set.mem_union]
      tauto
    change (U.ncard : ℝ) / A ^ Dim d n + (F S).ncard / A ^ Dim d n =
      ((F (insert b S)).ncard : ℝ) / A ^ Dim d n
    rw [he, Set.ncard_union_eq hdis (finite_region d n _ A) (finite_region d n _ A),
      Nat.cast_add, add_div]

end Residues

/-!
### Counting forms admitting a singular projective zero modulo a prime power
-/

namespace Jets

open Residues

/-- Coefficient vectors with entries in `R` indexed by `Mon d n`. -/
abbrev Co (R : Type) := Mon d n → R
/-- Points with `n + 1` coordinates in `R`. -/
abbrev Pt (n : ℕ) (R : Type) := Fin (n + 1) → R
variable {d n} {R S : Type} [CommRing R] [CommRing S]

/-- The degree-`d` form over a commutative ring with coefficient vector `a`. -/
noncomputable def poly (a : Co d n R) : MvPolynomial (Fin (n + 1)) R :=
  ∑ i, monomial i.1 (a i)

/-- The value at `x` of the form with coefficients `a` over a commutative ring. -/
noncomputable def valAt (a : Co d n R) (x : Pt n R) := eval x (poly a)

/-- Over a commutative ring, the univariate polynomial obtained by adding the variable to coordinate
`i` of `x` before evaluation. -/
noncomputable def line (a : Co d n R) (x : Pt n R) (i : Fin (n + 1)) : Polynomial R :=
  eval₂Hom Polynomial.C (fun k => Polynomial.C (x k) + if k = i then Polynomial.X else 0) (poly a)

/-- The linear coefficient of the restriction to the `i`th coordinate line through `x` over a
commutative ring. -/
noncomputable def jet (a : Co d n R) (x : Pt n R) (i : Fin (n + 1)) := (line a x i).coeff 1

/-- Over a commutative ring, a zero with `x j = 1` and vanishing jets in all directions `i ≠ j`. -/
def singular (a : Co d n R) (x : Pt n R) (j : Fin (n + 1)) :=
  x j = 1 ∧ valAt a x = 0 ∧ ∀ i, i ≠ j → jet a x i = 0

/-- Ring homomorphisms between commutative rings commute with evaluation of forms. -/
lemma map_val (φ : R →+* S) (a : Co d n R) (x : Pt n R) :
    φ (valAt a x) = valAt (φ ∘ a) (φ ∘ x) := by
  simp [valAt, poly, map_sum, eval_monomial, Finsupp.prod]

/-- Ring homomorphisms between commutative rings commute with coordinate jets of forms. -/
lemma map_jet (φ : R →+* S) (a : Co d n R) (x : Pt n R) (i : Fin (n + 1)) :
    φ (jet a x i) = jet (φ ∘ a) (φ ∘ x) i := by
  unfold jet
  rw [← Polynomial.coeff_map]
  simp [line, poly, map_sum, eval₂Hom_monomial, Finsupp.prod, Polynomial.map_sum,
    Polynomial.map_prod, apply_ite]

/-- Over a commutative ring, evaluating `line a x i` at `t` adds `t` to coordinate `i` before
evaluating the form. -/
lemma line_eval (a : Co d n R) (x : Pt n R) (i : Fin (n + 1)) (t : R) :
    (line a x i).eval t = valAt a (fun k => x k + if k = i then t else 0) := by
  simp [line, valAt, poly, map_sum, eval₂Hom_monomial, eval_monomial, Finsupp.prod,
    Polynomial.eval_finsetSum, Polynomial.eval_prod, apply_ite]

/-- For `d ≥ 1`, the exponent vector of `X j ^ (d - 1) * X i`. -/
noncomputable def pivot (hd : 1 ≤ d) (j i : Fin (n + 1)) : Mon d n :=
  ⟨Finsupp.single j (d - 1) + Finsupp.single i 1, by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hd]⟩

/-- For `d ≥ 1`, the sum of the coefficient vectors supported at `pivot hd j i` with weights `u i`
over a commutative ring. -/
noncomputable def shift (hd : 1 ≤ d) (j : Fin (n + 1)) (u : Pt n R) : Co d n R := by
  classical
  exact ∑ i, Pi.single (pivot hd j i) (u i)

/-- Over a commutative ring, adding coefficient vectors adds their forms. -/
lemma poly_add (a b : Co d n R) : poly (a + b) = poly a + poly b := by
  simp [poly, Finset.sum_add_distrib]

/-- For `d ≥ 1` over a commutative ring, the form of `shift hd j u` is
`∑ i, C (u i) * X j ^ (d - 1) * X i`. -/
lemma poly_shift (hd : 1 ≤ d) (j : Fin (n + 1)) (u : Pt n R) :
    poly (shift hd j u) = ∑ i, C (u i) * X j ^ (d-1) * X i := by
  classical
  let L : Co d n R →+ MvPolynomial (Fin (n + 1)) R :=
    { toFun := poly
      map_zero' := by simp [poly]
      map_add' := poly_add }
  change L (∑ i, Pi.single (pivot hd j i) (u i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change poly (Pi.single (pivot hd j i) (u i)) = _
  rw [poly, Finset.sum_eq_single (pivot hd j i)]
  · rw [Pi.single_eq_same]
    unfold pivot
    dsimp only
    rw [monomial_add_single, ← zero_add (Finsupp.single j (d-1)), monomial_add_single, pow_one]
    rfl
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, map_zero]
  · simp

/-- For `d ≥ 1` over a commutative ring and `x j = 1`, the shifted form evaluates to the dot product
of `u` and `x`. -/
lemma val_shift (hd : 1 ≤ d) (x : Pt n R) {j : Fin (n + 1)} (hx : x j = 1) (u : Pt n R) :
    valAt (shift hd j u) x = ∑ i, u i * x i := by
  simp [valAt, poly_shift, hx]

private lemma jet_shift (hd : 1 ≤ d) (x : Pt n R) {j : Fin (n + 1)} (hx : x j = 1) (u : Pt n R)
    {i : Fin (n + 1)} (hi : i ≠ j) : jet (shift hd j u) x i = u i := by
  simp only [jet, line, poly_shift, map_sum, map_mul, map_pow, eval₂Hom_C,
    Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [hx, hi.symm, mul_add]
  · intro k _ hk
    simp [hx, hi.symm, hk]
  · simp

/-- For `d ≥ 1` over a commutative ring, if two forms are singular at the same point in chart `j`
and become equal after adding shifts in that chart, both the forms and the shift parameters
agree. -/
lemma recover (hd : 1 ≤ d) {a b : Co d n R} {x : Pt n R} {j : Fin (n + 1)}
    (ha : singular a x j) (hb : singular b x j) {u v : Pt n R}
    (he : a + shift hd j u = b + shift hd j v) : a = b ∧ u = v := by
  have hne (i) (hi : i ≠ j) : u i = v i := by
    have h := congrArg (fun c => jet c x i) he
    have hh (c d' : Co d n R) : jet (c + d') x i = jet c x i + jet d' x i := by
      simp only [jet, line, poly_add, map_add, Polynomial.coeff_add]
    rw [hh, hh, ha.2.2 i hi, hb.2.2 i hi, jet_shift hd x ha.1 u hi,
      jet_shift hd x ha.1 v hi, zero_add, zero_add] at h
    exact h
  have hval := congrArg (fun c => valAt c x) he
  have hadd (c d' : Co d n R) : valAt (c + d') x = valAt c x + valAt d' x := by
    simp only [valAt, poly_add, map_add]
  rw [hadd, hadd, ha.2.1, hb.2.1, val_shift hd x ha.1, val_shift hd x ha.1,
    zero_add, zero_add, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j _ (by simp), ha.1, mul_one, mul_one, sub_eq_zero] at hval
  · have huv : u = v := funext fun i => by
      by_cases h : i = j
      · subst i; exact hval
      · exact hne i h
    rw [huv] at he
    exact ⟨add_right_cancel he, huv⟩
  · intro k _ hk
    rw [hne k hk, sub_self]

/-- The form over a commutative ring admits a singular zero in some coordinate chart. -/
def bad (a : Co d n R) := ∃ (x : Pt n R) (j : Fin (n + 1)), singular a x j

private lemma bad_count (hd : 1 ≤ d) [Fintype R] :
    Fintype.card R * Nat.card {a : Co d n R // bad a} ≤
      (n + 1) * Fintype.card R ^ Fintype.card (Mon d n) := by
  classical
  let B := {a : Co d n R // bad a}
  choose x j h using fun a : B => (show ∃ x i, singular a.val x i from a.property)
  let code : (R × B) × Pt n R → (Fin (n + 1) × Co d n R) × Pt n R :=
    fun ⟨⟨r, a⟩, u⟩ => ((j a, a.val + shift hd (j a) u), Function.update (x a) (j a) r)
  have hc : Function.Injective code := by
    rintro ⟨⟨r,a⟩,u⟩ ⟨⟨s,b⟩,v⟩ hcode
    simp only [code, Prod.mk.injEq] at hcode
    obtain ⟨⟨hj, he⟩, hw⟩ := hcode
    rw [hj] at he hw
    have hrs : r = s := by simpa using congrFun hw (j b)
    have hx : x a = x b := by
      funext i
      by_cases hi : i = j b
      · rw [hi, (h b).1, ← hj, (h a).1]
      simpa [Function.update_of_ne hi] using congrFun hw i
    have ha := h a
    rw [hj, hx] at ha
    obtain ⟨hab, huv⟩ := recover hd ha (h b) he
    exact Prod.ext (Prod.ext hrs (Subtype.ext hab)) huv
  have hcard := Fintype.card_le_of_injective code hc
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hle := Nat.le_of_mul_le_mul_right hcard (Fintype.card_pos (α := Pt n R))
  simpa only [B, Nat.card_eq_fintype_card, Co, Fintype.card_fun] using hle

section PadicTest

variable (p : ℕ) [hp : Fact p.Prime]

/-- For prime `p`, the integer coefficients viewed in `ℤ_[p]`. -/
noncomputable def intVec (a : Vec d n) : Co d n ℤ_[p] := fun i => a i

private lemma val_padic (a : Vec d n) (x : Pt n ℤ_[p]) :
    ((valAt (intVec p a) x : ℤ_[p]) : ℚ_[p]) = aeval (fun i => (x i : ℚ_[p])) (form d n a) := by
  rw [← PadicInt.algebraMap_apply, map_val]
  simp [valAt, poly, intVec, form, eval_monomial, aeval_monomial, PadicInt.algebraMap_apply]

/-- For prime `p`, solubility over `ℚ_[p]` is equivalent to an integral `p`-adic zero with a
coordinate equal to one. -/
lemma integral_iff (a : Vec d n) : HasSolutionsIn (form d n a) ℚ_[p] ↔
    ∃ (x : Pt n ℤ_[p]) (j : Fin (n + 1)), x j = 1 ∧ valAt (intVec p a) x = 0 := by
  rw [solution_field]
  constructor
  · rintro ⟨x, hx, hfx⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun k => ‖x k‖) Finset.univ_nonempty
    have hjp := (norm_pos_iff.mpr (show x i ≠ 0 from hi)).trans_le (hj i (Finset.mem_univ _))
    let y : Pt n ℤ_[p] := fun k => ⟨x k / x j, by
      change ‖x k / x j‖ ≤ 1
      rw [norm_div, div_le_one₀ hjp]
      exact hj k (Finset.mem_univ _)⟩
    refine ⟨y, j, PadicInt.ext (div_self (norm_pos_iff.mp hjp)), PadicInt.ext ?_⟩
    rw [val_padic, show (fun i => (y i : ℚ_[p])) = (x j)⁻¹ • x by
      funext k; exact div_eq_inv_mul _ _, eval_scalar (form_homogeneous a), hfx, mul_zero]
    rfl
  · rintro ⟨x, j, hx, he⟩
    refine ⟨fun i => (x i : ℚ_[p]), Function.ne_iff.mpr ⟨j, by simp [hx]⟩, ?_⟩
    rw [← val_padic, he]
    rfl

/-- For prime `p`, an integral `p`-adic point with `x j = 1` and value norm strictly below the
squared jet norm in some direction `i ≠ j` gives solubility over `ℚ_[p]`. -/
lemma hensel_step (a : Vec d n) (x : Pt n ℤ_[p]) {j i : Fin (n + 1)}
    (hx : x j = 1) (hi : i ≠ j)
    (h : ‖valAt (intVec p a) x‖ < ‖jet (intVec p a) x i‖ ^ 2) :
    HasSolutionsIn (form d n a) ℚ_[p] := by
  let F := line (intVec p a) x i
  have hev : ∀ t : ℤ_[p], ∀ G : Polynomial ℤ_[p], Polynomial.aeval t G = G.eval t := by
    intro t G
    simp [Polynomial.aeval_def]
  have hc : F.eval 0 = valAt (intVec p a) x := by simp [F, line_eval]
  have hd : F.derivative.eval 0 = jet (intVec p a) x i := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp [jet, F]
  have hlt : ‖Polynomial.aeval (0 : ℤ_[p]) F‖ <
      ‖Polynomial.aeval (0 : ℤ_[p]) F.derivative‖ ^ 2 := by rwa [hev, hev, hc, hd]
  obtain ⟨z, hz, _⟩ := hensels_lemma hlt
  rw [hev, show F = line (intVec p a) x i from rfl, line_eval] at hz
  exact (integral_iff p a).mpr ⟨_, j, by simpa [hi.symm] using hx, hz⟩

private def test (k : ℕ) (a : Vec d n) := ∃ b : Vec d n,
  residue d n (p ^ (2 * k)) a = residue d n (p ^ (2 * k)) b ∧ HasSolutionsIn (form d n b) ℚ_[p]

/-- For prime `p`, reducing `intVec p a` modulo `p^k` gives `residue d n (p^k) a`. -/
lemma red_vec (k : ℕ) (a : Vec d n) :
    (PadicInt.toZModPow k) ∘ intVec p a = residue d n (p ^ k) a := by
  funext i
  simp [intVec, residue]

/-- For prime `p`, a `p`-adic integer reduces to zero modulo `p^k` exactly when its norm is at most
`p^(-k)`. -/
lemma norm_mod (k : ℕ) (v : ℤ_[p]) :
    PadicInt.toZModPow k v = 0 ↔ ‖v‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.norm_le_pow_iff_mem_span_pow]

private lemma test_error (k : ℕ) {a : Vec d n} (ht : test p k a)
    (hn : ¬ HasSolutionsIn (form d n a) ℚ_[p]) : bad (residue d n (p ^ k) a) := by
  obtain ⟨b, he, hb⟩ := ht
  obtain ⟨x, j, hx, hval⟩ := (integral_iff p b).mp hb
  have hsame : residue d n (p ^ k) a = residue d n (p ^ k) b := by
    funext i
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) (b i) (p ^ (2*k))).mp (congrFun he i)
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by omega))) hh
  refine ⟨(PadicInt.toZModPow k) ∘ x, j, by simp [hx], ?_, ?_⟩
  · rw [hsame, ← red_vec, ← map_val, hval, map_zero]
  intro i hi
  rw [← red_vec, ← map_jet, norm_mod]
  have h0 : PadicInt.toZModPow (2*k) (valAt (intVec p a) x) = 0 := by
    rw [map_val, red_vec, he, ← red_vec, ← map_val, hval, map_zero]
  have hle := (norm_mod p (2*k) _).mp h0
  have heq : (p : ℝ) ^ (-((2*k : ℕ) : ℤ)) = ((p : ℝ) ^ (-(k : ℤ))) ^ 2 := by
    rw [show -((2*k : ℕ) : ℤ) = -(k : ℤ) * (↑(2 : ℕ) : ℤ) by omega,
      zpow_mul, zpow_natCast]
  rw [heq] at hle
  exact le_of_not_gt fun hgt => hn (hensel_step p a x hx hi
    (hle.trans_lt (pow_lt_pow_left₀ hgt (by positivity) (by decide))))

end PadicTest
end Jets

namespace LocalSieve
open PrimitiveLimit Residues Jets
variable {d n : ℕ}

private def Approx (P : Vec d n → Prop) := ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
  ∃ Q : Vec d n → Prop,
    (∀ a b, residue d n m a = residue d n m b → (Q a ↔ Q b)) ∧ (∀ a, P a → Q a) ∧
    ∀ᶠ A : ℝ in atTop, ratio d n (fun a => Q a ∧ ¬ P a) A ≤ ε

/-- For `d ≥ 1` and `0 < M ≤ A`, if `P` implies a singular zero in some chart modulo `M`, then
`ratio d n P A ≤ (n + 1) 5^Dim / M`. -/
lemma bad_bound (hd : 1 ≤ d) {M : ℕ} (hm : 0 < M) {P : Vec d n → Prop}
    (hP : ∀ a, P a → bad (residue d n M a)) (A : ℝ) (hA : (M : ℝ) ≤ A) :
    ratio d n P A ≤ ((n : ℝ) + 1) * 5 ^ Dim d n / M := by
  classical
  let _ : NeZero M := ⟨hm.ne'⟩
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have hA' := hm'.trans_le hA
  let S : Finset (Test d n M) := Finset.univ.filter bad
  have hS : Sieve.Covers P M S :=
    fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP a ha⟩
  have hc := Sieve.count_le hm hS hA (F := region d n P A)
    (fun a ha => ⟨ha.2, fun i => (coordinate_bound d n a i).trans ha.1⟩)
  have hb := bad_count (R := ZMod M) (n := n) hd
  rw [ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hb
  have hbc : (M : ℝ) * S.card ≤ ((n : ℝ) + 1) * (M : ℝ) ^ Dim d n := by exact_mod_cast hb
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) hm']
  refine (mul_le_mul_of_nonneg_right hc hm'.le).trans ?_
  calc
    _ = ((M : ℝ) * S.card) * (5 * A / M) ^ Dim d n := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hbc (show 0 ≤ (5 * A / M) ^ Dim d n by positivity)).trans
      (le_of_eq (by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hm'.ne', mul_pow]; ring))

private lemma approx_single (hd : 1 ≤ d) (p : ℕ) [hp : Fact p.Prime] :
    Approx (fun a : Vec d n => HasSolutionsIn (form d n a) ℚ_[p]) := by
  intro ε hε
  have hpow := tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  have hp0 := hp.out.pos
  obtain ⟨k, hk⟩ := (hpow.eventually (eventually_ge_atTop
    ((((n : ℝ) + 1) * 5 ^ Dim d n) / ε))).exists
  refine ⟨p ^ (2*k), by positivity, test p k, ?_, fun a ha => ⟨a, rfl, ha⟩, ?_⟩
  · intro a b he
    unfold test
    rw [he]
  filter_upwards [eventually_ge_atTop ((p ^ k : ℕ) : ℝ)] with A hA
  refine (bad_bound hd (M := p ^ k) (by positivity) (fun a ha => test_error p k ha.1 ha.2)
    A hA).trans ?_
  rw [Nat.cast_pow, div_le_iff₀ (by positivity), mul_comm ε, ← div_le_iff₀ hε]
  exact hk

private lemma reduce_eq {m k : ℕ} (h : k ∣ m) (a b : Vec d n)
    (he : residue d n m a = residue d n m b) : residue d n k a = residue d n k b := by
  funext i
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    ((Int.natCast_dvd_natCast.mpr h).trans
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun he i)))

private lemma approx_and {P Q : Vec d n → Prop} (hP : Approx P) (hQ : Approx Q) :
    Approx (fun a => P a ∧ Q a) := by
  intro ε hε
  obtain ⟨k, hk, S, hs, hps, hs'⟩ := hP (ε/2) (by positivity)
  obtain ⟨l, hl, T, ht, hqt, ht'⟩ := hQ (ε/2) (by positivity)
  refine ⟨k*l, by positivity, fun a => S a ∧ T a,
    fun a b e => and_congr (hs a b (reduce_eq (dvd_mul_right k l) a b e))
      (ht a b (reduce_eq (dvd_mul_left l k) a b e)), fun a h => ⟨hps a h.1, hqt a h.2⟩, ?_⟩
  filter_upwards [hs', ht', eventually_gt_atTop (0 : ℝ)] with A hS hT hA
  let X := region d n (fun a => S a ∧ ¬P a) A
  let Y := region d n (fun a => T a ∧ ¬Q a) A
  have hsub : region d n (fun a => (S a ∧ T a) ∧ ¬(P a ∧ Q a)) A ⊆ X ∪ Y := by
    rintro a ⟨ha, ⟨hb, hc⟩, hn⟩
    by_cases hpa : P a
    · exact Or.inr ⟨ha, hc, fun hqa => hn ⟨hpa, hqa⟩⟩
    · exact Or.inl ⟨ha, hb, hpa⟩
  have hf : (X ∪ Y).Finite := (finite_region d n _ A).union (finite_region d n _ A)
  have hcard := (Set.ncard_le_ncard hsub hf).trans (Set.ncard_union_le X Y)
  apply (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hcard)
    (pow_nonneg hA.le (Dim d n))).trans
  rw [Nat.cast_add, add_div]
  exact (add_le_add hS hT).trans (by linarith)

private def finiteTest (B : ℕ) (a : Vec d n) :=
  ∀ (p : ℕ) [Fact p.Prime], p ≤ B → HasSolutionsIn (form d n a) ℚ_[p]

private lemma approx_finite (hd : 1 ≤ d) (B : ℕ) : Approx (finiteTest (d := d) (n := n) B) := by
  induction B with
  | zero =>
    have h0 (a : Vec d n) : finiteTest 0 a := by
      intro p hp h
      have := hp.out.pos
      omega
    intro ε hε
    refine ⟨1, Nat.zero_lt_one, fun _ => True, fun _ _ _ => Iff.rfl, fun _ _ => trivial,
      Eventually.of_forall fun A => ?_⟩
    simpa [ratio, region, h0] using hε.le
  | succ B ih =>
    by_cases hp : (B+1).Prime
    · let _ : Fact (B+1).Prime := ⟨hp⟩
      have he : finiteTest (d := d) (n := n) (B+1) = fun a => finiteTest B a ∧
          HasSolutionsIn (form d n a) ℚ_[B+1] := by
        funext a
        apply propext
        constructor
        · exact fun h => ⟨fun p _ hle => h p (by omega), h _ le_rfl⟩
        · rintro ⟨h,g⟩ p _ hle
          rcases eq_or_lt_of_le hle with rfl | lt
          · exact g
          exact h p (by omega)
      rw [he]
      exact approx_and ih (approx_single hd _)
    · have he : finiteTest (d := d) (n := n) (B+1) = finiteTest B := by
        funext a
        apply propext
        exact ⟨fun h p _ hle => h p (by omega), fun h p hq hle => h p
          (by have hne : p ≠ B+1 := fun e => hp (e ▸ hq.out); omega)⟩
      rwa [he]

private lemma limit_approx {P : Vec d n → Prop} (hP : Approx P) :
    limitExists d n (fun a => P a ∧ castVec d n a ∈ soluble d n) := by
  classical
  let R := fun a => castVec d n a ∈ soluble d n
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨m, hm, Q, hq, hsub, herr⟩ := hP (ε/4) (by positivity)
  let _ : NeZero m := ⟨hm.ne'⟩
  let S := Finset.univ.filter (fun b : Test d n m => ∃ a, residue d n m a = b ∧ Q a)
  have he (a) : residue d n m a ∈ S ↔ Q a := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b,e,h⟩ => (hq b a e).mp h, fun h => ⟨a, rfl, h⟩⟩
  have hl := residue_limit hm S
  simp_rw [he] at hl
  obtain ⟨l, hl⟩ := hl
  refine ⟨{x | dist x l < ε / 2}, ?_, ?_⟩
  · change ∀ᶠ A in atTop, dist (ratio d n (fun a => P a ∧ R a) A) l < ε/2
    filter_upwards [eventually_gt_atTop (0 : ℝ), herr,
      Metric.tendsto_nhds.mp hl (ε/4) (by positivity)] with A hA ht h
    let U := region d n (fun a => Q a ∧ R a) A
    let V := region d n (fun a => P a ∧ R a) A
    have huv : V ⊆ U := fun a ha => ⟨ha.1, hsub a ha.2.1, ha.2.2⟩
    have hdif : U \ V ⊆ region d n (fun a => Q a ∧ ¬P a) A := by
      rintro a ⟨⟨ha,hqa,hra⟩,hn⟩
      exact ⟨ha,hqa,fun hpa => hn ⟨ha,hpa,hra⟩⟩
    have hh : ((U \ V).ncard : ℝ) / A ^ Dim d n ≤ ε/4 :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard hdif
        (finite_region d n _ A))) (by positivity)).trans ht
    have h0 : 0 ≤ ((U \ V).ncard : ℝ) / A ^ Dim d n := by positivity
    change dist ((U.ncard : ℝ) / A ^ Dim d n) l < ε/4 at h
    change dist ((V.ncard : ℝ) / A ^ Dim d n) l < ε/2
    rw [← Set.ncard_sdiff_add_ncard_of_subset huv (finite_region d n _ A), Nat.cast_add,
      add_div, Real.dist_eq, abs_lt] at h
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro x hx y hy
    change dist x l < ε / 2 at hx
    change dist y l < ε / 2 at hy
    linarith [dist_triangle_right x y l]

/-- For `2 ≤ d ≤ n` and fixed `B`, the primitive lattice proportion soluble over `ℝ` and at every
prime up to `B` converges. -/
lemma finite_limit (hd : 2 ≤ d) (h₁ : d ≤ n) (B : ℕ) :
    ∃ l, Tendsto (latticeRatio d n (SmallLocal n B)) atTop (nhds l) := by
  let Q := fun a : Vec d n => SmallLocal n B (form d n a)
  have hq : limitExists d n Q := by
    have he : Q = fun a => finiteTest B a ∧ castVec d n a ∈ soluble d n := by
      funext a
      rw [← real_iff d n (by omega)]
      exact propext and_comm
    rw [he]
    exact limit_approx (approx_finite (by omega) B)
  have hs : stable d n Q := by
    intro k hk a
    have he : form d n (fun i => (k : ℤ) * a i) = (k : ℚ) • form d n a := by
      simp [form, Finset.smul_sum, smul_monomial]
    have hk' : (k : ℚ) ≠ 0 := by positivity
    simp only [Q, he, SmallLocal]
    refine and_congr (solution_invariant n ℝ _ _ hk') ?_
    exact forall_congr' fun p => forall_congr' fun _ =>
      imp_congr_right fun _ => solution_invariant n ℚ_[p] _ _ hk'
  obtain ⟨l, hl⟩ := primitive_limit d n hd h₁ Q hs hq
  obtain ⟨m, hm⟩ := primitive_count_limit d n hd h₁ (fun _ => True) Set.univ
    (fun _ _ _ => Iff.rfl) MeasurableSet.univ (by simp) (fun _ => Iff.rfl)
  obtain ⟨c, hc, hbound⟩ := lattice_lower d n hd h₁
  have hlo : 1 / c ≤ m := by
    apply ge_of_tendsto hm
    filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with A hb hA
    rw [div_le_div_iff₀ hc (by positivity), one_mul, mul_comm _ c]
    exact hb
  refine ⟨_, (hl.div hm (ne_of_gt ((one_div_pos.mpr hc).trans_le hlo))).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  have he : region d n (fun a => Primitive d n a ∧ Q a) A = lattice d n (SmallLocal n B) A := by
    ext a
    simp only [region, Q, lattice, Set.mem_ofPred_eq, and_left_comm]
  rw [Pi.div_apply, ratio, he]
  exact div_div_div_cancel_right₀ (by positivity : A ^ Dim d n ≠ 0) _ _

end LocalSieve

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
