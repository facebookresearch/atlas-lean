/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SymmetricCircle.PuncturedRoots
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Multiplication on a finite symmetric product of the circle

Interpolate the lower coefficients of the original configuration and of the padded
product, with constant term fixed. No interpolated root is zero. Returning the negatives of
the unordered roots to the unit circle by radial projection gives a deformation over
multiplication.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.K, after Example 4K.4, printed pp. 481–482.
-/

public noncomputable section

open ContinuousMap Set Function Topology
open scoped unitInterval Polynomial

namespace AlgebraicTopology.SymmetricCircle

@[expose] def Stage (n : ℕ) : TopCat :=
  let := TopologicalSpace.coinduced (fun a : Fin n → Circle => Sym.ofVector (List.Vector.ofFn a))
    inferInstance
  TopCat.of (Sym Circle n)

private abbrev tup {A : Type} {n : ℕ} (v : Fin n → A) := Sym.ofVector (List.Vector.ofFn v)
private abbrev topology (A : Type) [TopologicalSpace A] (n : ℕ) :=
  TopologicalSpace.coinduced (tup (A := A) (n := n)) inferInstance

private lemma tup_quot (A : Type) [TopologicalSpace A] (n : ℕ) :
    letI := topology A n
    IsQuotientMap (tup (A := A) (n := n)) := by
  let := topology A n
  refine ⟨⟨rfl⟩, ?_⟩; rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with | _ l =>
    change l.length = n at hs; subst n; refine ⟨l.get, Sym.ext ?_⟩
    change (↑(List.Vector.toList (List.Vector.ofFn l.get)) : Multiset A) = ↑l
    rw [List.Vector.toList_ofFn, List.ofFn_get]

private lemma tup_coe {A : Type} {n : ℕ} (v : Fin n → A) : (tup v).val = Finset.univ.val.map v := by
  change (↑(List.Vector.toList (List.Vector.ofFn v)) : Multiset A) = _
  rw [List.Vector.toList_ofFn]; simp

private lemma map_tup {A B : Type} {n : ℕ} (f : A → B) (v : Fin n → A) :
    Sym.map f (tup v) = tup (f ∘ v) := by
  apply Sym.ext; change (tup v).val.map f = (tup _).val; rw [tup_coe, tup_coe, Multiset.map_map]

private lemma cont_map {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (n : ℕ) : @Continuous (Sym A n) (Sym B n) (topology A n) (topology B n)
      (Sym.map f) := by
  let := topology A n; let := topology B n
  apply (tup_quot A n).continuous_iff.mpr
  have e : Sym.map f ∘ tup (n := n) = tup ∘ (fun v : Fin n → A => f ∘ v) := funext (map_tup f)
  rw [e]; exact (tup_quot B n).continuous.comp
    (continuous_pi fun j => f.continuous.comp (continuous_apply j))

private local instance (n : ℕ) : TopologicalSpace (Sym Circle n) := topology Circle n
private local instance (n : ℕ) : TopologicalSpace (Sym Nonzero n) := topology Nonzero n

private def inc : C(Circle, Nonzero) := ⟨fun q => ⟨q.val, q.coe_ne_zero⟩,
  continuous_subtype_val.subtype_mk _⟩
private def phase : C(Nonzero, Circle) := ⟨fun z => ⟨z.val / (‖z.val‖ : ℂ),
  mem_sphere_zero_iff_norm.mpr (by simp [z.2])⟩,
  (continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    (fun z => by simp [z.2])).subtype_mk _⟩

/- Apply the inclusion and radial projection entrywise, on unordered tuples. -/
def includeCircle (n : ℕ) : C(Stage n, Punctured n) := ⟨Sym.map inc, cont_map inc n⟩
def normalize (n : ℕ) : C(Punctured n, Stage n) := ⟨Sym.map phase, cont_map phase n⟩

@[simp] theorem normalize_include (n : ℕ) (s : Stage n) : normalize n (includeCircle n s) = s := by
  change Sym.map phase (Sym.map inc s) = s
  have e : phase ∘ inc = id := funext fun q => Circle.ext (by
    change q.val / (‖q.val‖ : ℂ) = q.val; simp)
  exact (Sym.map_map phase inc s).trans ((congrArg (fun k : Circle → Circle => Sym.map k s) e).trans
    (Sym.map_id s))

/-- **Multiplication of unordered points of the circle is continuous.**
Multiplication forgets ordering and counts repeated entries with their multiplicities.
In the polynomial with factors $T+a$, it is the constant coefficient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, immediately after Example 4K.4, pp. 481–482, for the
polynomial coordinates. The marked multiplication map is derived here. -/
def multiply (n : ℕ) : C(Stage n, Circle) where
  toFun s := s.val.prod
  continuous_toFun := by
    apply (tup_quot Circle n).continuous_iff.mpr
    change Continuous fun v : Fin n → Circle => (tup v).val.prod
    simp_rw [tup_coe]; exact continuous_finsetProd _ fun j _ => continuous_apply j

@[simp] theorem multiply_tuple {n : ℕ} (v : Fin n → Circle) :
    multiply n (Sym.ofVector (List.Vector.ofFn v)) = ∏ i, v i := by
  change (tup v).val.prod = _; rw [tup_coe]; rfl

/- Keep the designated point and pad the remaining entries by ones. -/
def pad (n : ℕ) : C(Circle, Stage (n + 1)) where
  toFun q := tup (Fin.cons q (fun _ : Fin n => 1))
  continuous_toFun := (tup_quot Circle _).continuous.comp (continuous_pi fun i => by
    cases i using Fin.cases with
    | zero => exact continuous_id
    | succ j => simpa only [Fin.cons_succ] using
        (continuous_const : Continuous (fun _ : Circle => (1 : Circle))))

@[simp] theorem multiply_pad (n : ℕ) (q : Circle) : multiply (n + 1) (pad n q) = q := by
  rw [show pad n q = tup (Fin.cons q (fun _ : Fin n => 1)) from rfl, multiply_tuple,
    Fin.prod_univ_succ]; simp

theorem pad_eq (n : ℕ) (q : Circle) : pad n q =
    Sym.ofVector (List.Vector.ofFn (Fin.cons q (fun _ : Fin n => 1))) := by rfl

theorem include_tuple_coeff {n : ℕ} (a : Fin (n + 1) → Circle) (i : Fin (n + 1)) :
    (polynomialCoordinates n (includeCircle _ (Sym.ofVector (List.Vector.ofFn a)))).val i =
      (∏ j, (Polynomial.X + Polynomial.C (a j : ℂ))).coeff i := by
  change (polynomialCoordinates n (Sym.map inc (tup a))).val i = _
  rw [map_tup]; exact coordinates_tuple (inc ∘ a) i

private lemma zero_include {n : ℕ} (s : Stage (n + 1)) :
    (polynomialCoordinates n (includeCircle _ s)).val 0 = (multiply _ s : ℂ) := by
  rw [coordinates_zero]; change (Multiset.map Subtype.val (s.val.map inc)).prod = (s.val.prod : ℂ)
  rw [Multiset.map_map]; exact (Circle.coeHom.map_multiset_prod s.val).symm

/-- **The product of radially projected entries is the phase of the constant coefficient.**
For a positive finite multiset of nonzero complex numbers, first divide each entry by
its norm and then multiply. The result is the constant coefficient of its monic
polynomial with factors $T+a$, divided by the norm of that coefficient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, after Example 4K.4, pp. 481–482, for the punctured-plane
coordinates. The formula comparing radial projection and multiplication is derived here. -/
theorem multiply_normalize {n : ℕ} (s : Punctured (n + 1)) :
    (multiply _ (normalize _ s) : ℂ) = (polynomialCoordinates n s).val 0 /
      (‖(polynomialCoordinates n s).val 0‖ : ℂ) := by
  rw [coordinates_zero]; obtain ⟨v, rfl⟩ := (tup_quot Nonzero _).surjective s
  change (multiply _ (Sym.map phase (tup v)) : ℂ) = _
  rw [map_tup, multiply_tuple, tup_coe, Multiset.map_map]
  change Circle.coeHom (∏ i, phase (v i)) = (∏ i, (v i).val) / (‖∏ i, (v i).val‖ : ℂ)
  rw [map_prod]; change (∏ i, (v i).val / (‖(v i).val‖ : ℂ)) = _
  rw [Finset.prod_div_distrib, norm_prod, Complex.ofReal_prod]

private abbrev position {n : ℕ} (s : Stage (n + 1)) : Coeff n :=
  polynomialCoordinates n (includeCircle _ s)
private abbrev anchor {n : ℕ} (s : Stage (n + 1)) := pad n (multiply _ s)

private def slide {n : ℕ} (t : I) (s : Stage (n + 1)) : Coeff n :=
  ⟨(1 - (t : ℝ) : ℝ) • (position s).val + (t : ℝ) • (position (anchor s)).val, by
    change (1 - (t : ℝ)) • (position s).val 0 + (t : ℝ) • (position (anchor s)).val 0 ≠ 0
    rw [zero_include, zero_include, multiply_pad]
    simpa only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, ← add_mul,
      sub_add_cancel, one_mul] using (multiply _ s).coe_ne_zero⟩

private lemma continuous_slide (n : ℕ) :
    Continuous (fun z : I × Stage (n + 1) => slide z.1 z.2) := by
  have h : Continuous (position (n := n)) :=
    (polynomialCoordinates n).continuous.comp (includeCircle _).continuous
  have k : Continuous (anchor (n := n)) := (pad n).continuous.comp (multiply _).continuous
  exact (((continuous_const.sub continuous_fst.subtype_val).smul (continuous_subtype_val.comp
    (h.comp continuous_snd))).add (continuous_fst.subtype_val.smul
      (continuous_subtype_val.comp ((h.comp k).comp continuous_snd)))).subtype_mk _

private lemma slide_zero {n : ℕ} (s : Stage (n + 1)) : slide 0 s = position s := by
  apply Subtype.ext; simp [slide]
private lemma slide_one {n : ℕ} (s : Stage (n + 1)) : slide 1 s = position (anchor s) := by
  apply Subtype.ext; simp [slide]

/-- **The finite symmetric circle product deforms onto the circle of padded configurations.**
For $d\ge1$, continuously deform an unordered configuration of $d$ circle points to its
product padded by $d-1$ ones. The deformation interpolates monic polynomial coefficients
and projects the negatives of the resulting nonzero roots radially back to the circle
(the factors are $T+a$).

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, after Example 4K.4, pp. 481–482, for the homotopy type
of the finite symmetric products. This particular deformation is derived here. -/
def deformation (n : ℕ) : Homotopy (.id (Stage (n + 1))) ((pad n).comp (multiply _)) where
  toFun z := normalize _ ((polynomialCoordinates n).symm (slide z.1 z.2))
  continuous_toFun := (normalize _).continuous.comp ((polynomialCoordinates n).symm.continuous.comp
    (continuous_slide n))
  map_zero_left s := by rw [slide_zero, Homeomorph.symm_apply_apply, normalize_include]; rfl
  map_one_left s := by rw [slide_one, Homeomorph.symm_apply_apply, normalize_include]; rfl

/- A way to identify intermediate configurations without choosing an ordering of the roots. -/
theorem deformation_eq_of_coeff {n : ℕ} (t : I) (s v : Stage (n + 1))
    (h : ∀ i, (polynomialCoordinates n (includeCircle _ v)).val i =
      (1 - (t : ℝ)) • (polynomialCoordinates n (includeCircle _ s)).val i +
      (t : ℝ) • (polynomialCoordinates n (includeCircle _ (pad n (multiply _ s)))).val i) :
    deformation n (t, s) = v := by
  have eq : slide t s = position v := Subtype.ext (funext fun i => (h i).symm)
  change normalize _ ((polynomialCoordinates n).symm (slide t s)) = _
  rw [eq, Homeomorph.symm_apply_apply, normalize_include]

private lemma slide_const {n : ℕ} (t : I) (s : Stage (n + 1)) :
    (slide t s).val 0 = (multiply _ s : ℂ) := by
  change (1 - (t : ℝ)) • (position s).val 0 + (t : ℝ) • (position (anchor s)).val 0 = _
  rw [zero_include, zero_include, multiply_pad]; simp [Complex.real_smul]; ring

/-- **The symmetric-product deformation preserves multiplication and fixes the section.**
Throughout the deformation of a positive finite symmetric power of the circle, the
product of all entries stays constant. Every configuration already consisting of one
point and the remaining entries equal to one is fixed for the whole homotopy.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, following Example 4K.4, pp. 481–482, for the polynomial
coordinates and circle homotopy type. The two simultaneous constraints are derived here. -/
theorem deformation_over (n : ℕ) (t : I) :
    (∀ s, multiply (n + 1) (deformation n (t, s)) = multiply _ s) ∧
    ∀ q, deformation n (t, pad n q) = pad n q := by
  constructor
  · intro s; apply Circle.ext
    change (multiply _ (normalize _ ((polynomialCoordinates n).symm (slide t s))) : ℂ) = _
    rw [multiply_normalize, Homeomorph.apply_symm_apply, slide_const]; simp
  · intro q
    have e : slide t (pad n q) = position (pad n q) := by
      apply Subtype.ext
      change (1 - (t : ℝ)) • _ + (t : ℝ) • (position (pad n (multiply _ _))).val = _
      rw [multiply_pad, ← add_smul, sub_add_cancel, one_smul]
    change normalize _ ((polynomialCoordinates n).symm (slide t (pad n q))) = _
    rw [e, Homeomorph.symm_apply_apply, normalize_include]

/-- **Multiplication is a homotopy equivalence from every positive symmetric power to the circle.**
For each positive finite degree, multiply the unordered circle points. The homotopy
inverse inserts the given point and pads by ones. Multiplication after padding is
strictly the identity; the other composite is homotopic to the identity.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, after Example 4K.4, pp. 481–482, for the circle homotopy
type. The equivalence with these specified maps is derived here. -/
def circleEquivalence (n : ℕ) : Stage (n + 1) ≃ₕ Circle where
  toFun := multiply _
  invFun := pad n
  left_inv := ⟨(deformation n).symm⟩
  right_inv := ⟨(Homotopy.refl (.id Circle)).cast
    (ContinuousMap.ext (fun q => (multiply_pad n q).symm)) rfl⟩

@[simp] lemma circleEquivalence_apply (n : ℕ) (s : Stage (n + 1)) :
    circleEquivalence n s = s.val.prod := by rfl

/-- **Every strict multiplication fiber of a finite symmetric circle power is contractible.**
For a specified unit complex number, all unordered configurations of a fixed positive
size having exactly that product contract inside the same fiber, to that number padded
by ones. These are ordinary subspace fibers, not homotopy fibers.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, pp. 481–482, for the circle homotopy type. Contractibility
of each strict product fiber by this deformation is derived here. -/
theorem contractible_fiber (n : ℕ) (q : Circle) :
    ContractibleSpace ((multiply (n + 1)) ⁻¹' {q}) := by
  rw [contractible_iff_id_nullhomotopic]
  let center : (multiply (n + 1)) ⁻¹' {q} := ⟨pad n q, multiply_pad n q⟩
  refine ⟨center, ⟨{ toFun z := ⟨deformation n (z.1, z.2.val),
                       ((deformation_over n z.1).1 z.2.val).trans z.2.2⟩
                     continuous_toFun := ((deformation n).continuous.comp
                       (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _
                     map_zero_left := fun z => Subtype.ext ((deformation n).apply_zero z.val)
                     map_one_left := fun z => Subtype.ext (((deformation n).apply_one z.val).trans
                       (congrArg (pad n) z.2)) }⟩⟩

end AlgebraicTopology.SymmetricCircle
