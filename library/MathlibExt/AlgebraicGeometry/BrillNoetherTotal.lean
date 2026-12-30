/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BrillNoetherCone
public import MathlibExt.AlgebraicGeometry.BrillNoetherPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

noncomputable section

/-!
# Functions on the total space of an affine bundle

Affine frames on the nonempty intersections of a finite family of principal opens and the algebra
of fibre polynomials regular in those frames. For finite-dimensional `D ≤ M` over an algebraically
closed field of characteristic zero, `ShortBundle` on the punctured cone of maximal minors bounds
the dimension of the projection chart by `2r` (`short_dimension`).
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k R S : Type u} [Field k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {r : ℕ}

open MvPolynomial
namespace Change

-- The chain rule for an algebra map with constant first partial derivatives on the coordinates.
private theorem chain_rule (f : MvPolynomial (Fin r) R →ₐ[k] MvPolynomial (Fin r) S)
    (g : R →ₐ[k] S) (hc : ∀ a, f (C a) = C (g a)) (J : Fin r → Fin r → S)
    (h : ∀ i j, pderiv i (f (X j)) = C (J i j)) (i : Fin r) (p : MvPolynomial (Fin r) R) :
    pderiv i (f p) = ∑ j, J i j • f (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hc]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have ht : pderiv i (f (X j)) = ∑ l, J i l • f (pderiv l (X j)) := by
      rw [h]; simp [pderiv_X, Pi.single_apply, apply_ite, Algebra.smul_def]
    rw [map_mul, pderiv_mul, hp, ht, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [pderiv_mul, map_add, map_mul, map_mul, smul_add, smul_mul_assoc, mul_smul_comm]

-- Affine substitution of the variables over a specified map on the coefficient algebras.
@[expose]
public def affine (g : R →ₐ[k] S) (b : Fin r → S) (J : Fin r → Fin r → S) : Change k (Fin r) R S
    := by
  let w := fun j ↦ C (b j) + ∑ i, C (J i j) * X i
  let f := ((aeval (R := S) w).restrictScalars k).comp (mapAlgHom g)
  have hc (a : R) : f (C a) = C (g a) := by
    change aeval (R := S) w (map g.toRingHom (C a)) = _
    rw [map_C, aeval_C]; rfl
  refine ⟨g, f, hc, J, ?_⟩
  exact private_decl% (by
    apply chain_rule f g hc J
    intro i j
    change pderiv i (aeval (R := S) w (map g.toRingHom (X j))) = _
    rw [map_X, aeval_X]
    simp [w, pderiv_X, Pi.single_apply, mul_ite])

-- Detection of polynomial equality by evaluation on fibres over an infinite field.
private theorem ext_points {Z : Type u} [Infinite k] {p q : MvPolynomial (Fin r) (Z → k)}
    (h : ∀ (z : Z) (x : Fin r → k), eval₂Hom (Pi.evalRingHom _ z) x p =
      eval₂Hom (Pi.evalRingHom _ z) x q) : p = q := by
  have he (z : Z) : map (Pi.evalRingHom _ z) p = map (Pi.evalRingHom _ z) q := by
    apply MvPolynomial.funext
    intro x
    rw [eval_map, eval_map]; exact h z x
  ext d z
  have e := congrArg (fun f : MvPolynomial (Fin r) k ↦ f.coeff d) (he z)
  simp only [coeff_map] at e
  exact e

-- Substitution at a point is given by the same affine formula on its coordinates.
private theorem eval_affine (g : R →ₐ[k] S) (b : Fin r → S) (J : Fin r → Fin r → S)
    (φ : S →+* k) (v : Fin r → k) (p : MvPolynomial (Fin r) R) :
    eval₂Hom φ v ((affine g b J).f p) = eval₂Hom (φ.comp g.toRingHom)
      (fun j ↦ φ (b j) + ∑ i, φ (J i j) * v i) p := by
  have he (j : Fin r) : (affine g b J).f (X j) = C (b j) + ∑ i, C (J i j) * X i := by
    let w := fun j ↦ C (b j) + ∑ i, C (J i j) * X i
    change aeval (R := S) w (map g.toRingHom (X j)) = _
    rw [map_X, aeval_X]
  induction p using MvPolynomial.induction_on with
  | C a => rw [(affine g b J).constants, eval₂Hom_C, eval₂Hom_C]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, he, hp]; simp

end Change

variable {Z : Type u}

-- Pointwise affine fibre coordinates; no regularity is required for the original frame.
public structure Axes (k Z : Type u) [Field k] (r : ℕ) where
  b : Fin r → Z → k
  J : Fin r → Fin r → Z → k

namespace Axes

-- Change from the common ambient coordinates to these coordinates at `z`.
@[expose]
public def atPoint (F : Axes k Z r) (z : Z) (v : Fin r → k) : Fin r → k :=
  fun j ↦ F.b j z + ∑ i, F.J i j z * v i

-- Change from the polynomial ring in these coordinates to the ambient polynomial ring.
@[expose]
public def chart (F : Axes k Z r) (A : Subalgebra k (Z → k)) : Change k (Fin r) A (Z → k) :=
  Change.affine A.val F.b F.J

-- Existence of the stated one-sided affine inverse on every fibre.
@[expose]
public def Invertible (F : Axes k Z r) : Prop :=
  ∃ G : Axes k Z r, ∀ z v, F.atPoint z (G.atPoint z v) = v

-- A regular affine map relating two sets of coordinates on a common open.
@[expose]
public def Over (A : Subalgebra k (Z → k)) (F G : Axes k Z r) : Prop :=
  ∃ L : Axes k Z r, (∀ j, L.b j ∈ A) ∧ (∀ i j, L.J i j ∈ A) ∧
    ∀ z v, F.atPoint z v = L.atPoint z (G.atPoint z v)

-- Pulling a polynomial from a fibre chart and then evaluating it.
public theorem eval_chart (F : Axes k Z r) (A : Subalgebra k (Z → k)) (z : Z) (v : Fin r → k)
    (p : MvPolynomial (Fin r) A) :
    eval₂Hom (Pi.evalRingHom _ z) v ((F.chart A).f p) =
      eval₂Hom ((Pi.evalRingHom _ z).comp A.val.toRingHom) (F.atPoint z v) p :=
  Change.eval_affine A.val F.b F.J _ _ p

-- A regular transition between affine coordinate systems over the indicated coefficient algebras,
-- for an infinite base field.
private theorem transition [Infinite k] {F G : Axes k Z r} {A B : Subalgebra k (Z → k)} (h : A ≤ B)
    (he : Over B F G) : ∃ L : Change k (Fin r) A B, L.thenMap (G.chart B) = F.chart A := by
  obtain ⟨L, hb, hJ, hL⟩ := he
  let f := Subalgebra.inclusion h
  let b (j) : B := ⟨L.b j, hb j⟩
  let J (i j) : B := ⟨L.J i j, hJ i j⟩
  refine ⟨Change.affine f b J, Change.ext ?_⟩
  apply AlgHom.ext
  intro p
  apply Change.ext_points
  intro z v
  change eval₂Hom _ _ ((G.chart B).f ((Change.affine f b J).f p)) = _
  rw [eval_chart, Change.eval_affine, eval_chart, hL]; rfl

-- Injectivity on forms for an invertible frame over an infinite field.
private theorem faithful [Infinite k] (F : Axes k Z r) (A : Subalgebra k (Z → k)) (h : F.Invertible)
    (n : ℕ) : Function.Injective ((F.chart A).pull n) := by
  obtain ⟨G, hG⟩ := h
  let D := Change.affine (AlgHom.id k (Z → k)) G.b G.J
  let I := Change.affine A.val (fun _ : Fin r ↦ 0) (fun i j ↦ if i = j then 1 else 0)
  have hi (p : MvPolynomial (Fin r) A) : I.f p = map A.val.toRingHom p := by
    apply Change.ext_points
    intro z v
    rw [show I = _ from rfl]
    change eval₂Hom _ _ ((Change.affine A.val (fun _ : Fin r ↦ 0)
      (fun i j ↦ if i = j then 1 else 0)).f p) = _
    rw [Change.eval_affine]
    have hs : (fun j : Fin r ↦ (Pi.evalRingHom (fun _ : Z ↦ k) z) 0 +
        ∑ i : Fin r, (Pi.evalRingHom (fun _ : Z ↦ k) z) (if i = j then 1 else 0) * v i) = v := by
      funext j; simp [apply_ite, ite_mul]
    rw [hs]
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp
  have hin : Function.Injective I.f := by
    rw [show ⇑I.f = ⇑(map (σ := Fin r) A.val.toRingHom) from funext hi]
    exact map_injective _ Subtype.val_injective
  have hin' := I.injective_pull hin (fun l i ↦ if l = i then 1 else 0) (by
    intro l j; change (∑ i, (if l = i then 1 else 0) * (if i = j then 1 else 0 : Z → k)) = _
    simp) n
  have he : (F.chart A).thenMap D = I := by
    apply Change.ext
    apply AlgHom.ext
    intro p
    apply Change.ext_points
    intro z v
    change eval₂Hom _ _ ((Change.affine (AlgHom.id k (Z → k)) G.b G.J).f ((F.chart A).f p)) = _
    rw [Change.eval_affine]
    change eval₂Hom (Pi.evalRingHom _ z) (G.atPoint z v) ((F.chart A).f p) = _
    rw [eval_chart, hG, hi]
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp
  intro x y hxy
  apply hin'
  rw [← he, Change.pull_comp, Change.pull_comp, hxy]

end Axes

-- The polynomial bundle associated to compatible invertible affine coordinates over an infinite
-- field.
private def coordinateBundle [Infinite k] {ι : Type} (A : Set ι → Subalgebra k (Z → k))
    (hA : Monotone A) (F : Set ι → Axes k Z r)
    (hin : ∀ s, s.Nonempty → (F s).Invertible)
    (ht : ∀ s t, s.Nonempty → s ⊆ t → Axes.Over (A t) (F s) (F t)) : AffineBundle A r where
  chart s := (F s).chart (A s)
  base _ := rfl
  faithful s hs := (F s).faithful (A s) (hin s hs)
  transition s t hs hst := Axes.transition (hA hst) (ht s t hs hst)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k Z E : Type u} [Field k] [AddCommGroup E] [Module k E] [Module (Z → k) E]
  [IsScalarTower k (Z → k) E] {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : Subalgebra k (Z → k)}

-- A system of coefficients on which the algebra `A` acts by multiplication.
private structure Coefficients (A : Subalgebra k (Z → k)) (E : Type u) [AddCommGroup E]
    [Module k E] [Module (Z → k) E] where
  space : Submodule k E
  closed : ∀ a : A, ∀ z ∈ space, a.val • z ∈ space

namespace Coefficients

variable (M : Coefficients A E)

-- Any larger power also clears the denominator.
omit [IsScalarTower k (Z → k) E] in
private theorem pow_more (d : A) (x : E) {n m : ℕ} (hle : n ≤ m)
    (hx : d.val ^ n • x ∈ M.space) : d.val ^ m • x ∈ M.space := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, pow_add, mul_smul]
  exact M.closed (d ^ a) _ hx

-- Sections that become global after multiplication by a power of `d`.
private def away (d : A) : Submodule k E where
  carrier := {x | ∃ n : ℕ, d.val ^ n • x ∈ M.space}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [smul_add]
    exact add_mem (M.pow_more d x (Nat.le_add_right _ _) hn)
      (M.pow_more d y (Nat.le_add_left _ _) hm)
  smul_mem' := by
    rintro a x ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [smul_comm]; exact M.space.smul_mem _ hn

-- The denominator criterion for regularity.
private theorem mem_away {x : E} {d : A} : x ∈ M.away d ↔
    ∃ n : ℕ, d.val ^ n • x ∈ M.space := Iff.rfl

-- Restriction after multiplying the denominator by another factor.
private theorem mono {d e : A} (h : d ∣ e) : M.away d ≤ M.away e := by
  obtain ⟨a, rfl⟩ := h
  rintro x ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [mul_comm, Subalgebra.coe_mul, mul_pow, mul_smul]
  exact M.closed (a ^ m) _ hm

-- The system of these sections on all intersections inside a fixed principal open.
private def patches (d : A) (a : ι → A) (s : Set ι) : Submodule k E :=
  M.away (d * denominator a s)

-- Restriction to smaller intersections.
private theorem patches_mono (d : A) (a : ι → A) : Monotone (M.patches d a) := by
  classical
  intro s t h
  apply M.mono
  exact mul_dvd_mul_left d (Finset.prod_dvd_prod_of_subset _ _ a (by simpa using h))

private theorem clear {n : ℕ} (d : A) (a : ι → A) (z : sections ι (M.patches d a) (n + 1))
    (i : ι) (t : Fin n → ι) : ∃ l : ℕ,
      ((d * denominator a (Set.range t) * a i).val ^ l) • insert i z.val t ∈ M.space := by
  apply M.mem_away.mp
  apply M.mono _ (z.property.2 (Fin.cons i t))
  rw [mul_assoc]
  exact mul_dvd_mul_left _ (denom_cons a i t)

omit [IsScalarTower k (Z → k) E] in
private theorem weights [Nonempty ι] (d : A) (a : ι → A) (n m : ℕ) (c : ι → A)
    (h : ∑ i, c i * a i ^ n = d ^ m) :
    ∃ t : ι → Z → k, ∑ i, t i = 1 ∧
      ∀ i, d.val ^ (m + 1) * t i = d.val * (c i).val * (a i).val ^ n := by
  classical
  let j := Classical.arbitrary ι
  let t (i : ι) (z : Z) := if d.val z = 0 then (if i = j then 1 else 0) else
    (d.val z ^ m)⁻¹ * (c i * a i ^ n).val z
  refine ⟨t, ?_, fun i ↦ ?_⟩
  · funext z; rw [Finset.sum_apply]
    by_cases hz : d.val z = 0
    · simp [t, hz]
    · have he := congrArg A.val h
      rw [map_sum] at he
      change (∑ i, (c i * a i ^ n).val) = (d ^ m).val at he
      simp only [t, hz, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_apply, he]
      exact inv_mul_cancel₀ (pow_ne_zero m hz)
  · funext z
    by_cases hz : d.val z = 0
    · simp [hz]
    · simp only [Pi.mul_apply, Pi.pow_apply, t, hz, ↓reduceIte, Subalgebra.coe_mul,
        Subalgebra.coe_pow, pow_succ]
      field_simp

-- Exactness from the scalar partition identity for localized coefficients.
private theorem acyclic [Nonempty ι] (d : A) (a : ι → A)
    (h : ∀ n : ℕ, ∃ m : ℕ, ∃ c : ι → A, ∑ i, c i * a i ^ n = d ^ m) (n : ℕ) :
    ExactAt (M.patches d a) n := by
  classical
  apply exactAt_of_contracts _ (M.patches_mono d a)
  intro z
  choose L hL using M.clear d a z
  let N := Finset.univ.sup (fun i ↦ Finset.univ.sup (L i))
  obtain ⟨m, c, hc⟩ := h N
  obtain ⟨t, ht, ht'⟩ := weights d a N m c hc
  let T i : E →ₗ[k] E := (t i) • (LinearMap.id : E →ₗ[k] E)
  refine ⟨T, fun x ↦ ?_, fun i u ↦ ?_⟩
  · change (∑ i, t i • x) = x
    rw [← Finset.sum_smul, ht, one_smul]
  · let b := denominator a (Set.range u)
    let y := insert i z.val u
    have hle : L i u ≤ N := (Finset.le_sup (f := L i) (Finset.mem_univ u)).trans
      (Finset.le_sup (f := fun i ↦ Finset.univ.sup (L i)) (Finset.mem_univ i))
    have hm := M.pow_more (d * b * a i) y hle (hL i u)
    refine ⟨N + (m + 1), ?_⟩
    change ((d.val * b.val) ^ (N + (m + 1))) • (t i • y) ∈ M.space
    have he : (d.val * b.val) ^ (N + (m + 1)) * t i =
        (b.val ^ (m + 1) * d.val * (c i).val) * (d.val * b.val * (a i).val) ^ N := by
      rw [pow_add, mul_pow _ _ (m + 1), mul_pow _ _ N]
      calc
        _ = (d.val ^ (m + 1) * t i) * (b.val ^ (m + 1) * (d.val * b.val) ^ N) := by ring
        _ = _ := by rw [ht' i]; ring
    rw [←mul_smul, he, mul_smul]
    exact M.closed (b ^ (m + 1) * d * c i) _ hm

private theorem acyclic_of_radical [Nonempty ι] (d : A) (a : ι → A)
    (h : d ∈ (Ideal.span (Set.range a)).radical) (n : ℕ) : ExactAt (M.patches d a) n := by
  apply M.acyclic d a _ n
  intro l
  let I := Ideal.span (Set.range (fun i ↦ a i ^ l))
  have hle : Ideal.span (Set.range a) ≤ I.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨l, Ideal.subset_span (Set.mem_range_self i)⟩
  have hh := Ideal.radical_mono hle h
  rw [Ideal.radical_idem] at hh
  obtain ⟨m, hm⟩ := hh
  exact ⟨m, Ideal.mem_span_range_iff_exists_fun.mp hm⟩

private theorem denom_factor (b : ι → A) (s : Set ι) (i : ι) (hi : i ∈ s) :
    b i ∣ denominator b s := by
  classical
  exact Finset.dvd_prod_of_mem b (Set.mem_toFinset.mpr hi)

-- Comparing two principal covers on a third principal open.
private theorem compare_away [Nonempty ι] [Nonempty κ] (d : A) (a : ι → A) (b : κ → A)
    (ha : ∀ i, d * a i ∈ (Ideal.span (Set.range b)).radical)
    (hb : ∀ j, d * b j ∈ (Ideal.span (Set.range a)).radical) (n : ℕ)
    (he : ExactAt (M.patches d a) (n + 1)) : ExactAt (M.patches d b) (n + 1) := by
  classical
  let C := fun s ↦ M.patches (d * denominator a s) b
  have e (t : Set κ) : (fun s ↦ C s t) = M.patches (d * denominator b t) a := by
    funext s; simp only [C, patches, mul_right_comm d (denominator a s)]
  have hm (t : Set κ) : Monotone (fun s ↦ C s t) := by rw [e]; exact M.patches_mono _ _
  have h' (s : Set ι) : Monotone (C s) := M.patches_mono _ _
  have h0 {J : Type} [Fintype J] (p : J → A) : denominator p ∅ = 1 := by simp [denominator]
  have h₁ : C ∅ = M.patches d b := by simp [C, h0]
  have h₂ : (fun s ↦ C s ∅) = M.patches d a := by rw [e]; simp [h0]
  rw [← h₁]
  apply compare C hm h' n _ _ (h₂.symm ▸ he)
  · intro i j t
    apply M.acyclic_of_radical
    obtain ⟨u, hu⟩ := denom_factor a (Set.range t) _ (Set.mem_range_self 0)
    rw [hu, ←mul_assoc]; exact Ideal.mul_mem_right _ _ (ha _)
  · intro j i t
    rw [e]; apply M.acyclic_of_radical
    obtain ⟨u, hu⟩ := denom_factor b (Set.range t) _ (Set.mem_range_self 0)
    rw [hu, ←mul_assoc]; exact Ideal.mul_mem_right _ _ (hb _)

omit [Fintype ι] in
private theorem scale_alt {n : ℕ} {z : Tuple ι E n} (h : Alt n z) (b : Z → k) :
    Alt n (b • z) := alt_map h (fun _ ↦ b • (LinearMap.id : E →ₗ[k] E))

omit [Fintype ι] in
private theorem scale_diff {n : ℕ} (z : Tuple ι E n) (b : Z → k) :
    del n (b • z) = b • del n z := natural (b • (LinearMap.id : E →ₗ[k] E)).toAddMonoidHom n z

private theorem scale_mem {n : ℕ} (a : ι → A) (d : A) (b : A) (z : Tuple ι E n)
    (h : z ∈ sections ι (M.patches d a) n) : b.val • z ∈ sections ι (M.patches d a) n := by
  refine ⟨scale_alt h.1 _, fun t ↦ ?_⟩
  obtain ⟨l, hl⟩ := h.2 t
  refine ⟨l, ?_⟩
  rw [Pi.smul_apply, smul_comm]
  exact M.closed b _ hl

private def annihilator (a : ι → A) {n : ℕ} (z : Tuple ι E (n + 1)) : Ideal A where
  carrier := {b | ∃ y ∈ sections ι (M.patches 1 a) n, del n y = b.val • z}
  zero_mem' := ⟨0, zero_mem _, by
    change delta k n (0 : Tuple ι E n) = (0 : Z → k) • z
    rw [map_zero, zero_smul]⟩
  add_mem' := by
    rintro b c ⟨y, hy, h⟩ ⟨w, hw, h'⟩
    exact ⟨y + w, add_mem hy hw, by rw [del_add, h, h', Subalgebra.coe_add, add_smul]⟩
  smul_mem' := by
    rintro b c ⟨y, hy, h⟩
    exact ⟨_, M.scale_mem a 1 b y hy,
      by rw [scale_diff, h, smul_eq_mul, Subalgebra.coe_mul, mul_smul]⟩

private theorem clear_solution (a : ι → A) (d : A) (n : ℕ) (z : Tuple ι E (n + 1))
    (hz : z ∈ sections ι (M.patches 1 a) (n + 1)) (hd : del (n + 1) z = 0)
    (he : ExactAt (M.patches d a) n) : d ∈ (M.annihilator a z).radical := by
  classical
  have hsub (s : Set ι) : M.patches 1 a s ≤ M.patches d a s := by
    apply M.mono; rw [one_mul]; exact dvd_mul_left _ _
  obtain ⟨y, hy, hy'⟩ := he z ⟨hz.1, fun t ↦ hsub _ (hz.2 t)⟩ hd
  choose N hN using fun t ↦ M.mem_away.mp (hy.2 t)
  let l := Finset.univ.sup N
  refine ⟨l, d.val ^ l • y, ⟨scale_alt hy.1 _, fun t ↦ ?_⟩, by rw [scale_diff, hy']; rfl⟩
  have h := M.pow_more _ _ (show N t ≤ l from Finset.le_sup (f := N) (Finset.mem_univ t)) (hN t)
  refine ⟨l, ?_⟩
  rw [one_mul, Pi.smul_apply, smul_comm, ←mul_smul, ←mul_pow]
  exact h

-- Vanishing above `r` under the local radical comparison with `r + 1` functions.
private theorem local_bound [Nonempty ι] (a : ι → A) (r : ℕ)
    (h : ∀ I : Ideal A, I.IsMaximal → ∃ d ∉ I, ∃ b : Fin (r + 1) → A,
      (∀ i, d * a i ∈ (Ideal.span (Set.range b)).radical) ∧
      (∀ j, d * b j ∈ (Ideal.span (Set.range a)).radical))
    (n : ℕ) (hn : r < n) : ExactAt (M.patches 1 a) n := by
  obtain _ | n := n
  · omega
  intro z hz hd
  have hu : (1 : A) ∈ M.annihilator a z := by
    by_contra hn'
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal (M.annihilator a z)
      (by intro he; apply hn'; rw [he]; exact Submodule.mem_top)
    obtain ⟨d, hd', b, ha, hb⟩ := h I hI
    have hsmall : ExactAt (M.patches d b) (n + 1) := by
      intro x hx _
      have h0 := hx.1.too_long (by rw [Fintype.card_fin]; omega)
      exact ⟨0, zero_mem _, h0.symm ▸ (show del (n + 1) (0 : Tuple (Fin (r + 1)) E (n + 1)) = 0
        from map_zero (delta k _))⟩
    obtain ⟨l, hl⟩ := M.clear_solution a d (n + 1) z hz hd (M.compare_away d b a hb ha n hsmall)
    exact hd' (hI.isPrime.mem_of_pow_mem l (hle hl))
  obtain ⟨y, hy, he⟩ := hu
  exact ⟨y, hy, he.trans (one_smul (Z → k) _)⟩

end Coefficients
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k Z E F : Type u} [Field k] [AddCommGroup E] [Module k E] [Module (Z → k) E]
  [IsScalarTower k (Z → k) E] [AddCommGroup F] [Module k F] {ι : Type} [Fintype ι]
  {A : Subalgebra k (Z → k)}

-- Equivariant projection onto an invariant subspace for finitely many idempotent scalar functions.
omit [Fintype ι] in
private theorem equivariant [Finite ι] (U : Submodule k E) (p : ι → Z → k)
    (hp : ∀ i, p i * p i = p i) (hu : ∀ i, ∀ x ∈ U, p i • x ∈ U) :
    ∃ l : E →ₗ[k] E, (∀ x, l x ∈ U) ∧ (∀ x ∈ U, l x = x) ∧
      ∀ i x, l (p i • x) = p i • l x := by
  classical
  let := Fintype.ofFinite ι
  have step (s : Finset ι) : ∃ l : E →ₗ[k] E, (∀ x, l x ∈ U) ∧ (∀ x ∈ U, l x = x) ∧
      ∀ i ∈ s, ∀ x, l (p i • x) = p i • l x := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨l, hl⟩ := (LinearMap.id : U →ₗ[k] U).exists_extend
      refine ⟨U.subtype ∘ₗ l, fun x ↦ (l x).property, fun x hx ↦ ?_, by simp⟩
      exact congrArg Subtype.val (LinearMap.congr_fun hl ⟨x, hx⟩)
    | @insert i s _ ih =>
      obtain ⟨l, hl, hf, hc⟩ := ih
      let P := p i • (LinearMap.id : E →ₗ[k] E)
      let L := P ∘ₗ l ∘ₗ P + (LinearMap.id - P) ∘ₗ l ∘ₗ (LinearMap.id - P)
      have he (x : E) : L x = p i • l (p i • x) +
          (l (x - p i • x) - p i • l (x - p i • x)) := rfl
      refine ⟨L, fun x ↦ ?_, fun x hx ↦ ?_, fun j hj x ↦ ?_⟩
      · rw [he]
        exact add_mem (hu i _ (hl _)) (sub_mem (hl _) (hu i _ (hl _)))
      · rw [he, hf _ (hu i _ hx), hf _ (sub_mem hx (hu i _ hx)), smul_sub, ←mul_smul, hp]
        abel
      · rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [he, he, ←mul_smul, hp, sub_self, map_zero, smul_zero, sub_self, add_zero, smul_add,
            smul_sub, ←mul_smul, hp, ←mul_smul, hp, sub_self, add_zero]
        · rw [he, he, smul_comm (p i) (p j), ← smul_sub, hc j hj, hc j hj, smul_add, smul_sub,
            smul_comm (p i) (p j), smul_comm (p i) (p j)]
  obtain ⟨l, hl, hf, hc⟩ := step Finset.univ
  exact ⟨l, hl, hf, fun i ↦ hc i (Finset.mem_univ i)⟩

-- A system of coefficient spaces that is cut out inside a larger ambient vector space by
-- restricting to the indicated principal opens.
private structure Realization (C : Set ι → Submodule k F) (a : ι → A) (M : Coefficients A E) where
  f : F →ₗ[k] E
  inj : Function.Injective f
  inside : M.space ≤ f.range
  inverses : ∀ s, ∀ x ∈ f.range, ((denominator a s).val)⁻¹ • x ∈ f.range
  scalars : ∀ s, ∀ x ∈ f.range, (denominator a s).val • x ∈ f.range
  localize : ∀ s, s.Nonempty → ∀ x, x ∈ C s ↔ f x ∈ M.away (denominator a s)

namespace Realization

variable {C : Set ι → Submodule k F} {a : ι → A} {M : Coefficients A E}
    (P : Realization C a M)

private theorem retract : ∃ l : E →ₗ[k] F, (∀ x, l (P.f x) = x) ∧
    ∀ s, s.Nonempty → ∀ y ∈ M.away (denominator a s), l y ∈ C s := by
  classical
  let b (s : Set ι) := (denominator a s).val
  let p (s : Set ι) := (b s)⁻¹ * b s
  have hp (s : Set ι) : p s * p s = p s := by
    funext z; simp only [p, Pi.mul_apply, Pi.inv_apply]
    by_cases h : b s z = 0 <;> simp [h]
  have hu (s : Set ι) (x : E) (hx : x ∈ P.f.range) : p s • x ∈ P.f.range := by
    unfold p; rw [mul_smul]; exact P.inverses s _ (P.scalars s _ hx)
  obtain ⟨l, hl, hf, hc⟩ := equivariant P.f.range p hp hu
  let e := LinearEquiv.ofInjective P.f P.inj
  let L := e.symm.toLinearMap ∘ₗ l.codRestrict _ hl
  have he (x : E) : P.f (L x) = l x := congrArg Subtype.val (e.apply_symm_apply ⟨l x, hl x⟩)
  refine ⟨L, fun x ↦ P.inj ((he _).trans (hf _ ⟨x, rfl⟩)), fun s hs y hy ↦ ?_⟩
  rw [P.localize _ hs, he]
  obtain ⟨m, hm⟩ := M.mem_away.mp hy
  have hm' := M.pow_more _ _ (Nat.le_succ m) hm
  change b s ^ (m + 1) • y ∈ M.space at hm'
  have hall (u : E) (hu : u ∈ P.f.range) (n : ℕ) : (b s)⁻¹ ^ n • u ∈ P.f.range := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ', mul_smul]; exact P.inverses s _ ih
  have him := hall _ (P.inside hm') (m + 1)
  have ep (n : ℕ) : p s ^ (n + 1) = p s := by
    induction n with
    | zero => rw [pow_one]
    | succ n ih => rw [pow_succ, ih, hp]
  rw [←mul_smul, ← mul_pow, show ((b s)⁻¹ * b s) ^ (m + 1) = p s from ep m] at him
  have hfixed : p s • l y = p s • y := (hc s y).symm.trans (hf _ him)
  have hb : b s * p s = b s := by
    funext z; simp only [p, Pi.mul_apply, Pi.inv_apply, ← mul_assoc]; exact mul_inv_mul_cancel _
  have heq : b s • l y = b s • y := by
    have h := congrArg (b s • ·) hfixed
    rwa [←mul_smul, ←mul_smul, hb] at h
  refine M.mem_away.mpr ⟨m + 1, ?_⟩
  change b s ^ (m + 1) • l y ∈ M.space
  rw [pow_succ, mul_smul, heq, ←mul_smul, ←pow_succ]; exact hm'

include P in
-- Transfer of exactness in positive length along an injective realization compatible with
-- localizations and the specified projectors.
private theorem descend (n : ℕ) (hn : 0 < n) (h : ExactAt (M.patches 1 a) n) : ExactAt C n := by
  obtain ⟨l, hl, hc⟩ := P.retract
  intro z hz hd
  have hm : P.f ∘ z ∈ sections ι (M.patches 1 a) (n + 1) := by
    refine ⟨alt_map hz.1 (fun _ ↦ P.f), fun t ↦ ?_⟩
    unfold Coefficients.patches
    rw [one_mul]; exact (P.localize _ (Set.range_nonempty _) _).mp (hz.2 t)
  obtain ⟨w, hw, he⟩ := h _ hm ((natural P.f.toAddMonoidHom _ _).trans (by
    rw [hd]; exact funext fun _ ↦ map_zero _))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨l ∘ w, ⟨alt_map hw.1 (fun _ ↦ l), fun t ↦ ?_⟩, ?_⟩
  · apply hc _ (Set.range_nonempty _)
    simpa only [Coefficients.patches, one_mul] using hw.2 t
  · exact (natural l.toAddMonoidHom _ _).trans (by rw [he]; exact funext fun _ ↦ hl _)

end Realization
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k Z : Type u} [Field k] {r n : ℕ} {ι : Type}
open MvPolynomial

-- The space of arbitrary points of the fibres with a fixed choice of ambient frame.
public abbrev Total (k Z : Type u) (r : ℕ) := Z × (Fin r → k)

-- A single polynomial in the fibre variables with arbitrary base functions as coefficients.
public abbrev Family (k Z : Type u) [Field k] (r : ℕ) := MvPolynomial (Fin r) (Z → k)

-- Evaluate the family at every point.
@[expose]
public def evaluate (k Z : Type u) [Field k] (r : ℕ) : Family k Z r →ₐ[k] (Total k Z r → k) where
  toFun p x := eval₂Hom (Pi.evalRingHom _ x.1) x.2 p
  map_one' := funext fun _ ↦ map_one _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  commutes' c := by
    funext x
    change eval₂Hom _ _ (algebraMap k (Family k Z r) c) = _
    rw [IsScalarTower.algebraMap_apply k (Z → k) (Family k Z r), MvPolynomial.algebraMap_eq,
      eval₂Hom_C]; rfl

-- Evaluation on all fibres is injective over an infinite field.
public theorem evaluate_injective [Infinite k] : Function.Injective (evaluate k Z r) := by
  intro p q h; exact Change.ext_points (fun z v ↦ congrFun h (z, v))

-- Base coefficients evaluated on the total space.
public theorem evaluate_C (z : Z → k) : evaluate k Z r (C z) = fun x ↦ z x.1 := by
  funext x; exact eval₂Hom_C _ _ _

-- The subspace of alternating arrays with polynomial entries before evaluation.
private def arrays (k Z : Type u) [Field k] (r n : ℕ) :
    Submodule k (Tuple (Fin r) (Family k Z r) n) :=
  sections (Fin r) (fun _ ↦ ⊤) n

-- Multiplication of an alternating tuple by a polynomial.
private theorem alt_mul {x : Tuple (Fin r) (Family k Z r) n} (h : Alt n x) (p : Family k Z r) :
    Alt n (p • x) := alt_map h (fun _ ↦ LinearMap.mulLeft k p)

-- Evaluation map on the alternating tuple space.
private def eval_array (k Z : Type u) [Field k] (r n : ℕ) :
    arrays k Z r n →ₗ[k] Tuple (Fin r) (Total k Z r → k) n where
  toFun f i := evaluate k Z r (f.val i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c x := funext fun i ↦ map_smul (evaluate k Z r) c (x.val i)

-- Detection of equality of polynomial tuples by evaluation over an infinite field.
private theorem eval_array_injective [Infinite k] : Function.Injective (eval_array k Z r n) := by
  intro x y h; exact Subtype.ext (funext fun i ↦ evaluate_injective (congrFun h i))

-- Scalar multiplication of polynomial tuples passes through evaluation.
private theorem eval_array_smul (p : Family k Z r) (x : arrays k Z r n) :
    evaluate k Z r p • eval_array k Z r n x = eval_array k Z r n
      ⟨p • x.val, alt_mul x.property.1 p, fun _ ↦ trivial⟩ := by
  funext i; exact (map_mul (evaluate k Z r) p (x.val i)).symm

-- Exactness with coefficients in a subspace containing those of every nonempty index set gives
-- exactness in the ambient space.
private theorem restrict_exact {F : Type u} [AddCommGroup F] [Module k F] (U : Submodule k F)
    (D : Set ι → Submodule k F) (h : ∀ s, s.Nonempty → D s ≤ U) (n : ℕ)
    (he : ExactAt (fun s ↦ (D s).comap U.subtype) n) : ExactAt D n := by
  intro z hz hd
  obtain ⟨w, hw, hw'⟩ := lift_sections (fun s ↦ (D s).comap U.subtype) U.subtype z hz.1
    (fun t ↦ ⟨⟨_, h _ (Set.range_nonempty _) (hz.2 t)⟩, hz.2 t, rfl⟩)
  have hzero : del (n + 1) w = 0 := by
    have ht := natural U.subtype.toAddMonoidHom (n + 1) w
    rw [show U.subtype.toAddMonoidHom ∘ w = z from funext hw', hd] at ht
    exact funext fun t ↦ Subtype.ext (congrFun ht.symm t)
  obtain ⟨y, hy, hy'⟩ := he _ hw hzero
  refine ⟨U.subtype ∘ y, ⟨alt_map hy.1 (fun _ ↦ U.subtype), fun t ↦ hy.2 t⟩, ?_⟩
  exact (natural U.subtype.toAddMonoidHom n y).trans (by rw [hy']; exact funext hw')

namespace Change

variable {R : Type u} [CommRing R] [Algebra k R]

-- Multiplication by any regular function in the chart preserves its form system.
private theorem forms_mul (P : Change k (Fin r) R (Z → k)) {p : Family k Z r} (hp : p ∈ P.f.range)
    {x : Tuple (Fin r) (Family k Z r) n} (hx : x ∈ P.forms n) : p • x ∈ P.forms n := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨f, hf, rfl⟩ := P.mem_forms.mp hx
  exact P.mem_forms.mpr ⟨q • f, alt_map hf (fun _ ↦ LinearMap.mulLeft k q), P.pull_mul n q f⟩

end Change
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k R S T Z : Type u} [Field k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T] {r n : ℕ}
open MvPolynomial

namespace Change

-- Coefficient extension, without changing fibre coordinates.
private def extendBase (g : R →ₐ[k] S) (r : ℕ) : Change k (Fin r) R S where
  base := g
  f := mapAlgHom g
  constants a := map_C _ _
  J i j := if i = j then 1 else 0
  chain i p := by
    rw [mapAlgHom_apply, pderiv_map]
    simp [ite_smul, mapAlgHom_apply]

-- Coefficient extension acts entry by entry.
private theorem extend_pull (g : R →ₐ[k] S) (n : ℕ) (f : Tuple (Fin r) (MvPolynomial (Fin r) R) n) :
    (extendBase g r).pull n f = (mapAlgHom g) ∘ f := by
  induction n with
  | zero => funext a; exact congrArg (mapAlgHom g ∘ f) (Subsingleton.elim _ _)
  | succ n ih =>
    funext t
    have ht : (Fin.cons (t 0) (Fin.tail t) : Fin (n + 1) → Fin r) = t := by
      funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]
    rw [pull]; simp_rw [ih]
    simp only [extendBase, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Function.comp_apply, insert, ht]

-- Clearing a coefficient denominator clears a polynomial denominator too.
private theorem clear_polynomial (g : R →ₐ[k] S) (d : R)
    (h : ∀ s : S, ∃ m : ℕ, ∀ n ≥ m, (g d) ^ n * s ∈ g.range) (p : MvPolynomial (Fin r) S) :
    ∃ m : ℕ, ∀ n ≥ m, C (g d ^ n) * p ∈ (mapAlgHom g).range := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨m, hm⟩ := h a
    refine ⟨m, fun n hn ↦ ?_⟩
    obtain ⟨c, hc⟩ := hm n hn
    refine ⟨C c, ?_⟩
    change map g.toRingHom (C c) = C (g d ^ n) * (C a : MvPolynomial (Fin r) S)
    rw [map_C, ← map_mul]; exact congrArg C hc
  | add p q hp hq =>
    obtain ⟨l, hl⟩ := hp
    obtain ⟨m, hm⟩ := hq
    refine ⟨max l m, fun n hn ↦ ?_⟩
    rw [mul_add]; exact add_mem (hl n (le_trans (le_max_left _ _) hn))
      (hm n (le_trans (le_max_right _ _) hn))
  | mul_X p i hp =>
    obtain ⟨m, hm⟩ := hp
    refine ⟨m, fun n hn ↦ ?_⟩
    rw [← mul_assoc]
    exact mul_mem (hm n hn) (show X i ∈ (mapAlgHom g).range from ⟨X i, map_X _ _⟩)

-- Clearing a coefficient denominator clears all components of a polynomial form.
private theorem clear_form (g : R →ₐ[k] S) (d : R)
    (h : ∀ s : S, ∃ m : ℕ, ∀ n ≥ m, (g d) ^ n * s ∈ g.range)
    (f : Tuple (Fin r) (MvPolynomial (Fin r) S) n) (hf : Alt n f) :
    ∃ m : ℕ, ∀ l ≥ m, (C (g d ^ l) : MvPolynomial (Fin r) S) • f ∈ (extendBase g r).forms n := by
  classical
  choose N hN using fun i ↦ clear_polynomial g d h (f i)
  refine ⟨Finset.univ.sup N, fun l hl ↦ ?_⟩
  let F := (C (g d ^ l) : MvPolynomial (Fin r) S) • f
  have hF : Alt n F := alt_map hf (fun _ ↦ LinearMap.mulLeft k (C (g d ^ l)))
  have hex (i) : ∃ x ∈ (⊤ : Submodule k (MvPolynomial (Fin r) R)),
    (mapAlgHom g).toLinearMap x = F i := by
    obtain ⟨x, hx⟩ := hN i l (le_trans (Finset.le_sup (f := N) (Finset.mem_univ i)) hl)
    exact ⟨x, by trivial, hx⟩
  obtain ⟨y, hy, he⟩ := lift_sections (fun _ ↦ ⊤) _ F hF hex
  exact (extendBase g r).mem_forms.mpr ⟨y, hy.1, (extend_pull g n y).trans (funext he)⟩

-- Clearing denominators after multiplying a polynomial form by a chart function.
private theorem clear_image (P : Change k (Fin r) R T) (Q : Change k (Fin r) S T)
    (g : R →ₐ[k] S) (d : R) (he : (extendBase g r).thenMap Q = P)
    (h : ∀ s : S, ∃ m : ℕ, ∀ n ≥ m, (g d) ^ n * s ∈ g.range)
    {x : Tuple (Fin r) (MvPolynomial (Fin r) T) n} (hx : x ∈ Q.forms n) :
    ∃ m : ℕ, ∀ l ≥ m, (C (P.base d ^ l) : MvPolynomial (Fin r) T) • x ∈ P.forms n := by
  subst P
  obtain ⟨f, hf, rfl⟩ := Q.mem_forms.mp hx
  obtain ⟨m, hm⟩ := clear_form g d h f hf
  refine ⟨m, fun l hl ↦ ?_⟩
  obtain ⟨u, hu, hu'⟩ := (extendBase g r).mem_forms.mp (hm l hl)
  apply (Change.mem_forms _).mpr
  refine ⟨u, hu, ?_⟩
  rw [pull_comp, hu', Q.pull_mul, Q.constants, map_pow]; rfl

end Change

namespace Axes

variable {A : Subalgebra k (Z → k)}

-- Keeping the same affine frame upon extension of the base ring.
private theorem extend_chart (F : Axes k Z r) {R S : Subalgebra k (Z → k)} (h : R ≤ S) :
    (Change.extendBase (Subalgebra.inclusion h) r).thenMap (F.chart S) = F.chart R := by
  apply Change.ext
  apply AlgHom.ext
  intro p
  change aeval (R := Z → k) _ (map S.val.toRingHom (map (Subalgebra.inclusion h).toRingHom p)) =
    aeval (R := Z → k) _ (map R.val.toRingHom p)
  rw [MvPolynomial.map_map]; rfl

-- Clearing extra denominators for forms in a fixed affine frame.
private theorem clear_form (F : Axes k Z r) (a b : A)
    {x : Tuple (Fin r) (Family k Z r) n} (hx : x ∈ (F.chart (fraction A (a * b))).forms n) :
    ∃ m : ℕ, ∀ l ≥ m, (C (b.val ^ l) : Family k Z r) • x ∈ (F.chart (fraction A a)).forms n := by
  let g := Subalgebra.inclusion (refine_fraction a b)
  let d : fraction A a := ⟨b.val, 0, b.val, b.property, fun _ _ ↦ by rw [pow_zero, one_mul]⟩
  refine Change.clear_image _ _ g d (F.extend_chart (refine_fraction a b)) ?_ hx
  intro s
  obtain ⟨m, hm⟩ := extend_fraction a b s.val s.property
  exact ⟨m, fun l hl ↦ ⟨⟨_, hm l hl⟩, rfl⟩⟩

end Axes
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k Z : Type u} [Field k] [Infinite k] {r n : ℕ} {ι : Type} [Fintype ι]
  {A : Subalgebra k (Z → k)}
open MvPolynomial

namespace Axes

-- An affine coordinate family with an affine left inverse at every base point.
@[expose]
public def LeftFrame (F : Axes k Z r) : Prop :=
  ∃ G : Axes k Z r, ∀ z v, G.atPoint z (F.atPoint z v) = v

private def full (F : Axes k Z r) : Change k (Fin r) (Z → k) (Z → k) :=
  Change.affine (AlgHom.id _ _) F.b F.J

private theorem full_forms [CharZero k] (F : Axes k Z r) (h : F.LeftFrame)
    (x : Tuple (Fin r) (Family k Z r) n) (hx : Alt n x) : x ∈ F.full.forms n := by
  obtain ⟨G, hG⟩ := h
  have he : G.full.thenMap F.full = Change.identity k (Fin r) (Z → k) := by
    apply Change.ext; apply AlgHom.ext
    intro p; apply Change.ext_points
    intro z v
    change eval₂Hom _ _ ((Change.affine (AlgHom.id k (Z → k)) F.b F.J).f
      ((Change.affine (AlgHom.id k (Z → k)) G.b G.J).f p)) = eval₂Hom (Pi.evalRingHom _ z) v p
    rw [Change.eval_affine, Change.eval_affine]
    change eval₂Hom (Pi.evalRingHom _ z) (G.atPoint z (F.atPoint z v)) p = _
    rw [hG]
  refine F.full.mem_forms.mpr ⟨_, G.full.alternating hx, ?_⟩
  rw [← Change.pull_comp, he, Change.pull_id]

omit [Infinite k] in
private theorem inclusion_full (F : Axes k Z r) (S : Subalgebra k (Z → k)) :
    (Change.extendBase S.val r).thenMap F.full = F.chart S := by
  apply Change.ext; apply AlgHom.ext
  intro p
  let w := fun j ↦ (C (F.b j) + ∑ i, C (F.J i j) * X i : Family k Z r)
  change aeval (R := Z → k) w (map (AlgHom.id k (Z → k)).toRingHom (map S.val.toRingHom p)) =
    aeval (R := Z → k) w (map S.val.toRingHom p)
  rw [MvPolynomial.map_map]; rfl

private theorem vanish_form [CharZero k] (F : Axes k Z r) (hf : F.LeftFrame) (a : A)
    (x : Tuple (Fin r) (Family k Z r) n) (hx : Alt n x)
    (e : Z → k) (he : ∀ z, a.val z ≠ 0 → e z = 0) (hid : e * e = e) :
    (C e : Family k Z r) • x ∈ (F.chart (fraction A a)).forms n := by
  let R := fraction A a
  have hev (q : Z → k) : e * q ∈ R := by
    apply restrict_eq a _ (R.zero_mem : (0 : Z → k) ∈ fraction A a)
    intro z hz; simp [he z hz]
  let e' : R := ⟨e, by simpa using hev 1⟩
  have ep (m : ℕ) : e ^ (m + 1) = e := by
    induction m with
    | zero => rw [pow_one]
    | succ m ih => rw [pow_succ, ih, hid]
  have hq (q : Z → k) : ∃ l : ℕ, ∀ m ≥ l, R.val e' ^ m * q ∈ R.val.range := by
    refine ⟨1, fun m hm ↦ ?_⟩
    obtain _|m := m
    · omega
    rw [Subalgebra.range_val]; change e ^ (m + 1) * q ∈ R
    rw [ep]; exact hev q
  obtain ⟨l, hl⟩ := Change.clear_image _ _ R.val e' (F.inclusion_full R) hq (F.full_forms hf x hx)
  have he' := hl (l + 1) (Nat.le_succ _)
  change (C (e ^ (l + 1)) : Family k Z r) • x ∈ (F.chart R).forms n at he'
  rw [ep] at he'; exact he'

-- Saturation of chart forms on an alternating tuple under the frame and denominator hypotheses, in
-- characteristic zero.
public theorem saturated [CharZero k] (F : Axes k Z r) (hf : F.LeftFrame) (a : A)
    (x : Tuple (Fin r) (Family k Z r) n) (hx : Alt n x) (m : ℕ)
    (h : (C (a.val ^ m) : Family k Z r) • x ∈ (F.chart (fraction A a)).forms n) :
    x ∈ (F.chart (fraction A a)).forms n := by
  let b := (a.val ^ m)⁻¹
  let e := 1 - b * a.val ^ m
  have he (z : Z) (hz : a.val z ≠ 0) : e z = 0 := by simp [e, b, hz]
  have hid : e * e = e := by
    ext z; simp only [e, b, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
    by_cases h : a.val z ^ m = 0 <;> simp [h]
  have hb : b ∈ fraction A a := ⟨m, 1, one_mem _, fun z hz ↦ by simp [b, hz]⟩
  have hmem : C b ∈ (F.chart (fraction A a)).f.range :=
    ⟨C (⟨b, hb⟩ : fraction A a), (F.chart _).constants _⟩
  have ht := add_mem (F.vanish_form hf a x hx e he hid) ((F.chart _).forms_mul hmem h)
  rw [←mul_smul, ←add_smul, ←map_mul, ←map_add, show e + b * a.val ^ m = 1 from sub_add_cancel _ _,
    map_one, one_smul] at ht
  exact ht

end Axes

-- Restriction of fractions when the extra factor divides the original denominator.
omit [Infinite k] in
private theorem redundant (b d : A) (h : d ∣ b) : fraction A (b * d) ≤ fraction A b := by
  obtain ⟨u, hu⟩ := h
  rintro z ⟨n, t, ht, he⟩
  refine ⟨n + n, _, mul_mem (A.pow_mem u.property n) ht, fun x hx ↦ ?_⟩
  have he' := congrFun (congrArg Subtype.val hu) x
  change b.val x = d.val x * u.val x at he'
  have hd : d.val x ≠ 0 := left_ne_zero_of_mul (he' ▸ hx : d.val x * u.val x ≠ 0)
  have hz := he x (mul_ne_zero hx hd)
  change (b.val x * d.val x) ^ n * z x = t x at hz
  change b.val x ^ (n + n) * z x = u.val x ^ n * t x
  rw [← hz, he', pow_add, mul_pow, mul_pow]; ring

-- Pairwise compatible affine frames on the nonempty intersections of a finite family of principal
-- opens.
public structure Trivializations (a : ι → A) (r : ℕ) where
  F : Set ι → Axes k Z r
  left : ∀ s, s.Nonempty → (F s).LeftFrame
  right : ∀ s, s.Nonempty → (F s).Invertible
  compatible : ∀ s t : Set ι, s.Nonempty → t.Nonempty →
    Axes.Over (fraction A (denominator a t * denominator a s)) (F s) (F t)

namespace Trivializations

variable {a : ι → A} (P : Trivializations a r)

-- Sections over an intersection of the principal opens of the base.
@[expose]
public def base (a : ι → A) (s : Set ι) := fraction A (denominator a s)

-- The relative polynomial forms in the common ambient frame.
@[expose]
public def regular (n : ℕ) (s : Set ι) := ((P.F s).chart (base a s)).forms n

private theorem change_on (s t : Set ι) (hs : s.Nonempty) (ht : t.Nonempty) :
    ∃ L : Change k (Fin r) (base a s) (fraction A (denominator a t * denominator a s)),
      L.thenMap ((P.F t).chart (fraction A (denominator a t * denominator a s))) =
        (P.F s).chart (base a s) := by
  apply Axes.transition _ (P.compatible s t hs ht)
  rw [mul_comm]; exact refine_fraction _ _

-- Extension of a form to another nonempty chart after clearing denominators, in characteristic
-- zero.
private theorem clear [CharZero k] (s t : Set ι) (hs : s.Nonempty) (ht : t.Nonempty)
    {x : Tuple (Fin r) (Family k Z r) n} (hx : x ∈ P.regular n s) :
    ∃ m : ℕ, ∀ l ≥ m, (C ((denominator a s).val ^ l) : Family k Z r) • x ∈ P.regular n t := by
  obtain ⟨L, hL⟩ := P.change_on s t hs ht
  exact (P.F t).clear_form _ _ (Change.forms_le _ _ L hL _ hx)

-- Adding indices multiplies the denominator by a further factor.
omit [Infinite k] in
public theorem divides {s t : Set ι} (h : s ⊆ t) : denominator a s ∣ denominator a t := by
  classical
  unfold denominator; exact Finset.prod_dvd_prod_of_subset _ _ _ (by simpa using h)

-- The affine bundle supplied by the compatible frames on the nonempty intersections, over an
-- infinite field.
private def bundle : AffineBundle (base a) r := by
  apply coordinateBundle _ _ P.F P.right
  · intro s t hs hst
    obtain ⟨L, hb, hj, hL⟩ := P.compatible s t hs (hs.mono hst)
    have hl := redundant (denominator a t) _ (divides (a := a) hst)
    exact ⟨L, fun i ↦ hl (hb i), fun i j ↦ hl (hj i j), hL⟩
  · intro s t hst
    obtain ⟨u, hu⟩ := divides (a := a) hst
    unfold base; rw [hu]; exact refine_fraction _ _

-- A form on one nonempty intersection extends to all of them after multiplication by a power of its
-- denominator, in characteristic zero.
public theorem global_clear [CharZero k] (s : Set ι) (hs : s.Nonempty)
    {x : Tuple (Fin r) (Family k Z r) n} (hx : x ∈ P.regular n s) :
    ∃ m : ℕ, ∀ t, t.Nonempty →
      (C ((denominator a s).val ^ m) : Family k Z r) • x ∈ P.regular n t := by
  classical
  choose N hN using fun t : {t : Set ι // t.Nonempty} ↦ P.clear s t.val hs t.property hx
  exact ⟨Finset.univ.sup N, fun t ht ↦ hN ⟨t, ht⟩ _ (Finset.le_sup (f := N) (Finset.mem_univ _))⟩

end Trivializations
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover.Trivializations

universe u
variable {k Z : Type u} [Field k] {r n : ℕ} {ι : Type} [Fintype ι]
  {A : Subalgebra k (Z → k)} {a : ι → A} (P : Trivializations a r)
open MvPolynomial

-- Fibre polynomials regular on every chart.
@[expose]
public def functions : Subalgebra k (Family k Z r) where
  carrier := {p | ∀ s, s.Nonempty → p ∈ ((P.F s).chart (base a s)).f.range}
  algebraMap_mem' _ := fun _ _ ↦ Subalgebra.algebraMap_mem _ _
  add_mem' := fun hx hy s hs ↦ add_mem (hx s hs) (hy s hs)
  mul_mem' := fun hx hy s hs ↦ mul_mem (hx s hs) (hy s hs)

-- The algebra of regular functions on the total space, as functions on points.
@[expose]
public def totalRing : Subalgebra k (Total k Z r → k) := P.functions.map (evaluate k Z r)

-- A base function pulled up to the total space.
@[expose]
public def lift (b : A) : P.totalRing := by
  have h : (C b.val : Family k Z r) ∈ P.functions := by
    intro s hs
    have hb : b.val ∈ base a s := ⟨0, _, b.property, fun _ _ ↦ by rw [pow_zero, one_mul]⟩
    exact ⟨C (⟨_, hb⟩ : base a s), ((P.F s).chart (base a s)).constants _⟩
  exact ⟨_, C b.val, h, rfl⟩

-- The pullback of the chosen cover.
@[expose]
public def up (i : ι) : P.totalRing := P.lift (a i)

private theorem up_den (s : Set ι) : (denominator P.up s).val =
    evaluate k Z r (C (denominator a s).val) := by
  classical
  unfold denominator
  change P.totalRing.val (∏ i ∈ s.toFinset, P.up i) =
    evaluate k Z r (C (A.val (∏ i ∈ s.toFinset, a i)))
  rw [map_prod, map_prod, map_prod, map_prod]; rfl

-- Global regular forms in a fixed degree, inside the alternating array space.
private def globalForms (n : ℕ) : Submodule k (arrays k Z r n) where
  carrier := {x | ∀ s, s.Nonempty → x.val ∈ P.regular n s}
  zero_mem' _ _ := zero_mem _
  add_mem' hx hy s hs := add_mem (hx s hs) (hy s hs)
  smul_mem' _ _ hx s hs := (P.regular n s).smul_mem _ (hx s hs)

-- The module of global forms evaluated on all fibres.
private def coefficients (n : ℕ) :
    Coefficients P.totalRing (Tuple (Fin r) (Total k Z r → k) n) where
  space := (P.globalForms n).map (eval_array k Z r n)
  closed := by
    rintro ⟨_, p, hp, rfl⟩ _ ⟨x, hx, rfl⟩
    change evaluate k Z r p • eval_array k Z r n x ∈ _
    rw [eval_array_smul]
    exact ⟨⟨p • x.val, alt_mul x.property.1 p, fun _ ↦ trivial⟩,
      fun s hs ↦ Change.forms_mul _ (hp s hs) (hx s hs), rfl⟩

variable [CharZero k] [Infinite k]

omit [CharZero k] in
private theorem chart_eq (s : Set ι) (hs : s.Nonempty) :
    P.bundle.forms n s = P.regular n s := by
  rw [AffineBundle.forms, ite_eq_left hs]; rfl

private theorem localization (s : Set ι) (hs : s.Nonempty) (x : arrays k Z r n) :
    x.val ∈ P.regular n s ↔
      eval_array k Z r n x ∈ (P.coefficients n).away (denominator P.up s) := by
  rw [Coefficients.mem_away, P.up_den]
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := P.global_clear s hs hx
    refine ⟨m, ?_⟩
    rw [← map_pow, ← map_pow, eval_array_smul]
    let p := (C ((denominator a s).val ^ m) : Family k Z r)
    exact ⟨⟨p • x.val, alt_mul x.property.1 p, fun _ ↦ trivial⟩, hm, rfl⟩
  · rintro ⟨m, hm⟩
    rw [← map_pow, ← map_pow, eval_array_smul] at hm
    obtain ⟨y, hy, he⟩ := hm
    obtain rfl := eval_array_injective he
    exact (P.F s).saturated (P.left s hs) _ _ x.property.1 m (hy s hs)

private def realization (n : ℕ) : Realization (F := ↥(arrays k Z r n))
    (fun s ↦ (P.bundle.forms n s).comap (arrays k Z r n).subtype) P.up (P.coefficients n) where
  f := eval_array k Z r n
  inj := eval_array_injective
  inside := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  inverses := by
    rintro s _ ⟨x, rfl⟩
    have h : (denominator P.up s).val⁻¹ = evaluate k Z r (C (denominator a s).val⁻¹) := by
      rw [P.up_den, evaluate_C, evaluate_C]; rfl
    rw [h, eval_array_smul]; exact ⟨_, rfl⟩
  scalars := by
    rintro s _ ⟨x, rfl⟩
    rw [P.up_den, eval_array_smul]; exact ⟨_, rfl⟩
  localize := by
    intro s hs x
    rw [P.chart_eq s hs]; exact P.localization _ hs x

-- Local radical comparison of the lifted cover with `r + 1` functions at each maximal ideal.
@[expose]
public def Short : Prop := ∀ I : Ideal P.totalRing, I.IsMaximal → ∃ d ∉ I, ∃ b : Fin (r + 1)
    → P.totalRing,
    (∀ i, d * P.up i ∈ (Ideal.span (Set.range b)).radical) ∧
      (∀ j, d * b j ∈ (Ideal.span (Set.range P.up)).radical)

-- Exactness in degrees above `2r` on the specified principal cover in characteristic zero under
-- the local radical condition `Short`.
private theorem vanishing [Nonempty ι] (h : P.Short) (m : ℕ) (hm : 2 * r < m) :
    ExactAt (principals a) m := by
  apply P.bundle.shift _ m hm
  intro i j hj
  apply restrict_exact (arrays k Z r i) _ _ j
  · exact (P.realization i).descend j (by omega) ((P.coefficients i).local_bound P.up r h j hj)
  · intro s hs
    rw [P.chart_eq _ hs]
    intro x hx
    obtain ⟨f, hf, rfl⟩ := (Change.mem_forms _).mp hx
    exact ⟨Change.alternating _ hf, fun _ ↦ trivial⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover.Trivializations

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover
open scoped ENat
universe u
variable {k E : Type u} [Field k] [AddCommGroup E] [Module k E]
  (Y : Set (Submodule k E)) (M D : Submodule k E)
  [Module.Finite k M] [Module.Finite k D]

-- Coordinate algebra of the cone of maximal minors on the given locus.
public abbrev Plucker := coneRing (minors (quotientFamily Y M D))

-- The homogeneous coordinates on the cone of maximal minors.
public abbrev coordinates := axis (minors (quotientFamily Y M D))

-- A principal cover of the punctured cone, with a rank-`r` affine bundle whose total space
-- admits the local covers by `r + 1` functions.
@[expose]
public def ShortBundle (r : ℕ) : Prop :=
  ∃ (m : ℕ) (a : Fin (m + 1) → Plucker Y M D),
    (∀ φ : Plucker Y M D →ₐ[k] k, (∃ i, φ (a i) ≠ 0) ↔ ∃ j, φ (coordinates Y M D j) ≠ 0) ∧
    ∃ P : Trivializations a r, P.Short

-- The graph-chart dimension bound `2r` from `ShortBundle` for finite-dimensional `D ≤ M` over an
-- algebraically closed field of characteristic zero.
public theorem short_dimension [IsAlgClosed k] [CharZero k] (hD : D ≤ M) (n r : ℕ)
    (h : Large Y M D n) (hb : ShortBundle Y M D r) : n ≤ 2 * r := by
  obtain ⟨m, a, ha, P, hP⟩ := hb
  have : Nonempty (Fin (finrank k D) → Fin (finrank k M)) :=
    ⟨Fin.castLE (Submodule.finrank_mono hD)⟩
  have : Algebra.FiniteType k (Plucker Y M D) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  apply chart_bound Y M D hD n (2 * r) h
  intro j hj
  obtain _ | j := j
  · omega
  exact compare_principal a (coordinates Y M D) ha j (P.vanishing hP _ hj)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
