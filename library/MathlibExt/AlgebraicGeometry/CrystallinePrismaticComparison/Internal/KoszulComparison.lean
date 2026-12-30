/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.TotalComplex
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.WittProjection
public import MathlibExt.RingTheory.Kaehler.DeRham
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.RingHom.Etale

/-!
# The Koszul complex of commuting endomorphisms

Let `∂ s`, for `s` in a finite set `S`, be commuting endomorphisms of a vector space `N` over a
field `F`. Their Koszul complex is `N ⊗ Λ`, where `Λ` is the exterior algebra of `S → F`, with the
differential `∑ s, ∂ s ⊗ (e s ∧ ·)`. For a commuting family on a larger space with one additional
surjective endomorphism, the inclusion of its kernel, equipped with the restricted family, induces a
quasi-isomorphism of Koszul complexes (`Koszul.qi_option`).
-/

@[expose] public noncomputable section

open TensorProduct Finset

namespace MathlibExt.CrystallineComparison.Internal

namespace Koszul

variable (F : Type) [Field F]

/-- The exterior algebra of the function space `S → F`. -/
abbrev Lam (S : Type) : Type := ExteriorAlgebra F (S → F)

section Exterior

variable {S : Type} [DecidableEq S]

/-- The images of the standard coordinate vectors in the exterior algebra. -/
def e (s : S) : Lam F S := ExteriorAlgebra.ι F (Pi.single s 1)

private theorem e_mul_self (s : S) : e F s * e F s = 0 := ExteriorAlgebra.ι_sq_zero _

private theorem e_mul_comm (s t : S) : e F s * e F t = -(e F t * e F s) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

omit [DecidableEq S] in
/-- The graded pieces of the exterior algebra, indexed by integers. -/
def deg (S : Type) (k : ℤ) : Submodule F (Lam F S) :=
  if 0 ≤ k then ⋀[F]^k.toNat (S → F) else ⊥

omit [DecidableEq S] in
/-- Over a field `F`, the piece of `Lam F S` in natural degree `n` is the `n`-th exterior power of
`S → F`. -/
theorem deg_natCast (n : ℕ) : deg F S n = ⋀[F]^n (S → F) := by
  rw [deg, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

omit [DecidableEq S] in
/-- The pieces of `Lam F S` in negative degrees vanish. -/
theorem deg_neg {k : ℤ} (hk : k < 0) : deg F S k = ⊥ := ite_eq_right (not_le.mpr hk)

omit [DecidableEq S] in
private theorem ι_mul_mem (v : S → F) {k : ℤ} {x : Lam F S} (hx : x ∈ deg F S k) :
    ExteriorAlgebra.ι F v * x ∈ deg F S (k + 1) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have h : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h, deg_natCast]
    rw [deg_natCast] at hx
    change _ ∈ LinearMap.range (ExteriorAlgebra.ι F) ^ (n + 1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul ⟨v, rfl⟩ hx
  · rw [deg_neg F (not_le.mp hk), Submodule.mem_bot] at hx
    rw [hx, mul_zero]
    exact zero_mem _

omit [DecidableEq S] in
/-- Functoriality of the graded pieces. -/
theorem map_mem {S' : Type} (g : (S → F) →ₗ[F] (S' → F)) {k : ℤ} {x : Lam F S}
    (hx : x ∈ deg F S k) : ExteriorAlgebra.map g x ∈ deg F S' k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [deg_natCast] at hx ⊢
    have h : (⋀[F]^n (S → F)).map (ExteriorAlgebra.map g).toLinearMap ≤ ⋀[F]^n (S' → F) := by
      change Submodule.map _ (LinearMap.range (ExteriorAlgebra.ι F) ^ n) ≤
        LinearMap.range (ExteriorAlgebra.ι F) ^ n
      rw [Submodule.map_pow]
      refine pow_le_pow_left' ?_ n
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨g v, (ExteriorAlgebra.map_apply_ι g v).symm⟩
    exact h ⟨x, hx, rfl⟩
  · rw [deg_neg F (not_le.mp hk), Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _

end Exterior

section Complex

variable {F} {S : Type} [Fintype S] [DecidableEq S] {N : Type} [AddCommGroup N] [Module F N]
  (δ : S → N →ₗ[F] N) (hδ : ∀ s t, δ s ∘ₗ δ t = δ t ∘ₗ δ s)

/-- The Koszul differential. -/
def dd : N ⊗[F] Lam F S →ₗ[F] N ⊗[F] Lam F S :=
  ∑ s, TensorProduct.map (δ s) (LinearMap.mulLeft F (e F s))

/-- For a finite family of endomorphisms, the Koszul differential on a pure tensor sums the actions
on the first factor tensored with left multiplication by the corresponding coordinate generators. -/
theorem dd_tmul (n : N) (x : Lam F S) : dd δ (n ⊗ₜ x) = ∑ s, δ s n ⊗ₜ[F] (e F s * x) := by
  rw [dd, LinearMap.sum_apply]
  exact sum_congr rfl fun s _ => by rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply]

include hδ in
/-- For a finite family of commuting endomorphisms of a vector space, the Koszul differential
squares to zero. -/
theorem dd_dd (x : N ⊗[F] Lam F S) : dd δ (dd δ x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul n x =>
    rw [dd_tmul, map_sum]
    simp only [dd_tmul]
    rw [← sum_product']
    refine sum_involution (fun u _ => (u.2, u.1)) (fun u _ => ?_) (fun u _ hu h => hu ?_)
      (fun _ _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩) fun _ _ => rfl
    · have h1 : δ u.2 (δ u.1 n) = δ u.1 (δ u.2 n) := LinearMap.congr_fun (hδ _ _) n
      dsimp only
      rw [h1, ← tmul_add, ← mul_assoc, ← mul_assoc, ← add_mul, e_mul_comm F u.2 u.1,
        neg_add_cancel, zero_mul, tmul_zero]
    · have h1 : u.2 = u.1 := congrArg Prod.fst h
      rw [h1, ← mul_assoc, e_mul_self, zero_mul, tmul_zero]

/-- Homogeneous elements of the Koszul complex. -/
def H (F N S : Type) [Field F] [AddCommGroup N] [Module F N] (k : ℤ) :
    AddSubgroup (N ⊗[F] Lam F S) :=
  AddSubgroup.closure {x | ∃ n, ∃ y ∈ deg F S k, x = n ⊗ₜ y}

omit [Fintype S] [DecidableEq S] in
/-- A pure tensor with exterior factor of degree `k` belongs to the homogeneous subgroup of degree
`k`. -/
theorem tmul_mem_H (n : N) {k : ℤ} {y : Lam F S} (hy : y ∈ deg F S k) :
    n ⊗ₜ[F] y ∈ H F N S k := AddSubgroup.subset_closure ⟨n, y, hy, rfl⟩

omit [Fintype S] [DecidableEq S] in
/-- If the second factor sends degree `k` into degree `k'`, the tensor product map sends homogeneous
elements of degree `k` into degree `k'`. -/
theorem map_mem_H {N' S' : Type} [AddCommGroup N'] [Module F N'] (f : N →ₗ[F] N')
    (g : Lam F S →ₗ[F] Lam F S') {k k' : ℤ} (hg : ∀ y ∈ deg F S k, g y ∈ deg F S' k')
    {x : N ⊗[F] Lam F S} (hx : x ∈ H F N S k) : TensorProduct.map f g x ∈ H F N' S' k' := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, y, hy, rfl⟩ := hx
    rw [TensorProduct.map_tmul]
    exact tmul_mem_H _ (hg y hy)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- For a finite family of endomorphisms, the Koszul differential raises homogeneous degree by
one. -/
theorem dd_mem_H {k : ℤ} {x : N ⊗[F] Lam F S} (hx : x ∈ H F N S k) :
    dd δ x ∈ H F N S (k + 1) := by
  rw [dd, LinearMap.sum_apply]
  exact sum_mem fun s _ => map_mem_H _ _ (fun y hy => ι_mul_mem F _ hy) hx

/-- **The Koszul complex.** -/
def cplx : Gdg.{0} where
  M := N ⊗[F] Lam F S
  d := (dd δ).toAddMonoidHom
  H := H F N S
  d_mem _ _ hx := dd_mem_H δ hx
  d_d := dd_dd δ hδ

end Complex

/-! ### Functoriality -/

section Functoriality

variable {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S'] (θ : S → S')

/-- The map of free modules induced by a map of index sets. -/
def push (F : Type) [Field F] (θ : S → S') : (S → F) →ₗ[F] (S' → F) where
  toFun v s' := ∑ s with θ s = s', v s
  map_add' v w := by funext s'; simp [sum_add_distrib]
  map_smul' r v := by funext s'; simp [mul_sum]

omit [DecidableEq S] [DecidableEq S'] [Fintype S'] in
private theorem push_apply [DecidableEq S'] (v : S → F) (s' : S') :
    push F θ v s' = ∑ s with θ s = s', v s := rfl

/-- The map of exterior algebras induced by a map of index sets. -/
def lamMap (F : Type) [Field F] (θ : S → S') : Lam F S →ₐ[F] Lam F S' :=
  ExteriorAlgebra.map (push F θ)

omit [Fintype S'] in
/-- For a map `θ` from a finite index set, the induced exterior algebra map takes the coordinate
generator at `s` to the one at `θ s`. -/
theorem lamMap_e (s : S) : lamMap F θ (e F s) = e F (θ s) := by
  rw [lamMap, e, ExteriorAlgebra.map_apply_ι, e]
  congr 1
  funext s'
  rw [push_apply]
  by_cases h : θ s = s'
  · rw [sum_eq_single_of_mem s (mem_filter.mpr ⟨mem_univ s, h⟩) fun t _ ht =>
      Pi.single_eq_of_ne ht _, Pi.single_eq_same, ← h, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (Ne.symm h), sum_eq_zero fun t ht => ?_]
    have h1 : t ≠ s := fun h2 => h (h2 ▸ (mem_filter.mp ht).2)
    exact Pi.single_eq_of_ne h1 _

variable {F} {N N' : Type} [AddCommGroup N] [Module F N] [AddCommGroup N'] [Module F N']
  (δ : S → N →ₗ[F] N) (hδ : ∀ s t, δ s ∘ₗ δ t = δ t ∘ₗ δ s)
  (δ' : S' → N' →ₗ[F] N') (hδ' : ∀ s t, δ' s ∘ₗ δ' t = δ' t ∘ₗ δ' s)
  (f : N →ₗ[F] N') (hf : ∀ n s', δ' s' (f n) = ∑ s with θ s = s', f (δ s n))

/-- Functoriality of the Koszul complex. -/
def mapHom : Gdg.Hom (cplx δ hδ) (cplx δ' hδ') where
  f := (TensorProduct.map f (lamMap F θ).toLinearMap).toAddMonoidHom
  f_mem _ _ hx := map_mem_H _ _ (fun _ hy => map_mem F _ hy) hx
  f_d x := by
    refine LinearMap.congr_fun (TensorProduct.ext'
      (g := TensorProduct.map f (lamMap F θ).toLinearMap ∘ₗ dd δ)
      (h := dd δ' ∘ₗ TensorProduct.map f (lamMap F θ).toLinearMap) (fun n y => ?_)) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dd_tmul, map_sum, TensorProduct.map_tmul,
      dd_tmul]
    simp only [hf, sum_tmul, TensorProduct.map_tmul]
    rw [← sum_fiberwise univ θ]
    refine sum_congr rfl fun s' _ => sum_congr rfl fun s hs => ?_
    change _ ⊗ₜ lamMap F θ (e F s * y) = _ ⊗ₜ (e F s' * lamMap F θ y)
    rw [map_mul, lamMap_e, (mem_filter.mp hs).2]

end Functoriality

/-! ### Adding one endomorphism -/

section Option

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Extension by zero. -/
private def ext0 (F S : Type) [Field F] : (S → F) →ₗ[F] (Option S → F) where
  toFun v s := s.elim 0 v
  map_add' v w := by funext s; cases s <;> simp
  map_smul' r v := by funext s; cases s <;> simp

/-- Restriction. -/
private def res0 (F S : Type) [Field F] : (Option S → F) →ₗ[F] (S → F) where
  toFun v s := v (some s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of exterior algebras. -/
private def inc : Lam F S →ₐ[F] Lam F (Option S) := ExteriorAlgebra.map (ext0 F S)

/-- The retraction of exterior algebras. -/
private def ret : Lam F (Option S) →ₐ[F] Lam F S := ExteriorAlgebra.map (res0 F S)

omit [Fintype S] [DecidableEq S] in
private theorem ret_inc (x : Lam F S) : ret F (inc F x) = x := by
  have h : (ret F).comp (inc F) = AlgHom.id F (Lam F S) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    change ret F (inc F (ExteriorAlgebra.ι F v)) = ExteriorAlgebra.ι F v
    rw [inc, ExteriorAlgebra.map_apply_ι, ret, ExteriorAlgebra.map_apply_ι]
    rfl
  exact AlgHom.congr_fun h x

omit [Fintype S] in
private theorem inc_e (s : S) : inc F (e F s) = e F (some s) := by
  rw [inc, e, ExteriorAlgebra.map_apply_ι, e]
  congr 1
  funext t
  cases t with
  | none => simp [ext0]
  | some t =>
    by_cases h : t = s
    · subst h; simp [ext0]
    · change Pi.single (M := fun _ => F) s 1 t = _
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (Option.some_injective _ h')]

/-- Contraction with the coordinate `none`. -/
private def ctr (F S : Type) [Field F] : Lam F (Option S) →ₗ[F] Lam F (Option S) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm F (Option S → F))) (LinearMap.proj none)

omit [Fintype S] [DecidableEq S] in
private theorem ctr_ι_mul (v : Option S → F) (x : Lam F (Option S)) :
    ctr F S (ExteriorAlgebra.ι F v * x) = v none • x - ExteriorAlgebra.ι F v * ctr F S x :=
  CliffordAlgebra.contractLeft_ι_mul _ _ _

omit [Fintype S] [DecidableEq S] in
private theorem ctr_algebraMap (r : F) : ctr F S (algebraMap F _ r) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap _ _ _

omit [Fintype S] in
private theorem ctr_e_none_mul (x : Lam F (Option S)) :
    ctr F S (e F none * x) = x - e F none * ctr F S x := by
  rw [e, ctr_ι_mul, Pi.single_eq_same, one_smul]

omit [Fintype S] in
private theorem ctr_e_some_mul (s : S) (x : Lam F (Option S)) :
    ctr F S (e F (some s) * x) = -(e F (some s) * ctr F S x) := by
  rw [e, ctr_ι_mul, Pi.single_eq_of_ne (Option.some_ne_none s).symm, zero_smul, zero_sub]

omit [Fintype S] [DecidableEq S] in
/-- Left induction on the exterior algebra. -/
private theorem lam_induction {T : Type} {motive : Lam F T → Prop} (x : Lam F T)
    (algebraMap : ∀ r, motive (algebraMap F _ r))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (ι_mul : ∀ v x, motive x → motive (ExteriorAlgebra.ι F v * x)) : motive x :=
  CliffordAlgebra.left_induction (Q := (0 : QuadraticForm F (T → F))) algebraMap add
    (fun x v hx => ι_mul v x hx) x

omit [Fintype S] in
/-- The decomposition of the exterior algebra along the vector `none`. -/
private theorem decomp (x : Lam F (Option S)) : inc F (ret F x) + e F none * ctr F S x = x := by
  induction x using lam_induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, ctr_algebraMap, mul_zero, add_zero]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, mul_add]
    nth_rewrite 3 [← hx]
    nth_rewrite 3 [← hy]
    abel
  | ι_mul v x hx =>
    have h1 : ExteriorAlgebra.ι F v =
        inc F (ret F (ExteriorAlgebra.ι F v)) + v none • e F none := by
      rw [ret, ExteriorAlgebra.map_apply_ι, inc, ExteriorAlgebra.map_apply_ι, e, ← map_smul,
        ← map_add]
      congr 1
      funext t
      cases t with
      | none => simp [ext0]
      | some t => simp [ext0, res0]
    have h2 : e F none * ExteriorAlgebra.ι F v = -(ExteriorAlgebra.ι F v * e F none) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    have h3 : inc F (ret F (ExteriorAlgebra.ι F v)) =
        ExteriorAlgebra.ι F v - v none • e F none := by
      rw [eq_sub_iff_add_eq, ← h1]
    rw [ctr_ι_mul, map_mul, map_mul, h3, mul_sub, mul_smul_comm, ← mul_assoc, h2]
    nth_rewrite 4 [← hx]
    rw [sub_mul, mul_add, smul_mul_assoc]
    have h4 : inc F (ret F x) = x - e F none * ctr F S x := by rw [eq_sub_iff_add_eq, hx]
    have h5 : e F none * inc F (ret F x) = e F none * x := by
      rw [h4, mul_sub, ← mul_assoc, e_mul_self, zero_mul, sub_zero]
    rw [h5, neg_mul, mul_assoc]
    abel

omit [Fintype S] [DecidableEq S] in
private theorem ctr_mem {k : ℤ} {x : Lam F (Option S)} (hx : x ∈ deg F (Option S) k) :
    ctr F S x ∈ deg F (Option S) (k - 1) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [deg_natCast] at hx
    induction n generalizing x with
    | zero =>
      change x ∈ LinearMap.range (ExteriorAlgebra.ι F) ^ 0 at hx
      rw [pow_zero, Submodule.mem_one] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [ctr_algebraMap]
      exact zero_mem _
    | succ n ih =>
      change x ∈ LinearMap.range (ExteriorAlgebra.ι F) ^ (n + 1) at hx
      rw [pow_succ'] at hx
      have h1 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
      rw [h1]
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem v hv y hy =>
        obtain ⟨v, rfl⟩ := hv
        rw [ctr_ι_mul]
        refine sub_mem (Submodule.smul_mem _ _ (by rw [deg_natCast]; exact hy)) ?_
        have h2 := ι_mul_mem F v (ih hy (Int.natCast_nonneg n))
        rwa [sub_add_cancel] at h2
      | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy
  · rw [deg_neg F (not_le.mp hk), Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _

variable {F} {N N' : Type} [AddCommGroup N] [Module F N] [AddCommGroup N'] [Module F N']
  (δ : S → N →ₗ[F] N) (hδ : ∀ s t, δ s ∘ₗ δ t = δ t ∘ₗ δ s)
  (δ' : Option S → N' →ₗ[F] N') (hδ' : ∀ s t, δ' s ∘ₗ δ' t = δ' t ∘ₗ δ' s)
  (ι : N →ₗ[F] N') (hι : ∀ s n, δ' (some s) (ι n) = ι (δ s n)) (hι0 : ∀ n, δ' none (ι n) = 0)

/-- The map of Koszul complexes induced by an intertwining linear map `ι : N →ₗ[F] N'` whose image
is killed by the additional endomorphism. -/
private def optionHom : Gdg.Hom (cplx δ hδ) (cplx δ' hδ') where
  f := (TensorProduct.map ι (inc F).toLinearMap).toAddMonoidHom
  f_mem _ _ hx := map_mem_H _ _ (fun _ hy => map_mem F _ hy) hx
  f_d x := by
    refine LinearMap.congr_fun (TensorProduct.ext'
      (g := TensorProduct.map ι (inc F).toLinearMap ∘ₗ dd δ)
      (h := dd δ' ∘ₗ TensorProduct.map ι (inc F).toLinearMap) (fun n y => ?_)) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dd_tmul, map_sum, TensorProduct.map_tmul,
      dd_tmul, Fintype.sum_option, hι0, zero_tmul, zero_add]
    refine sum_congr rfl fun s _ => ?_
    rw [TensorProduct.map_tmul, hι]
    change _ ⊗ₜ inc F (e F s * y) = _ ⊗ₜ (e F (some s) * inc F y)
    rw [map_mul, inc_e]

/-- **Adding an endomorphism.** For finite commuting families, an injective intertwining map
identifying the source with the kernel of the additional surjective endomorphism induces a
quasi-isomorphism of Koszul complexes. -/
private theorem qi_option (hinj : Function.Injective ι)
    (hker : ∀ n', δ' none n' = 0 → ∃ n, ι n = n') (hsurj : Function.Surjective (δ' none)) :
    (optionHom δ hδ δ' hδ' ι hι hι0).QI := by
  obtain ⟨J, hJ⟩ := (δ' none).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hJ' (n' : N') : δ' none (J n') = n' := LinearMap.congr_fun hJ n'
  obtain ⟨P, hP⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hP' (n : N) : P (ι n) = n := LinearMap.congr_fun hP n
  let D' := TensorProduct.map (δ' none) (LinearMap.id (R := F) (M := Lam F (Option S)))
  let i' := TensorProduct.map (LinearMap.id (R := F) (M := N')) (ctr F S)
  let J' := TensorProduct.map J (LinearMap.id (R := F) (M := Lam F (Option S)))
  let f := TensorProduct.map ι (inc F (S := S)).toLinearMap
  let g := TensorProduct.map P (ret F (S := S)).toLinearMap
  have cartan (x : N' ⊗[F] Lam F (Option S)) : i' (dd δ' x) + dd δ' (i' x) = D' x := by
    refine LinearMap.congr_fun (TensorProduct.ext'
      (g := i' ∘ₗ dd δ' + dd δ' ∘ₗ i') (h := D') (fun n y => ?_)) x
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, dd_tmul, map_sum]
    simp only [i', D', TensorProduct.map_tmul, LinearMap.id_apply]
    rw [dd_tmul, ← sum_add_distrib, Fintype.sum_option, ctr_e_none_mul, ← tmul_add, sub_add_cancel,
      sum_eq_zero fun s _ => ?_, add_zero]
    rw [ctr_e_some_mul, ← tmul_add, neg_add_cancel, tmul_zero]
  have hiJ (x : N' ⊗[F] Lam F (Option S)) : i' (J' x) = J' (i' x) :=
    LinearMap.congr_fun (TensorProduct.ext' (g := i' ∘ₗ J') (h := J' ∘ₗ i') (fun n y => rfl)) x
  have hii (x : N' ⊗[F] Lam F (Option S)) : i' (i' x) = 0 := by
    refine LinearMap.congr_fun (TensorProduct.ext' (g := i' ∘ₗ i') (h := 0) (fun n y => ?_)) x
    change n ⊗ₜ ctr F S (ctr F S y) = 0
    have h : ctr F S (ctr F S y) = 0 := CliffordAlgebra.contractLeft_contractLeft _ _
    rw [h, tmul_zero]
  have hDJ (x : N' ⊗[F] Lam F (Option S)) : D' (J' x) = x := by
    refine LinearMap.congr_fun (TensorProduct.ext'
      (g := D' ∘ₗ J') (h := LinearMap.id) (fun n y => ?_)) x
    change δ' none (J n) ⊗ₜ y = n ⊗ₜ y
    rw [hJ']
  have hgf (x : N ⊗[F] Lam F S) : g (f x) = x := by
    refine LinearMap.congr_fun (TensorProduct.ext'
      (g := g ∘ₗ f) (h := LinearMap.id) (fun n y => ?_)) x
    change P (ι n) ⊗ₜ ret F (inc F y) = n ⊗ₜ y
    rw [hP', ret_inc]
  have hif (x : N ⊗[F] Lam F S) : i' (f x) = 0 := by
    refine LinearMap.congr_fun (TensorProduct.ext' (g := i' ∘ₗ f) (h := 0) (fun n y => ?_)) x
    change ι n ⊗ₜ ctr F S (inc F y) = 0
    have h := decomp F (inc F y)
    rw [ret_inc] at h
    have h1 : e F none * ctr F S (inc F y) = 0 := by
      rw [← add_right_inj (inc F y), h, add_zero]
    have h2 := ctr_e_none_mul F (ctr F S (inc F y))
    rw [h1, map_zero] at h2
    have h3 : ctr F S (ctr F S (inc F y)) = 0 := CliffordAlgebra.contractLeft_contractLeft _ _
    rw [h3, mul_zero, sub_zero] at h2
    rw [← h2, tmul_zero]
  have hfg (x : N' ⊗[F] Lam F (Option S)) (h1 : i' x = 0) (h2 : D' x = 0) : f (g x) = x := by
    let r' := TensorProduct.map (LinearMap.id (R := F) (M := N'))
      ((inc F (S := S)).toLinearMap ∘ₗ (ret F).toLinearMap)
    let m' := TensorProduct.map (LinearMap.id (R := F) (M := N'))
      (LinearMap.mulLeft F (e F (none : Option S)))
    have h3 : r' x + m' (i' x) = x := by
      refine LinearMap.congr_fun (TensorProduct.ext'
        (g := r' + m' ∘ₗ i') (h := LinearMap.id) (fun n y => ?_)) x
      change n ⊗ₜ inc F (ret F y) + n ⊗ₜ (e F none * ctr F S y) = n ⊗ₜ y
      rw [← tmul_add, decomp]
    have h4 (n : N') : ι (P (n - J (δ' none n))) = n - J (δ' none n) := by
      obtain ⟨m, hm⟩ := hker (n - J (δ' none n)) (by rw [map_sub, hJ', sub_self])
      rw [← hm, hP']
    have h5 : f (g x) = r' x + (f (g (J' (D' x))) - r' (J' (D' x))) := by
      refine LinearMap.congr_fun (TensorProduct.ext' (g := f ∘ₗ g)
        (h := r' + (f ∘ₗ g ∘ₗ J' ∘ₗ D' - r' ∘ₗ J' ∘ₗ D')) (fun n y => ?_)) x
      change ι (P n) ⊗ₜ inc F (ret F y) = n ⊗ₜ inc F (ret F y) +
        (ι (P (J (δ' none n))) ⊗ₜ inc F (ret F y) - J (δ' none n) ⊗ₜ inc F (ret F y))
      rw [← sub_tmul, ← add_tmul]
      congr 1
      have h6 := h4 n
      rw [map_sub, map_sub] at h6
      rw [sub_eq_iff_eq_add.mp h6]
      abel
    rw [h5, h2, map_zero, map_zero, map_zero, map_zero, sub_zero, add_zero]
    rwa [h1, map_zero, add_zero] at h3
  suffices main : ∀ (k : ℤ) (u : N ⊗[F] Lam F S), u ∈ H F N S (k + 1) →
      ∀ v : N' ⊗[F] Lam F (Option S), v ∈ H F N' (Option S) k → dd δ u = 0 → f u = dd δ' v →
      ∃ x ∈ H F N S k, ∃ y ∈ H F N' (Option S) (k - 1), dd δ x = u ∧ f x = v + dd δ' y from main
  intro k u _ v hv _ huv'
  let y : N' ⊗[F] Lam F (Option S) := -J' (i' v)
  have hyH : y ∈ H F N' (Option S) (k - 1) :=
    neg_mem (map_mem_H _ _ (fun _ h => h) (map_mem_H _ _ (fun _ h => ctr_mem F h) hv))
  have hiy : i' y = 0 := by rw [map_neg, hiJ, hii, map_zero, neg_zero]
  let v' := v + dd δ' y
  have hv'H : v' ∈ H F N' (Option S) k := by
    have h := dd_mem_H δ' hyH
    rw [sub_add_cancel] at h
    exact add_mem hv h
  have hiv' : i' v' = 0 := by
    have h := cartan y
    have h1 : D' y = -i' v := (map_neg D' _).trans (congrArg Neg.neg (hDJ _))
    rw [hiy, map_zero, add_zero, h1] at h
    rw [map_add, h, add_neg_cancel]
  have hdv' : dd δ' v' = f u := by rw [map_add, dd_dd δ' hδ', add_zero, huv']
  have hDv' : D' v' = 0 := by
    have h := cartan v'
    rw [hdv', hif, hiv', map_zero, add_zero] at h
    exact h.symm
  have hfx : f (g v') = v' := hfg v' hiv' hDv'
  refine ⟨g v', map_mem_H _ _ (fun _ h => map_mem F _ h) hv'H, y, hyH, ?_, hfx⟩
  have h1 : f (dd δ (g v')) = f u := by
    have h2 : f (dd δ (g v')) = dd δ' (f (g v')) := (optionHom δ hδ δ' hδ' ι hι hι0).f_d (g v')
    rw [h2, hfx, hdv']
  have h2 := congrArg g h1
  rwa [hgf, hgf] at h2

end Option

end Koszul

end MathlibExt.CrystallineComparison.Internal

end

/-!
## The Koszul complex of a framed point and the de Rham complex

Let `p` be prime, `R` a reduced `F_p`-algebra and `z` a family with finite index set and decidable
equality. For a universal framed point with vanishing defect, the projection modulo `p` and
`e s ↦ d (z s)` define a map from the Koszul complex of the reduced derivations to the de Rham
complex of `R`. If `z` contains étale coordinates, there exists such a point for which this map is a
quasi-isomorphism (`Framed.of_coordinates`).
-/

@[expose] public noncomputable section

open Finset TensorProduct

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing Koszul

variable {p : ℕ} [hp : Fact p.Prime]

/-- The reduction modulo `p` is an algebra over the prime field. -/
instance barAlgebra (A : FrobRing p) : Algebra (ZMod p) (Bar p A) :=
  (ZMod.castHom (ringChar.dvd (natCast_bar (p := p) (A := A))) (Bar p A)).toAlgebra

/-- The graded pieces of the de Rham complex, indexed by integers. -/
def drDeg (K R : Type) [CommRing K] [CommRing R] [Algebra K R] (k : ℤ) :
    AddSubgroup (ExteriorAlgebra R Ω[R⁄K]) :=
  if 0 ≤ k then (⋀[R]^k.toNat Ω[R⁄K]).toAddSubgroup else ⊥

/-- For an algebra over a commutative ring, membership in de Rham degree `n : ℕ` is membership in
the `n`-th exterior power of the Kähler differentials. -/
theorem mem_drDeg_natCast {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {n : ℕ}
    {x : ExteriorAlgebra R Ω[R⁄K]} : x ∈ drDeg K R n ↔ x ∈ ⋀[R]^n Ω[R⁄K] := by
  rw [drDeg, ite_eq_left (Int.natCast_nonneg n)]
  rfl

/-- For an algebra over a commutative ring, only zero belongs to a negative de Rham degree. -/
theorem mem_drDeg_neg {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {k : ℤ}
    (hk : k < 0) {x : ExteriorAlgebra R Ω[R⁄K]} : x ∈ drDeg K R k ↔ x = 0 := by
  rw [drDeg, ite_eq_right (not_le.mpr hk), AddSubgroup.mem_bot]

/-- The de Rham complex of an algebra, on the exterior algebra of its differentials. -/
def drC (K R : Type) [CommRing K] [CommRing R] [Algebra K R] : Gdg.{0} where
  M := ExteriorAlgebra R Ω[R⁄K]
  d := KaehlerDifferential.deRham K R
  H := drDeg K R
  d_mem k x hx := by
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have h : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h, mem_drDeg_natCast]
      exact KaehlerDifferential.deRham_mem_exteriorPower (mem_drDeg_natCast.mp hx)
    · rw [(mem_drDeg_neg (not_le.mp hk)).mp hx, map_zero]
      exact zero_mem _
  d_d := KaehlerDifferential.deRham_deRham

section Lam

variable {R : Type} [CommRing R] [Algebra (ZMod p) R] {S : Type} [Fintype S] (z : S → R)

/-- The linear map sending the basis vectors to the differentials of `z`. -/
def dzLin : (S → ZMod p) →ₗ[ZMod p] Ω[R⁄ZMod p] where
  toFun v := ∑ s, v s • KaehlerDifferential.D (ZMod p) R (z s)
  map_add' v w := by simp [add_smul, sum_add_distrib]
  map_smul' r v := by simp [smul_sum, mul_smul]

/-- The map of exterior algebras sending the basis vectors to the differentials of `z`. -/
def dzLam : Lam (ZMod p) S →ₐ[ZMod p] ExteriorAlgebra R Ω[R⁄ZMod p] :=
  ExteriorAlgebra.lift (ZMod p) ⟨((ExteriorAlgebra.ι R).restrictScalars (ZMod p)).comp (dzLin z),
    fun _ => ExteriorAlgebra.ι_sq_zero _⟩

private theorem dzLam_ι (v : S → ZMod p) :
    dzLam z (ExteriorAlgebra.ι (ZMod p) v) = ExteriorAlgebra.ι R (dzLin z v) :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

/-- For a finite family `z` in an `F_p`-algebra, `dzLam z` takes the generator at `s` to the image
of the differential of `z s`. -/
theorem dzLam_e [DecidableEq S] (s : S) :
    dzLam z (e (ZMod p) s) = ExteriorAlgebra.ι R (KaehlerDifferential.D (ZMod p) R (z s)) := by
  rw [e, dzLam_ι]
  congr 1
  change ∑ t, (Pi.single s 1 : S → ZMod p) t • _ = _
  rw [sum_eq_single_of_mem s (mem_univ s) fun t _ ht => by rw [Pi.single_eq_of_ne ht, zero_smul],
    Pi.single_eq_same, one_smul]

/-- For a finite family in an `F_p`-algebra, the image of `dzLam` consists of closed forms. -/
theorem deRham_dzLam (y : Lam (ZMod p) S) :
    KaehlerDifferential.deRham (ZMod p) R (dzLam z y) = 0 := by
  induction y using lam_induction with
  | algebraMap r =>
    have h : algebraMap (ZMod p) (ExteriorAlgebra R Ω[R⁄ZMod p]) r =
        algebraMap R _ (algebraMap (ZMod p) R r) := IsScalarTower.algebraMap_apply _ _ _ _
    rw [AlgHom.commutes, h, KaehlerDifferential.deRham_algebraMap, Derivation.map_algebraMap,
      map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | ι_mul v x hx =>
    rw [map_mul, dzLam_ι, KaehlerDifferential.deRham_mul, hx, mul_zero, add_zero]
    have h : KaehlerDifferential.deRham (ZMod p) R (ExteriorAlgebra.ι R (dzLin z v)) = 0 := by
      change KaehlerDifferential.deRham (ZMod p) R (ExteriorAlgebra.ι R (∑ s, v s • _)) = 0
      rw [map_sum, map_sum]
      refine sum_eq_zero fun s _ => ?_
      rw [← algebraMap_smul R (v s), map_smul, KaehlerDifferential.deRham_algebraMap_smul,
        KaehlerDifferential.deRham_ι_D, smul_zero]
    rw [h, zero_mul]

/-- For a finite family in an `F_p`-algebra, `dzLam` preserves homogeneous degree. -/
theorem dzLam_mem {k : ℤ} {y : Lam (ZMod p) S} (hy : y ∈ deg (ZMod p) S k) :
    dzLam z y ∈ drDeg (ZMod p) R k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [mem_drDeg_natCast]
    rw [deg_natCast] at hy
    clear hk
    induction n generalizing y with
    | zero =>
      change y ∈ LinearMap.range (ExteriorAlgebra.ι (ZMod p)) ^ 0 at hy
      rw [pow_zero, Submodule.mem_one] at hy
      obtain ⟨r, rfl⟩ := hy
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (ZMod p) R]
      change _ ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ 0
      rw [pow_zero, Submodule.mem_one]
      exact ⟨_, rfl⟩
    | succ n ih =>
      change y ∈ LinearMap.range (ExteriorAlgebra.ι (ZMod p)) ^ (n + 1) at hy
      rw [pow_succ'] at hy
      change _ ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ (n + 1)
      rw [pow_succ']
      induction hy using Submodule.mul_induction_on' with
      | mem_mul_mem v hv y hy =>
        obtain ⟨v, rfl⟩ := hv
        rw [map_mul, dzLam_ι]
        exact Submodule.mul_mem_mul ⟨_, rfl⟩ (ih hy)
      | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy
  · rw [deg_neg _ (not_le.mp hk), Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact zero_mem _

end Lam

namespace Pt.IsUniversal

variable {R : Type} [CommRing R] {S : Type} [DecidableEq S] {z : S → R} {A : FrobRing p}
  {q : Pt z A} (hq : q.IsUniversal)

/-- The derivations modulo `p`. -/
def Dbar (s : S) : Bar p A →ₗ[ZMod p] Bar p A :=
  AddMonoidHom.toZModLinearMap p (QuotientAddGroup.map (Ideal.span {(p : A)}).toAddSubgroup
    (Ideal.span {(p : A)}).toAddSubgroup (AddMonoidHom.mk'
      (fun x => hq.D x s) fun x y => hq.D_add x y s)
    fun x hx => by
      have h1 : x ∈ Ideal.span {(p : A)} := hx
      rw [Ideal.mem_span_singleton] at h1
      obtain ⟨y, rfl⟩ := h1
      change hq.D (p * y) s ∈ Ideal.span {(p : A)}
      rw [D_natCast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- The reduced derivations of a universal framed point act on residue classes by reducing the
corresponding derivatives. -/
theorem Dbar_red (s : S) (x : A) : hq.Dbar s (A.red x) = A.red (hq.D x s) := rfl

/-- The reduced derivations of a universal framed point commute. -/
theorem Dbar_comm (s t : S) : hq.Dbar s ∘ₗ hq.Dbar t = hq.Dbar t ∘ₗ hq.Dbar s := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change hq.Dbar s (hq.Dbar t (A.red x)) = hq.Dbar t (hq.Dbar s (A.red x))
  rw [Dbar_red, Dbar_red, Dbar_red, Dbar_red, D_comm]

variable [Fintype S]

/-- The Koszul complex of the derivations modulo `p`. -/
abbrev kos : Gdg.{0} := cplx (F := ZMod p) hq.Dbar hq.Dbar_comm

variable [Algebra (ZMod p) R] (hR : ∀ x : R, x ^ p = 0 → x = 0)

/-- The projection modulo `p`. -/
def projBar : Bar p A →+* R := Ideal.Quotient.lift _ (hq.proj hR) fun x hx => by
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  exact hq.proj_natCast_mul hR y

omit [DecidableEq S] [Fintype S] in
/-- For a universal framed point over a reduced `F_p`-algebra, the projection on a representative
equals `projBar` on its residue class. -/
theorem projBar_red (x : A) : hq.projBar hR (A.red x) = hq.proj hR x := rfl

/-- The map underlying the comparison with the de Rham complex. -/
def phi : Bar p A ⊗[ZMod p] Lam (ZMod p) S →ₗ[ZMod p] ExteriorAlgebra R Ω[R⁄ZMod p] :=
  TensorProduct.lift (LinearMap.mk₂' (ZMod p) (ZMod p) (fun a y => hq.projBar hR a • dzLam z y)
    (fun a b y => by rw [map_add, add_smul])
    (fun r a y => by
      have h : hq.projBar hR (r • a) = r • hq.projBar hR a := by
        exact (AddMonoidHom.toZModLinearMap p (hq.projBar hR).toAddMonoidHom).map_smul r a
      rw [h, smul_assoc])
    (fun a y w => by rw [map_add, smul_add])
    (fun r a y => by rw [map_smul, smul_comm]))

omit [DecidableEq S] in
/-- For a universal point of a finite family in a reduced `F_p`-algebra, `phi` sends a pure tensor
to `dzLam` of the second factor scaled by `projBar` of the first. -/
theorem phi_tmul (a : Bar p A) (y : Lam (ZMod p) S) :
    hq.phi hR (a ⊗ₜ y) = hq.projBar hR a • dzLam z y := rfl

/-- The Koszul-to-de Rham map for a universal framed point of a finite family in a reduced
`F_p`-algebra with vanishing defect. -/
def phiHom (h : ∀ x, hq.Defect hR x = 0) : Gdg.Hom hq.kos (drC (ZMod p) R) where
  f := (hq.phi hR).toAddMonoidHom
  f_mem k x hx := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, y, hy, rfl⟩ := hx
      change hq.projBar hR a • dzLam z y ∈ drDeg (ZMod p) R k
      have h1 := dzLam_mem z hy
      by_cases hk : 0 ≤ k
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        rw [mem_drDeg_natCast] at h1 ⊢
        exact Submodule.smul_mem _ _ h1
      · rw [mem_drDeg_neg (not_le.mp hk)] at h1 ⊢
        rw [h1, smul_zero]
    | zero => exact (map_zero (hq.phi hR)).symm ▸ zero_mem _
    | add x y _ _ hx hy => exact (map_add (hq.phi hR) x y).symm ▸ add_mem hx hy
    | neg x _ hx => exact (map_neg (hq.phi hR) x).symm ▸ neg_mem hx
  f_d x := by
    refine LinearMap.congr_fun (TensorProduct.ext' (g := hq.phi hR ∘ₗ dd hq.Dbar)
      (h := AddMonoidHom.toZModLinearMap p (KaehlerDifferential.deRham (ZMod p) R) ∘ₗ hq.phi hR)
      (fun a y => ?_)) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change hq.phi hR (dd hq.Dbar (A.red a ⊗ₜ y)) =
      KaehlerDifferential.deRham (ZMod p) R (hq.phi hR (A.red a ⊗ₜ y))
    rw [dd_tmul, map_sum, phi_tmul, projBar_red, KaehlerDifferential.deRham_smul, deRham_dzLam,
      smul_zero, add_zero]
    have h2 := sub_eq_zero.mp (h a)
    rw [h2, part, map_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [phi_tmul, Dbar_red, projBar_red, map_mul, dzLam_e, map_smul, smul_mul_assoc]

end Pt.IsUniversal

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Families containing étale coordinates

A finite family `z` in a reduced `F_p`-algebra `R` is `Framed` if it admits a universal framed point
`q` with a ring map `e : R →+* Bar p A` satisfying `e r ^ p = q.g r`, vanishing defect and a
comparison map `phiHom` that is a quasi-isomorphism. Every finite family which contains étale
coordinates is framed (`Framed.of_coordinates`).
-/

@[expose] public noncomputable section

open Finset TensorProduct

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing Koszul

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]

/-- The family `z` consists of étale coordinates of `R` over `F_p`. -/
def IsCoord {T : Type} (z : T → R) : Prop :=
  (MvPolynomial.aeval z : MvPolynomial T (ZMod p) →ₐ[ZMod p] R).toRingHom.Etale

/-- A finite family in a reduced `F_p`-algebra admitting a universal framed point with a root map
for `q.g`, vanishing defect and a quasi-isomorphism `phiHom`. -/
def Framed (hR : ∀ x : R, x ^ p = 0 → x = 0) {S : Type} [Fintype S] [DecidableEq S]
    (z : S → R) : Prop :=
  ∃ (A : FrobRing p) (q : Pt z A) (hq : q.IsUniversal) (e : R →+* Bar p A)
    (_ : ∀ r, e r ^ p = q.g r) (h : ∀ x, hq.Defect hR x = 0), (hq.phiHom hR h).QI

variable (hR : ∀ x : R, x ^ p = 0 → x = 0)

section Etale

variable {T : Type} [Fintype T] [DecidableEq T]

omit [Fintype T] [DecidableEq T] in
/-- The differentials of étale coordinates form a basis of the Kähler differentials over `F_p`. -/
private theorem exists_basis_of_etale [Algebra (MvPolynomial T (ZMod p)) R]
    [IsScalarTower (ZMod p) (MvPolynomial T (ZMod p)) R]
    [Algebra.Etale (MvPolynomial T (ZMod p)) R] (z : T → R)
    (hz : ∀ t, algebraMap (MvPolynomial T (ZMod p)) R (MvPolynomial.X t) = z t) :
    ∃ β : Module.Basis T R Ω[R⁄ZMod p], ∀ t, β t = KaehlerDifferential.D (ZMod p) R (z t) := by
  let k := MvPolynomial T (ZMod p)
  let β₀ := (KaehlerDifferential.mvPolynomialBasis (ZMod p) T).baseChange R
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale (ZMod p) k R
  refine ⟨β₀.map E, fun t => ?_⟩
  rw [Module.Basis.map_apply]
  have h1 : β₀ t = 1 ⊗ₜ KaehlerDifferential.D (ZMod p) k (MvPolynomial.X t) := by
    rw [Module.Basis.baseChange_apply]
    congr 1
    apply (KaehlerDifferential.mvPolynomialBasis (ZMod p) T).repr.injective
    rw [Module.Basis.repr_self, KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  rw [h1, ← hz t, ← LinearEquiv.eq_symm_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- **Finite systems of étale coordinates in a reduced `F_p`-algebra are framed.** -/
private theorem Framed.of_etale [Algebra (MvPolynomial T (ZMod p)) R]
    [IsScalarTower (ZMod p) (MvPolynomial T (ZMod p)) R]
    [Algebra.Etale (MvPolynomial T (ZMod p)) R] (z : T → R)
    (hz : ∀ t, algebraMap (MvPolynomial T (ZMod p)) R (MvPolynomial.X t) = z t) :
    Framed hR z := by
  obtain ⟨A, q, ε, hq, -, hqg⟩ := exists_isUniversal_of_etale z hz
  have hε (r : R) : ε.toRingHom r ^ p = q.g r := (hqg r).symm
  have hdef := hq.defect_etale hR hz ε hqg
  refine ⟨A, q, hq, ε.toRingHom, hε, hdef, ?_⟩
  obtain ⟨β, hβ⟩ := exists_basis_of_etale z hz
  have hπε (r : R) : hq.projBar hR (ε r) = r := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ε r)
    rw [← hx]
    exact hq.proj_of_root hR ε.toRingHom hε hx
  have hεπ (a : Bar p A) : ε (hq.projBar hR a) = a := by
    obtain ⟨r, rfl⟩ := ε.surjective a
    rw [hπε]
  let B := Bar p A ⊗[ZMod p] Lam (ZMod p) T
  let _ : Algebra R B := Algebra.compHom B ε.toRingHom
  have hsmul (r : R) (b : B) : r • b = (ε r ⊗ₜ[ZMod p] (1 : Lam (ZMod p) T) : B) * b := by
    change ε r • b = _
    induction b using TensorProduct.inductionOn with
    | tmul a y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => rw [smul_add, mul_add, hx, hy]
  let f : Ω[R⁄ZMod p] →ₗ[R] B := β.constr R fun t => (1 : Bar p A) ⊗ₜ[ZMod p] e (ZMod p) t
  have hf (ω : Ω[R⁄ZMod p]) :
      f ω = ∑ t, (ε (β.repr ω t) ⊗ₜ[ZMod p] e (ZMod p) t : B) := by
    rw [Module.Basis.constr_apply_fintype]
    refine sum_congr rfl fun t _ => ?_
    rw [hsmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  have hf2 (ω : Ω[R⁄ZMod p]) : f ω * f ω = 0 := by
    rw [hf, sum_mul_sum, ← sum_product']
    refine sum_involution (fun u _ => (u.2, u.1)) (fun u _ => ?_) (fun u _ hu h => hu ?_)
      (fun _ _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩) fun _ _ => rfl
    · dsimp only
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm (ε (β.repr ω u.2)), ← tmul_add, e_mul_comm (ZMod p) u.1 u.2, neg_add_cancel,
        tmul_zero]
    · have h1 : u.2 = u.1 := congrArg Prod.fst h
      rw [h1, Algebra.TensorProduct.tmul_mul_tmul, e_mul_self, tmul_zero]
  let Ψ : ExteriorAlgebra R Ω[R⁄ZMod p] →ₐ[R] B := ExteriorAlgebra.lift R ⟨f, hf2⟩
  have hΨι (ω : Ω[R⁄ZMod p]) : Ψ (ExteriorAlgebra.ι R ω) = f ω :=
    ExteriorAlgebra.lift_ι_apply _ _ _ _
  have hι (v : T → ZMod p) :
      ExteriorAlgebra.ι (ZMod p) v = ∑ t, v t • e (ZMod p) t := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [e, ← map_smul]
    congr 1
    funext u
    by_cases h : u = t
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hΨ (y : Lam (ZMod p) T) : Ψ (dzLam z y) = (1 : Bar p A) ⊗ₜ[ZMod p] y := by
    induction y using lam_induction with
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (ZMod p) R, AlgHom.commutes]
      rw [Algebra.algebraMap_eq_smul_one, hsmul, mul_one,
        Algebra.algebraMap_eq_smul_one (R := ZMod p) (A := Lam (ZMod p) T), tmul_smul, smul_tmul']
      congr 1
      have h1 : algebraMap (ZMod p) R r = ((r.val : ℕ) : R) := by
        rw [← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_zmod_val]
      rw [h1, map_natCast, Algebra.smul_def, mul_one, ← map_natCast (algebraMap (ZMod p) (Bar p A)),
        ZMod.natCast_zmod_val]
    | add x y hx hy => rw [map_add, map_add, hx, hy, tmul_add]
    | ι_mul v x hx =>
      rw [map_mul, map_mul, hx, dzLam_ι, hΨι]
      have h1 : f (dzLin z v) = (1 : Bar p A) ⊗ₜ[ZMod p] ExteriorAlgebra.ι (ZMod p) v := by
        change f (∑ t, v t • KaehlerDifferential.D (ZMod p) R (z t)) = _
        rw [map_sum, hι, tmul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [← hβ, ← algebraMap_smul R (v t), map_smul, Module.Basis.constr_basis, hsmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, tmul_smul, smul_tmul']
        congr 1
        have h2 : algebraMap (ZMod p) R (v t) = (((v t).val : ℕ) : R) := by
          rw [← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_zmod_val]
        rw [h2, map_natCast, Algebra.smul_def, mul_one,
          ← map_natCast (algebraMap (ZMod p) (Bar p A)), ZMod.natCast_zmod_val]
      rw [h1, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hΨφ (x : B) : Ψ (hq.phi hR x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul a y =>
      rw [Pt.IsUniversal.phi_tmul, map_smul, hΨ, hsmul, hεπ, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine Gdg.Hom.QI.of_bijective (φ := hq.phiHom hR hdef) (Function.LeftInverse.injective hΨφ)
    fun k y hy => ?_
  suffices h : ∀ y : ExteriorAlgebra R Ω[R⁄ZMod p], y ∈ drDeg (ZMod p) R k →
      ∃ x ∈ H (ZMod p) (Bar p A) T k, hq.phi hR x = y from h y hy
  clear hy y
  intro y hy'
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [mem_drDeg_natCast] at hy'
    clear hk
    induction n generalizing y with
    | zero =>
      change y ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ 0 at hy'
      rw [pow_zero, Submodule.mem_one] at hy'
      obtain ⟨r, rfl⟩ := hy'
      refine ⟨ε r ⊗ₜ 1, tmul_mem_H _ ?_, ?_⟩
      · rw [deg_natCast]
        change _ ∈ LinearMap.range (ExteriorAlgebra.ι (ZMod p)) ^ 0
        rw [pow_zero]
        exact Submodule.one_le.mp le_rfl
      · rw [Pt.IsUniversal.phi_tmul, hπε, map_one, Algebra.algebraMap_eq_smul_one]
    | succ n ih =>
      change y ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ (n + 1) at hy'
      rw [pow_succ'] at hy'
      induction hy' using Submodule.mul_induction_on' with
      | mem_mul_mem v hv y hy =>
        obtain ⟨ω, rfl⟩ := hv
        obtain ⟨x, hx, rfl⟩ := ih y hy
        have h1 : ((n + 1 : ℕ) : ℤ) = n + 1 := by push_cast; ring
        refine ⟨∑ t, TensorProduct.map (LinearMap.mulLeft (ZMod p) (ε (β.repr ω t)))
          (LinearMap.mulLeft (ZMod p) (e (ZMod p) t)) x, sum_mem fun t _ =>
            map_mem_H _ _ (fun y hy => h1 ▸ ι_mul_mem (ZMod p) _ hy) hx, ?_⟩
        have h2 (t : T) : hq.phi hR (TensorProduct.map (LinearMap.mulLeft (ZMod p) (ε (β.repr ω t)))
            (LinearMap.mulLeft (ZMod p) (e (ZMod p) t)) x) =
              (β.repr ω t • ExteriorAlgebra.ι R (β t)) * hq.phi hR x := by
          refine LinearMap.congr_fun (TensorProduct.ext' (g := hq.phi hR ∘ₗ TensorProduct.map
            (LinearMap.mulLeft (ZMod p) (ε (β.repr ω t)))
              (LinearMap.mulLeft (ZMod p) (e (ZMod p) t)))
            (h := LinearMap.mulLeft (ZMod p) (β.repr ω t • ExteriorAlgebra.ι R (β t)) ∘ₗ
              hq.phi hR)
            (fun a y => ?_)) x
          change hq.phi hR ((ε (β.repr ω t) * a) ⊗ₜ (e (ZMod p) t * y)) =
            (β.repr ω t • ExteriorAlgebra.ι R (β t)) * hq.phi hR (a ⊗ₜ y)
          rw [Pt.IsUniversal.phi_tmul, Pt.IsUniversal.phi_tmul, map_mul, map_mul, hπε, dzLam_e, hβ,
            smul_mul_assoc, mul_smul_comm, mul_smul]
        rw [map_sum, sum_congr rfl fun t _ => h2 t, ← sum_mul]
        congr 1
        conv_rhs => rw [← β.sum_repr ω, map_sum]
        exact sum_congr rfl fun t _ => (map_smul _ _ _).symm
      | add x _ y _ hx hy =>
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        exact ⟨x' + y', add_mem hx' hy', map_add _ _ _⟩
  · rw [mem_drDeg_neg (not_le.mp hk)] at hy'
    exact ⟨0, zero_mem _, by rw [map_zero, hy']⟩

end Etale

section Steps

variable {S : Type} [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
private theorem barMap_zmod_linear {A A' : FrobRing p} (f : A →+* A') :
    ∃ F : Bar p A →ₗ[ZMod p] Bar p A', ∀ a, F (A.red a) = A'.red (f a) :=
  ⟨AddMonoidHom.toZModLinearMap p (Ideal.quotientMap (Ideal.span {(p : A')}) f
    (show Ideal.span {(p : A)} ≤ _ from by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
      exact Ideal.mem_span_singleton_self _)).toAddMonoidHom, fun _ => rfl⟩

/-- Extending a finite framed family in a reduced `F_p`-algebra by one element preserves framing.
-/
private theorem Framed.option {z : S → R} (hz : Framed hR z) (z' : Option S → R)
    (hz' : ∀ s, z' (some s) = z s) : Framed hR z' := by
  obtain ⟨A, q, hq, e, he, hdef, hQI⟩ := hz
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (e (z' none))
  have hy : A.red (A.φ w) = q.g (z' none) := by rw [red_φ, ← he]; exact congrArg (· ^ p) hw
  obtain ⟨q', hq', hg, hb, hbn⟩ := hq.adjoin hz' (A.φ w) hy
  let A' := A.adjoin (A.φ w)
  have hdef' := hq.defect_adjoin hR hz' w hq' hg hb hbn e he hw hdef
  refine ⟨A', q', hq', (Hom.bar (A := A) (B := A')
    ⟨adjoinOf A (A.φ w), adjoinOf_φ A (A.φ w)⟩).comp e, fun r => ?_, hdef', ?_⟩
  · rw [hg, ← he, map_pow]
    rfl
  obtain ⟨ι, hι⟩ := barMap_zmod_linear (adjoinOf A (A.φ w)).toRingHom
  have hι' (a : A) : ι (A.red a) = A'.red (adjoinOf A (A.φ w) a) := hι a
  have h1 (s : S) (a : Bar p A) : hq'.Dbar (some s) (ι a) = ι (hq.Dbar s a) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change hq'.Dbar (some s) (ι (A.red a)) = ι (hq.Dbar s (A.red a))
    rw [hι', Pt.IsUniversal.Dbar_red, Pt.IsUniversal.Dbar_red, hι',
      hq.D_adjoinOf_some (A.φ w) hq' hg hb]
  have h2 (a : Bar p A) : hq'.Dbar none (ι a) = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change hq'.Dbar none (ι (A.red a)) = 0
    rw [hι', Pt.IsUniversal.Dbar_red, hq.D_adjoinOf_none (A.φ w) hq' hg hb, map_zero]
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h3 : A'.red (adjoinOf A (A.φ w) a) = 0 := (hι' a).symm.trans ha
    rw [Ideal.Quotient.eq_zero_iff_dvd] at h3 ⊢
    exact dvd_of_adjoinOf _ _ h3
  have hker (a : Bar p A') (ha : hq'.Dbar none a = 0) : ∃ b, ι b = a := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h3 : A'.red (hq'.D a none) = 0 := ha
    rw [Ideal.Quotient.eq_zero_iff_dvd] at h3
    obtain ⟨b, hb'⟩ := hq.exists_of_D_none (A.φ w) hq' hg hb hbn a h3
    exact ⟨A.red b, (hι' b).trans ((bar_eq _ _).mpr hb').symm⟩
  have hsurj : Function.Surjective (hq'.Dbar none) := by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, hb'⟩ := hq.exists_D_none (A.φ w) hq' hg hb hbn a
    exact ⟨A'.red b, (bar_eq _ _).mpr hb'⟩
  have h4 := qi_option hq.Dbar hq.Dbar_comm hq'.Dbar hq'.Dbar_comm ι h1 h2 hinj hker hsurj
  refine Gdg.Hom.QI.of_comp ?_ h4
  have h5 : (hq'.phiHom hR hdef').comp
      (optionHom hq.Dbar hq.Dbar_comm hq'.Dbar hq'.Dbar_comm ι h1 h2) = hq.phiHom hR hdef := by
    refine Gdg.Hom.ext (AddMonoidHom.ext fun x => ?_)
    refine LinearMap.congr_fun (TensorProduct.ext'
      (g := hq'.phi hR ∘ₗ TensorProduct.map ι (inc (ZMod p)).toLinearMap)
      (h := hq.phi hR) (fun a y => ?_)) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change hq'.phi hR (ι (A.red a) ⊗ₜ inc (ZMod p) y) = hq.phi hR (A.red a ⊗ₜ y)
    rw [hι', Pt.IsUniversal.phi_tmul, Pt.IsUniversal.phi_tmul, Pt.IsUniversal.projBar_red,
      Pt.IsUniversal.projBar_red, hq.proj_adjoinOf hR hz' w hq' hg hb]
    congr 1
    have h6 : (dzLam z').comp (inc (ZMod p)) = dzLam z := by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      change dzLam z' (inc (ZMod p) (ExteriorAlgebra.ι (ZMod p) v)) =
        dzLam z (ExteriorAlgebra.ι (ZMod p) v)
      rw [inc, ExteriorAlgebra.map_apply_ι, dzLam_ι, dzLam_ι]
      congr 1
      change ∑ s, ext0 (ZMod p) S v s • _ = ∑ s, v s • _
      rw [Fintype.sum_option]
      have h7 : ext0 (ZMod p) S v none = 0 := rfl
      rw [h7, zero_smul, zero_add]
      refine sum_congr rfl fun s _ => ?_
      rw [hz']
      rfl
    exact AlgHom.congr_fun h6 y
  rw [h5]
  exact hQI

omit [DecidableEq S] in
private theorem sum_filter_equiv {S' M : Type*} [DecidableEq S'] [AddCommMonoid M] (θ : S ≃ S')
    (f : S → M) (s' : S') : ∑ s with θ s = s', f s = f (θ.symm s') :=
  sum_eq_single_of_mem _ (mem_filter.mpr ⟨mem_univ _, θ.apply_symm_apply s'⟩) fun _ ht hts =>
    absurd ((θ.eq_symm_apply).mpr (mem_filter.mp ht).2) hts

/-- Transport of framing along an equivalence of finite index sets in a reduced `F_p`-algebra. -/
private theorem Framed.equiv {S' : Type} [Fintype S'] [DecidableEq S'] (θ : S ≃ S') {z : S → R}
    (hz : Framed hR z) (z' : S' → R) (hz' : ∀ s, z' (θ s) = z s) : Framed hR z' := by
  obtain ⟨A, q, hq, e, he, hdef, hQI⟩ := hz
  have hz'' (s : S') : z (θ.symm s) = z' s := by rw [← hz', Equiv.apply_symm_apply]
  let q' : Pt z' A := q.restrict (RingHom.id R) θ.symm fun s => (hz'' s).symm
  have hq' : q'.IsUniversal := by
    intro B x
    let x' : Pt z B := x.restrict (RingHom.id R) θ fun s => (hz' s).symm
    refine ⟨hq.lift x', Pt.ext' (fun r => hq.lift_g x' r) (fun s => ?_), fun f hf => ?_⟩
    · change hq.lift x' (q.b (θ.symm s)) = x.b s
      rw [hq.lift_b]
      exact congrArg x.b (θ.apply_symm_apply s)
    · refine hq.hom_ext (fun r => ?_) fun s => ?_
      · rw [hq.lift_g]
        exact RingHom.congr_fun (congrArg Pt.g hf) r
      · rw [hq.lift_b]
        have h1 := congrFun (congrArg Pt.b hf) (θ s)
        refine Eq.trans ?_ h1
        change f (q.b s) = f (q.b (θ.symm (θ s)))
        rw [Equiv.symm_apply_apply]
  have hb (s : S) : Hom.id A (q.b s) = q'.b (θ s) := by
    change q.b s = q.b (θ.symm (θ s))
    rw [Equiv.symm_apply_apply]
  have hD (x : A) (s' : S') : hq'.D x s' = ∑ s with θ s = s', hq.D x s :=
    hq.D_map hq' (Hom.id A) id θ (fun r => Hom.bar_id _) hb x s'
  have hproj (x : A) : hq'.proj hR x = hq.proj hR x := by
    have h1 : hq'.wlift hR = hq.wlift hR := by
      refine hq.hom_ext (fun r => ?_) fun s => ?_
      · exact (hq'.lift_g (tau hR z') r).trans (hq.lift_g (tau hR z) r).symm
      · have h2 := hq'.wlift_b hR (θ s)
        rw [← hb, hz'] at h2
        exact h2.trans (hq.wlift_b hR s).symm
    rw [Pt.IsUniversal.proj_apply, Pt.IsUniversal.proj_apply, h1]
  have hdef' (x : A) : hq'.Defect hR x = 0 := by
    rw [← hdef x, Pt.IsUniversal.Defect, Pt.IsUniversal.Defect, hproj]
    congr 1
    rw [Pt.IsUniversal.part, Pt.IsUniversal.part, ← θ.sum_comp]
    refine sum_congr rfl fun s _ => ?_
    have h1 : hq'.D x (θ s) = hq.D x s := by
      rw [hD, sum_filter_equiv, Equiv.symm_apply_apply]
    rw [h1, hproj, hz']
  refine ⟨A, q', hq', e, he, hdef', ?_⟩
  have hf (a : Bar p A) (s' : S') : hq'.Dbar s' (LinearMap.id (R := ZMod p) a) =
      ∑ s with θ s = s', LinearMap.id (R := ZMod p) (hq.Dbar s a) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change A.red (hq'.D a s') = ∑ s with θ s = s', A.red (hq.D a s)
    rw [hD, map_sum]
  let M := mapHom θ hq.Dbar hq.Dbar_comm hq'.Dbar hq'.Dbar_comm LinearMap.id hf
  have hcomp : (hq'.phiHom hR hdef').comp M = hq.phiHom hR hdef := by
    refine Gdg.Hom.ext (AddMonoidHom.ext fun x => ?_)
    refine LinearMap.congr_fun (TensorProduct.ext'
      (g := hq'.phi hR ∘ₗ TensorProduct.map LinearMap.id (lamMap (ZMod p) θ).toLinearMap)
      (h := hq.phi hR) (fun a y => ?_)) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change hq'.phi hR (A.red a ⊗ₜ lamMap (ZMod p) θ y) = hq.phi hR (A.red a ⊗ₜ y)
    rw [Pt.IsUniversal.phi_tmul, Pt.IsUniversal.phi_tmul, Pt.IsUniversal.projBar_red,
      Pt.IsUniversal.projBar_red, hproj]
    congr 1
    have h6 : (dzLam z').comp (lamMap (ZMod p) θ) = dzLam z := by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      change dzLam z' (lamMap (ZMod p) θ (ExteriorAlgebra.ι (ZMod p) v)) =
        dzLam z (ExteriorAlgebra.ι (ZMod p) v)
      rw [lamMap, ExteriorAlgebra.map_apply_ι, dzLam_ι, dzLam_ι]
      congr 1
      change ∑ s', push (ZMod p) θ v s' • _ = ∑ s, v s • _
      rw [← θ.sum_comp]
      refine sum_congr rfl fun s _ => ?_
      rw [push_apply, sum_filter_equiv, Equiv.symm_apply_apply, hz']
    exact AlgHom.congr_fun h6 y
  refine Gdg.Hom.QI.of_comp (φ := M) (hcomp ▸ hQI) ?_
  have hlam (x : Lam (ZMod p) S) : lamMap (ZMod p) θ.symm (lamMap (ZMod p) θ x) = x := by
    have h : (lamMap (ZMod p) θ.symm).comp (lamMap (ZMod p) θ) = AlgHom.id (ZMod p) _ := by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      change lamMap (ZMod p) θ.symm (lamMap (ZMod p) θ (ExteriorAlgebra.ι (ZMod p) v)) =
        ExteriorAlgebra.ι (ZMod p) v
      rw [lamMap, lamMap, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      congr 1
      funext s
      rw [push_apply, sum_filter_equiv, push_apply, sum_filter_equiv, Equiv.symm_symm,
        Equiv.symm_apply_apply]
    exact AlgHom.congr_fun h x
  have hlam' (x : Lam (ZMod p) S') : lamMap (ZMod p) θ (lamMap (ZMod p) θ.symm x) = x := by
    have h : (lamMap (ZMod p) θ).comp (lamMap (ZMod p) θ.symm) = AlgHom.id (ZMod p) _ := by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      change lamMap (ZMod p) θ (lamMap (ZMod p) θ.symm (ExteriorAlgebra.ι (ZMod p) v)) =
        ExteriorAlgebra.ι (ZMod p) v
      rw [lamMap, lamMap, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      congr 1
      funext s
      rw [push_apply, sum_filter_equiv, push_apply, sum_filter_equiv, Equiv.symm_symm,
        Equiv.apply_symm_apply]
    exact AlgHom.congr_fun h x
  refine Gdg.Hom.QI.of_bijective (φ := M) (Function.LeftInverse.injective
    (g := TensorProduct.map LinearMap.id (lamMap (ZMod p) θ.symm).toLinearMap) fun x => ?_)
    fun k y hy => ⟨TensorProduct.map LinearMap.id (lamMap (ZMod p) θ.symm).toLinearMap y,
      map_mem_H _ _ (fun _ h => map_mem (ZMod p) _ h) hy, ?_⟩
  · refine LinearMap.congr_fun (TensorProduct.ext'
      (g := TensorProduct.map LinearMap.id (lamMap (ZMod p) θ.symm).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (lamMap (ZMod p) θ).toLinearMap) (h := LinearMap.id)
      (fun a y => ?_)) x
    change a ⊗ₜ lamMap (ZMod p) θ.symm (lamMap (ZMod p) θ y) = a ⊗ₜ y
    rw [hlam]
  · refine LinearMap.congr_fun (TensorProduct.ext'
      (g := TensorProduct.map LinearMap.id (lamMap (ZMod p) θ).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (lamMap (ZMod p) θ.symm).toLinearMap) (h := LinearMap.id)
      (fun a y => ?_)) y
    change a ⊗ₜ lamMap (ZMod p) θ (lamMap (ZMod p) θ.symm y) = a ⊗ₜ y
    rw [hlam']

end Steps

/-- For a finite family in a reduced `F_p`-algebra, framing does not depend on the choices of
`DecidableEq` and `Fintype` instances. -/
private theorem Framed.congr_inst {S : Type} {i₁ i₂ : Fintype S} {j₁ j₂ : DecidableEq S} {z : S → R}
    (h : @Framed p hp R _ _ hR S i₁ j₁ z) : @Framed p hp R _ _ hR S i₂ j₂ z := by
  obtain rfl := Subsingleton.elim i₁ i₂
  obtain rfl := Subsingleton.elim j₁ j₂
  exact h

/-- **Finite families in a reduced `F_p`-algebra containing a system of étale coordinates are
framed.** -/
theorem Framed.of_coordinates {S T : Type} [Fintype S] [DecidableEq S] [Finite T]
    (z : S → R) (j : T → S) (hj : Function.Injective j) (hz : IsCoord (p := p) fun t => z (j t)) :
    Framed hR z := by
  classical
  have := Fintype.ofFinite T
  have key (U : Type) [Finite U] : ∀ [Fintype U] (z : T ⊕ U → R),
      IsCoord (p := p) (fun t => z (Sum.inl t)) → Framed hR z := by
    induction U using Finite.induction_empty_option with
    | of_equiv θ ih =>
      intro _ z hz
      have := Fintype.ofEquiv _ θ.symm
      refine Framed.equiv hR (Equiv.sumCongr (Equiv.refl T) θ)
        (ih (fun s => z (Equiv.sumCongr (Equiv.refl T) θ s)) hz) z fun s => rfl
    | h_empty =>
      intro _ z hz
      let _ : Algebra (MvPolynomial T (ZMod p)) R :=
        (MvPolynomial.aeval fun t => z (Sum.inl t) :
          MvPolynomial T (ZMod p) →ₐ[ZMod p] R).toRingHom.toAlgebra
      have : IsScalarTower (ZMod p) (MvPolynomial T (ZMod p)) R :=
        IsScalarTower.of_algebraMap_eq fun r => (AlgHom.commutes _ r).symm
      have : Algebra.Etale (MvPolynomial T (ZMod p)) R := hz
      exact Framed.congr_inst hR (Framed.equiv hR (Equiv.sumEmpty T PEmpty).symm
        (Framed.of_etale hR (fun t => z (Sum.inl t)) fun t => MvPolynomial.aeval_X _ _) z
        fun s => rfl)
    | @h_option U _ ih =>
      intro _ z hz
      let θ : Option (T ⊕ U) ≃ T ⊕ Option U :=
        { toFun := fun s => s.elim (Sum.inr none) (Sum.map id some)
          invFun := fun s => s.elim (fun t => some (Sum.inl t)) fun u => u.map Sum.inr
          left_inv := by rintro (_ | _ | _) <;> rfl
          right_inv := by rintro (_ | _ | _) <;> rfl }
      exact Framed.congr_inst hR (Framed.equiv hR θ (Framed.option hR
        (ih (fun s => z (Sum.map id some s)) hz) (fun s => z (θ s)) fun s => rfl) z
        fun s => rfl)
  let θ : T ⊕ {s // s ∉ Set.range j} ≃ S :=
    (Equiv.sumCongr (Equiv.ofInjective j hj) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range j))
  have h := key _ (fun s => z (θ s)) hz
  exact Framed.equiv hR θ (Framed.congr_inst hR h) z fun s => rfl

end MathlibExt.CrystallineComparison.Internal

end
