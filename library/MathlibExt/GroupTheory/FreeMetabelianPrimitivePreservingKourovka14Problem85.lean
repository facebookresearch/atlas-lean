/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Ring.AddAut
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Ring
import MathlibExt.RingTheory.Jacobson.CharZeroFiniteType

/-!
# Primitivity-preserving endomorphisms of free metabelian groups

An endomorphism of a free metabelian group of finite rank under which primitive elements stay
primitive is an automorphism.

## Main results

* `primitivePreservingEndomorphismIsAutomorphism_holds`: in every rank, such an endomorphism is
  bijective.

Source: Kourovka Notebook, 21st issue, Problem 14.85 (not read; unverified).
UnsolvedMath record UM-00701070 (`KOU-14.85`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.FreeMetabelianPrimitivePreservingKourovka14Problem85Wanted

@[expose] public section

/-- **Free metabelian group $M_n$ (Kourovka 14.85).** For a natural number $n$, the free metabelian
group $M_n = F_n / F_n''$ of rank $n$: the quotient of the free group $F_n$ on $n$ generators by
its second derived subgroup $F_n'' = [[F_n, F_n], [F_n, F_n]]$. -/
abbrev FreeMetabelianGroup (n : ℕ) : Type :=
  FreeGroup (Fin n) ⧸ Subgroup.derivedSeries (FreeGroup (Fin n)) 2

/-- **Primitive elements of the free metabelian group.** Let $F_n$ be the free group on $n$
generators, let $F_n''$ be its second derived subgroup, and let $M_n = F_n / F_n''$ be the free
metabelian group of rank $n$. Let $x_0, \dots, x_{n-1}$ be the images in $M_n$ of the free
generators of $F_n$. An element $y$ of $M_n$ is primitive when $y = \sigma(x_i)$ for some
automorphism $\sigma$ of $M_n$ and some index $i$; that is, $y$ is the image of a standard basis
element under an automorphism of $M_n$. -/
def IsPrimitive {n : ℕ} (y : FreeMetabelianGroup n) : Prop :=
  ∃ (σ : FreeMetabelianGroup n ≃* FreeMetabelianGroup n) (i : Fin n),
    σ (QuotientGroup.mk (FreeGroup.of i)) = y

/-- **Primitive-preserving endomorphism problem for free metabelian groups (Kourovka 14.85).**
The proposition that preserving primitivity forces bijectivity in all ranks: for each natural number
$n$, an endomorphism $\varphi$ of the free metabelian group $M_n$ of rank $n$ is bijective, and so
an automorphism of $M_n$, as soon as $\varphi(y)$ is primitive for each primitive $y \in M_n$. The
question is due to E. I. Timoshenko and V. Shpilrain. -/
def primitivePreservingEndomorphismIsAutomorphism : Prop :=
  ∀ (n : ℕ) (φ : FreeMetabelianGroup n →* FreeMetabelianGroup n),
    (∀ y, IsPrimitive y → IsPrimitive (φ y)) → Function.Bijective φ

end

variable {n : ℕ}

/-! ### Homomorphisms from the free metabelian group -/

/-- The image in the free metabelian group of the `i`-th free generator. -/
private def gen (i : Fin n) : FreeMetabelianGroup n := QuotientGroup.mk (FreeGroup.of i)

private lemma closure_range_gen : Subgroup.closure (Set.range (gen (n := n))) = ⊤ := by
  rw [show Set.range (gen (n := n)) =
      QuotientGroup.mk' (Subgroup.derivedSeries (FreeGroup (Fin n)) 2) '' Set.range FreeGroup.of
      from Set.range_comp _ _, ← MonoidHom.map_closure, FreeGroup.closure_range_of,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]

private lemma derivedSeries_two : Subgroup.derivedSeries (FreeMetabelianGroup n) 2 = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective
    (Subgroup.derivedSeries (FreeGroup (Fin n)) 2)) 2, Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']

/-- Any choice of images in a metabelian group extends to the free metabelian group. -/
private lemma exists_hom {H : Type*} [Group H] (hH : Subgroup.derivedSeries H 2 = ⊥)
    (f : Fin n → H) : ∃ F : FreeMetabelianGroup n →* H, ∀ i, F (gen i) = f i := by
  refine ⟨QuotientGroup.lift _ (FreeGroup.lift f) ?_, fun i => ?_⟩
  · rw [← Subgroup.map_eq_bot_iff]
    exact le_bot_iff.mp ((Subgroup.map_derivedSeries_le_derivedSeries _ 2).trans_eq hH)
  · exact (QuotientGroup.lift_mk _ _ _).trans (FreeGroup.lift_apply_of ..)

private lemma hom_ext_gen {H : Type*} [Group H] {F F' : FreeMetabelianGroup n →* H}
    (h : ∀ i, F (gen i) = F' (gen i)) : F = F' :=
  MonoidHom.eq_of_eqOn_dense closure_range_gen (by rintro _ ⟨i, rfl⟩; exact h i)

/-- If `p` kills the generator `s` and fixes the others, then multiplying `s` by an element of the
range of `p` extends to an automorphism. -/
private lemma exists_transvection {s : Fin n} {p : FreeMetabelianGroup n →* FreeMetabelianGroup n}
    (hp : ∀ m, p (gen m) = Function.update gen s 1 m) (v : FreeMetabelianGroup n) :
    ∃ σ : FreeMetabelianGroup n ≃* FreeMetabelianGroup n,
      σ (gen s) = gen s * p v ∧ ∀ m, m ≠ s → σ (gen m) = gen m := by
  choose F hF using fun w => exists_hom derivedSeries_two (Function.update gen s (gen s * w))
  have hFp (w : FreeMetabelianGroup n) : (F w).comp p = p := hom_ext_gen fun m => by
    rcases eq_or_ne m s with rfl | hm
    · simp [hp]
    · simp [hF, hp, hm]
  have h (u v : FreeMetabelianGroup n) (huv : p u * p v = 1) :
      (F (p u)).comp (F (p v)) = MonoidHom.id _ := hom_ext_gen fun m => by
    rcases eq_or_ne m s with rfl | hm
    · simp [hF, show F (p u) (p v) = p v from DFunLike.congr_fun (hFp _) v, mul_assoc, huv]
    · simp [hF, hm]
  exact ⟨MonoidHom.toMulEquiv (F (p v)) (F (p v⁻¹)) (h _ _ (by simp)) (h _ _ (by simp)),
    by simp [hF], fun m hm => by simp [hF, hm]⟩

/-! ### Crossed homomorphisms -/

/-- A crossed homomorphism from `G` to an `R`-module on which `G` acts through `χ`. -/
private def IsCrossedHom {G R V : Type*} [Group G] [CommRing R] [AddCommGroup V] [Module R V]
    (χ : G →* Rˣ) (d : G → V) : Prop :=
  ∀ g h, d (g * h) = d g + χ g • d h

namespace IsCrossedHom

variable {G R V : Type*} [Group G] [CommRing R] [AddCommGroup V] [Module R V] {χ : G →* Rˣ}
  {d : G → V}

private lemma map_one (hd : IsCrossedHom χ d) : d 1 = 0 := by
  simpa using hd 1 1

private lemma smul_map_inv (hd : IsCrossedHom χ d) (g : G) : χ g • d g⁻¹ = -d g := by
  have h := hd g g⁻¹
  rw [mul_inv_cancel, hd.map_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma map_conj (hd : IsCrossedHom χ d) (g : G) {x : G} (hx : χ x = 1) :
    d (g * x * g⁻¹) = χ g • d x := by
  rw [hd, hd, map_mul, hx, mul_one, hd.smul_map_inv]
  abel

private lemma eq_of_closure {d' : G → V} (hd : IsCrossedHom χ d) (hd' : IsCrossedHom χ d')
    {S : Set G} (hS : Subgroup.closure S = ⊤) (h : ∀ g ∈ S, d g = d' g) : d = d' := by
  funext g
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => rw [hd.map_one, hd'.map_one]
  | mul x y _ _ hx hy => rw [hd, hd', hx, hy]
  | inv x _ hx => exact smul_left_cancel (χ x) (by rw [hd.smul_map_inv, hd'.smul_map_inv, hx])

end IsCrossedHom

/-- The affine group of the ring `R`. -/
private abbrev Affine (R : Type*) [CommRing R] : Type _ :=
  Multiplicative R ⋊[(MulAutMultiplicative R).symm.toMonoidHom.comp AddAut.mulLeft] Rˣ

private lemma derivedSeries_affine (R : Type*) [CommRing R] :
    Subgroup.derivedSeries (Affine R) 2 = ⊥ := by
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one, eq_bot_iff, Subgroup.commutator_le]
  have key (a : Affine R) (ha : a ∈ commutator (Affine R)) : a.right = 1 :=
    Group.Abelianization.commutator_le_ker SemidirectProduct.rightHom ha
  intro a ha b hb
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  ext
  · simp [key a ha, key b hb, mul_comm]
  · simp [mul_comm]

/-- Crossed homomorphisms on the free metabelian group take any prescribed values at the
generators. -/
private lemma exists_isCrossedHom {R : Type*} [CommRing R] (χ : FreeMetabelianGroup n →* Rˣ)
    (u : Fin n → R) : ∃ d : FreeMetabelianGroup n → R, IsCrossedHom χ d ∧ ∀ i, d (gen i) = u i := by
  obtain ⟨F, hF⟩ := exists_hom (derivedSeries_affine R)
    (fun i => ⟨Multiplicative.ofAdd (u i), χ (gen i)⟩)
  have hχ : SemidirectProduct.rightHom.comp F = χ :=
    hom_ext_gen fun i => congrArg SemidirectProduct.right (hF i)
  refine ⟨fun g => (F g).left.toAdd, fun g h => ?_,
    fun i => congrArg (fun a : Affine R => a.left.toAdd) (hF i)⟩
  change (F (g * h)).left.toAdd = _
  rw [map_mul, ← hχ]
  rfl

/-- There are crossed homomorphisms dual to the generators, and each crossed homomorphism is their
combination with coefficients its values at the generators. -/
private lemma exists_dual {R : Type*} [CommRing R] (χ : FreeMetabelianGroup n →* Rˣ) :
    ∃ δ : Fin n → FreeMetabelianGroup n → R, (∀ j, IsCrossedHom χ (δ j)) ∧
      (∀ i j, δ j (gen i) = if i = j then 1 else 0) ∧
      ∀ {V : Type} [AddCommGroup V] [Module R V] {d : FreeMetabelianGroup n → V},
        IsCrossedHom χ d → ∀ g, d g = ∑ j, δ j g • d (gen j) := by
  choose δ hδ hδ1 using fun j : Fin n =>
    exists_isCrossedHom χ (fun i => if i = j then (1 : R) else 0)
  refine ⟨δ, hδ, fun i j => hδ1 j i, fun {V} _ _ {d} hd g => congrFun (hd.eq_of_closure
    (d' := fun g => ∑ j, δ j g • d (gen j)) (fun g h => ?_) closure_range_gen ?_) g⟩
  · simp only [hδ _ g h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_assoc]
  · rintro _ ⟨i, rfl⟩
    simp [hδ1]

/-- Along every character, some crossed homomorphism takes the value `1` at a given primitive
element. -/
private lemma IsPrimitive.exists_eq_one {R : Type*} [CommRing R] {y : FreeMetabelianGroup n}
    (hy : IsPrimitive y) (χ : FreeMetabelianGroup n →* Rˣ) :
    ∃ d : FreeMetabelianGroup n → R, IsCrossedHom χ d ∧ d y = 1 := by
  obtain ⟨σ, i, rfl⟩ := hy
  obtain ⟨d, hd, hd1⟩ := exists_isCrossedHom (χ.comp σ.toMonoidHom) (fun _ => (1 : R))
  refine ⟨d ∘ σ.symm, fun g h => ?_, (congrArg d (σ.symm_apply_apply _)).trans (hd1 i)⟩
  simp [hd (σ.symm g) (σ.symm h)]

/-! ### Finite coefficient fields -/

/-- If a homomorphism sends the generators to powers of one element, then after an automorphism at
most one generator has nontrivial image. -/
private lemma exists_basis_change {C : Type*} [CommGroup C] {ζ : C} (e : Fin n → ℕ)
    (χ : FreeMetabelianGroup n →* C) (hχ : ∀ i, χ (gen i) = ζ ^ e i) :
    ∃ σ : FreeMetabelianGroup n ≃* FreeMetabelianGroup n,
      ∀ i j, i ≠ j → χ (σ (gen i)) = 1 ∨ χ (σ (gen j)) = 1 := by
  induction hN : ∑ i, e i using Nat.strong_induction_on generalizing e χ with
  | _ N ih =>
  by_cases h : ∀ i j, i ≠ j → e i = 0 ∨ e j = 0
  · exact ⟨MulEquiv.refl _, fun i j hij => (h i j hij).imp
      (fun h => by simp [hχ, h]) (fun h => by simp [hχ, h])⟩
  push Not at h
  obtain ⟨i, j, hij, hi, hj⟩ := h
  wlog hle : e j ≤ e i generalizing i j
  · exact this j i hij.symm hj hi (le_of_not_ge hle)
  obtain ⟨p, hp⟩ := exists_hom derivedSeries_two (Function.update gen i 1)
  obtain ⟨τ, hτi, hτ⟩ := exists_transvection hp (gen j)⁻¹
  obtain ⟨σ, hσ⟩ := ih (∑ m, Function.update e i (e i - e j) m) (by
      rw [← hN]
      refine Finset.sum_lt_sum (fun m _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · rcases eq_or_ne m i with rfl | hm
        · simp
        · simp [hm]
      · simpa using Nat.sub_lt (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj))
    (Function.update e i (e i - e j)) (χ.comp τ.toMonoidHom) (fun m => by
      rcases eq_or_ne m i with rfl | hm
      · simp [hτi, hp, hij.symm, hχ, pow_sub _ hle]
      · simp [hτ m hm, hχ, hm]) rfl
  exact ⟨σ.trans τ, hσ⟩

variable {K : Type} [Field K]

/-- Let `K` be additively generated by the values of `χ`. A linear combination, with some
coefficient `1`, of the values at generators of trivial character is the value at a primitive
element, simultaneously for all crossed homomorphisms. -/
private lemma exists_isPrimitive {χ : FreeMetabelianGroup n →* Kˣ}
    (hK : AddSubgroup.closure (Set.range fun g => (χ g : K)) = ⊤) {l : Fin n → K} {s : Fin n}
    (hs : l s = 1) (hl : ∀ j, l j ≠ 0 → χ (gen j) = 1) :
    ∃ y, IsPrimitive y ∧ ∀ d : FreeMetabelianGroup n → K, IsCrossedHom χ d →
      d y = ∑ j, l j * d (gen j) := by
  have hχs : χ (gen s) = 1 := hl s (by simp [hs])
  obtain ⟨p, hp⟩ := exists_hom derivedSeries_two (Function.update gen s 1)
  have hχp (g : FreeMetabelianGroup n) : χ (p g) = χ g :=
    DFunLike.congr_fun (hom_ext_gen (F := χ.comp p) (F' := χ) fun m => by
      rcases eq_or_ne m s with rfl | hm
      · simp [hp, hχs]
      · simp [hp, hm]) g
  -- The linear forms given by evaluation at elements of trivial character in the range of `p`.
  let S : AddSubgroup (Fin n → K) :=
    { carrier := {v | ∃ w, χ w = 1 ∧
        ∀ d : FreeMetabelianGroup n → K, IsCrossedHom χ d → d (p w) = ∑ j, v j * d (gen j)}
      zero_mem' := ⟨1, _root_.map_one _, fun d hd => by simp [hd.map_one]⟩
      add_mem' := by
        rintro v v' ⟨w, hw, hv⟩ ⟨w', hw', hv'⟩
        refine ⟨w * w', by simp [hw, hw'], fun d hd => ?_⟩
        simp [hd (p w) (p w'), hχp, hw, hv d hd, hv' d hd, add_mul, Finset.sum_add_distrib]
      neg_mem' := by
        rintro v ⟨w, hw, hv⟩
        refine ⟨w⁻¹, by simp [hw], fun d hd => ?_⟩
        simpa [hχp, hw, hv d hd] using hd.smul_map_inv (p w) }
  have hS {j : Fin n} (hj : j ≠ s) (hχj : χ (gen j) = 1) (c : K) : Pi.single j c ∈ S := by
    have hle : ⊤ ≤ S.comap (AddMonoidHom.single (fun _ => K) j) := by
      rw [← hK, AddSubgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      refine ⟨g * gen j * g⁻¹, by simp [hχj], fun d hd => ?_⟩
      simp [hp, hj, hd.map_conj (p g) hχj, hχp, Pi.single_apply, Units.smul_def]
    exact hle (AddSubgroup.mem_top c)
  have hv : l - Pi.single s 1 ∈ S := by
    rw [← Finset.univ_sum_single (l - Pi.single s 1)]
    refine S.sum_mem fun j _ => ?_
    rcases eq_or_ne j s with rfl | hj
    · simp [hs, S.zero_mem]
    · rcases eq_or_ne (l j) 0 with h0 | h0
      · simp [hj, h0, S.zero_mem]
      · exact hS hj (hl j h0) _
  obtain ⟨w, -, hw⟩ := hv
  obtain ⟨τ, hτ, -⟩ := exists_transvection hp w
  refine ⟨gen s * p w, ⟨τ, s, hτ⟩, fun d hd => ?_⟩
  simp [hd (gen s) (p w), hχs, hw d hd, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

/-- Let `K` be a finite field that is additively generated by the character values on the image of a
primitivity-preserving endomorphism. Then only the zero crossed homomorphism to `K` vanishes on that
image. -/
private lemma eq_zero_of_finite [Finite K] {φ : FreeMetabelianGroup n →* FreeMetabelianGroup n}
    (hφ : ∀ y, IsPrimitive y → IsPrimitive (φ y)) {χ : FreeMetabelianGroup n →* Kˣ}
    (hK : AddSubgroup.closure (Set.range fun g => (χ (φ g) : K)) = ⊤)
    {d : FreeMetabelianGroup n → K} (hd : IsCrossedHom χ d) (hφd : ∀ g, d (φ g) = 0) : d = 0 := by
  by_contra hd0
  -- Choose generators of which at most one has nontrivial character after applying `φ`.
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  choose e he using fun i => (Submonoid.mem_powers_iff _ _).mp (hζ (χ (φ (gen i))))
  obtain ⟨σ, hσ⟩ := exists_basis_change e (χ.comp φ) fun i => (he i).symm
  -- The values of crossed homomorphisms at their images satisfy a linear relation `l`.
  obtain ⟨δ, -, -, hδ⟩ := exists_dual χ
  obtain ⟨l, hl0, hlδ⟩ : ∃ l : Fin n → K, l ≠ 0 ∧
      Matrix.vecMul l (Matrix.of fun i j => δ j (φ (σ (gen i)))) = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.mpr (Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨fun j => d (gen j), fun h => hd0 (funext fun g => ?_), funext fun i => ?_⟩)
    · exact (hδ hd g).trans (Finset.sum_eq_zero fun j _ => by simp [congrFun h j])
    · exact (hδ hd _).symm.trans (hφd _)
  have hl {c : FreeMetabelianGroup n → K} (hc : IsCrossedHom χ c) :
      ∑ i, l i * c (φ (σ (gen i))) = 0 := by
    simp only [hδ hc (φ _), smul_eq_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_eq_zero_of_left (congrFun hlδ j) _
  -- The relation is supported on generators of trivial character.
  have hχl (j : Fin n) (hj : l j ≠ 0) : χ (φ (σ (gen j))) = 1 := by
    by_contra hne
    have h := hl (c := fun g => (χ g : K) - 1) fun g h => by simp [Units.smul_def]; ring
    rw [Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)] at h
    · exact (mul_eq_zero.mp h).elim hj fun h => hne (Units.ext (sub_eq_zero.mp h))
    · rw [show χ (φ (σ (gen i))) = 1 from (hσ i j hij).resolve_right hne, Units.val_one,
        sub_self, mul_zero]
  -- So a multiple of it is evaluation at a primitive element, and all crossed homomorphisms vanish
  -- at the image of that element, which is again primitive.
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hl0
  obtain ⟨_, ⟨τ, i, rfl⟩, hy⟩ := exists_isPrimitive (χ := (χ.comp φ).comp σ.toMonoidHom)
    (l := fun j => (l s)⁻¹ * l j) (s := s) (by
      rw [← hK]
      congr 1
      exact σ.surjective.range_comp fun g => (χ (φ g) : K))
    (inv_mul_cancel₀ hs) (fun j hj => hχl j (right_ne_zero_of_mul hj))
  obtain ⟨c, hc, hc1⟩ := (hφ _ ⟨τ.trans σ, i, rfl⟩).exists_eq_one χ
  have h0 := hy (fun g => c (φ (σ g))) fun g h => by simp [hc (φ (σ g)) (φ (σ h))]
  simp only [mul_assoc, ← Finset.mul_sum] at h0
  exact one_ne_zero (hc1.symm.trans (h0.trans (mul_eq_zero_of_right _ (hl hc))))

/-! ### Coefficient rings of finite type -/

/-- A field of finite type over the integers is finite. -/
private lemma finite_of_finiteType_int (F : Type*) [Field F] [hF : Algebra ℤ F]
    [Algebra.FiniteType ℤ F] : Finite F := by
  obtain rfl : hF = Ring.toIntAlgebra F := Subsingleton.elim _ _
  have := finite_of_finite_type_of_isJacobsonRing ℤ F
  obtain ⟨p, hp⟩ := CharP.exists F
  have hp0 : p ≠ 0 := by
    rintro rfl
    have : CharZero F := CharP.charP_to_charZero F
    exact Int.not_isField ((Algebra.IsIntegral.isField_iff_isField
      (RingHom.injective_int (algebraMap ℤ F))).mpr (Field.toIsField F))
  refine Module.finite_of_fg_torsion F fun {x} =>
    ⟨⟨p, mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hp0)⟩, ?_⟩
  simp [Submonoid.smul_def, CharP.cast_eq_zero]

section CommRing

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
  {φ ψ : FreeMetabelianGroup n →* FreeMetabelianGroup n} {χ : FreeMetabelianGroup n →* Rˣ}

/-- A crossed homomorphism vanishing on the image of `φ` is zero if the matrix of the dual crossed
homomorphisms at the images of the generators has a left inverse. -/
private lemma eq_zero_of_matrix {δ : Fin n → FreeMetabelianGroup n → R}
    {E : Matrix (Fin n) (Fin n) R} (hE : E * Matrix.of (fun i j => δ j (φ (gen i))) = 1)
    {d : FreeMetabelianGroup n → V} (hδ : ∀ g, d g = ∑ j, δ j g • d (gen j))
    (hφd : ∀ g, d (φ g) = 0) : d = 0 := by
  have h (m : Fin n) : d (gen m) = 0 := calc
    d (gen m) = ∑ j, (E * Matrix.of fun i j => δ j (φ (gen i))) m j • d (gen j) := by
      simp [hE, Matrix.one_apply]
    _ = ∑ i, E m i • d (φ (gen i)) := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul, mul_smul, hδ (φ _),
        Finset.smul_sum]
      exact Finset.sum_comm
    _ = 0 := by simp [hφd]
  exact funext fun g => (hδ g).trans (Finset.sum_eq_zero fun j _ => by rw [h j, smul_zero])

/-- Let `R` be a ring of finite type over the integers that is additively generated by the character
values on the image of a primitivity-preserving endomorphism. Then only the zero crossed
homomorphism to an `R`-module vanishes on that image. -/
private lemma eq_zero_of_finiteType [Algebra ℤ R] [Algebra.FiniteType ℤ R]
    (hφ : ∀ y, IsPrimitive y → IsPrimitive (φ y))
    (hR : AddSubgroup.closure (Set.range fun g => (χ (φ g) : R)) = ⊤)
    {d : FreeMetabelianGroup n → V} (hd : IsCrossedHom χ d) (hφd : ∀ g, d (φ g) = 0) : d = 0 := by
  obtain ⟨δ, hδ, hδ1, hδd⟩ := exists_dual χ
  let J : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => δ j (φ (gen i))
  suffices hJ : IsUnit J.det from
    eq_zero_of_matrix (Matrix.nonsing_inv_mul J hJ) (hδd hd) hφd
  -- Otherwise `J` is singular modulo a maximal ideal, whose residue field is finite.
  by_contra h
  obtain ⟨m, hm, hJm⟩ := exists_max_ideal_of_mem_nonunits h
  let _ := Ideal.Quotient.field m
  let π := Ideal.Quotient.mk m
  have : Algebra.FiniteType ℤ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
  have := finite_of_finiteType_int (R ⧸ m)
  obtain ⟨u, hu, hJu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    ((RingHom.map_det π J).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hJm))
  let χm : FreeMetabelianGroup n →* (R ⧸ m)ˣ := (Units.map π.toMonoidHom).comp χ
  have hc : IsCrossedHom χm fun g => ∑ j, π (δ j g) * u j := fun g h => by
    simp [χm, hδ _ g h, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc,
      Units.smul_def]
  have h0 := eq_zero_of_finite hφ ?_ hc (congrFun (IsCrossedHom.eq_of_closure (χ := χm.comp φ)
    (d' := 0) (fun g h => by simpa using hc (φ g) (φ h)) (fun _ _ => by simp) closure_range_gen
    (by rintro _ ⟨i, rfl⟩; exact congrFun hJu i)))
  · exact hu (funext fun i => by simpa [hδ1] using congrFun h0 (gen i))
  · rw [show (Set.range fun g => (χm (φ g) : R ⧸ m)) =
      π.toAddMonoidHom '' Set.range fun g => (χ (φ g) : R)
      from Set.range_comp π fun g => (χ (φ g) : R), ← AddMonoidHom.map_closure, hR]
    exact AddSubgroup.map_top_of_surjective _ Ideal.Quotient.mk_surjective

/-- Only the zero crossed homomorphism vanishes on the image of a right inverse `ψ` of `φ`, if `ψ`
is also a left inverse of `φ` up to elements of trivial character. -/
private lemma eq_zero_of_rightInverse (h : ∀ g, φ (ψ g) = g) (hχ : ∀ g, χ (ψ (φ g)) = χ g)
    {d : FreeMetabelianGroup n → V} (hd : IsCrossedHom χ d) (hψd : ∀ g, d (ψ g) = 0) : d = 0 := by
  obtain ⟨δ, -, -, hδd⟩ := exists_dual χ
  obtain ⟨ε, hε, hε1, -⟩ := exists_dual (χ.comp ψ)
  refine eq_zero_of_matrix (φ := ψ) (E := Matrix.of fun j m => ε m (φ (gen j)))
    (mul_eq_one_comm.mp ?_) (hδd hd) hψd
  ext i m
  have hc : IsCrossedHom χ fun g => ε m (φ g) := fun g g' => by simp [hε m (φ g) (φ g'), hχ]
  simpa [Matrix.mul_apply, h, hε1, Matrix.one_apply] using (hδd hc (ψ (gen i))).symm

end CommRing

/-! ### Surjectivity -/

/-- The action of `G` on the integral group ring of its abelianization. -/
private noncomputable def groupRingChar (G : Type) [Group G] :
    G →* (MonoidAlgebra ℤ (Group.Abelianization G))ˣ :=
  ((MonoidAlgebra.of ℤ (Group.Abelianization G)).comp Group.Abelianization.of).toHomUnits

private lemma groupRingChar_eq_one {G : Type} [Group G] {t : G} (ht : t ∈ commutator G) :
    groupRingChar G t = 1 :=
  Group.Abelianization.commutator_le_ker _ ht

private lemma closure_range_groupRingChar (G : Type) [Group G] :
    AddSubgroup.closure (Set.range fun g => (groupRingChar G g :
      MonoidAlgebra ℤ (Group.Abelianization G))) = ⊤ := by
  refine eq_top_iff.mpr fun r _ => ?_
  induction r using MonoidAlgebra.induction_on with
  | of a =>
    obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of G a
    exact AddSubgroup.subset_closure ⟨g, rfl⟩
  | add r s hr hs => exact add_mem (hr trivial) (hs trivial)
  | smul k r hr => exact zsmul_mem (hr trivial) k

/-- An endomorphism of a metabelian group is surjective if only the zero homomorphism to an abelian
group vanishes on its image and, once the image and the derived subgroup generate the group, only
the zero crossed homomorphism to a module over the integral group ring of the abelianization
does. -/
private lemma surjective_of_isCrossedHom {G : Type} [Group G]
    (hG : Subgroup.derivedSeries G 2 = ⊥) (ψ : G →* G)
    (h₁ : ∀ {V : Type} [AddCommGroup V] {d : G → V}, IsCrossedHom (1 : G →* ℤˣ) d →
      (∀ g, d (ψ g) = 0) → d = 0)
    (h₂ : ψ.range ⊔ commutator G = ⊤ → ∀ {V : Type} [AddCommGroup V]
      [Module (MonoidAlgebra ℤ (Group.Abelianization G)) V] {d : G → V},
      IsCrossedHom (groupRingChar G) d → (∀ g, d (ψ g) = 0) → d = 0) :
    Function.Surjective ψ := by
  have hsup : ψ.range ⊔ commutator G = ⊤ := by
    have h := h₁ (V := Additive (Group.Abelianization G ⧸ ψ.range.map Group.Abelianization.of))
      (d := fun g => Additive.ofMul (QuotientGroup.mk (Group.Abelianization.of g)))
      (fun g h => by simp) fun g => congrArg Additive.ofMul
        ((QuotientGroup.eq_one_iff _).mpr ⟨ψ g, ⟨g, rfl⟩, rfl⟩)
    refine eq_top_iff.mpr fun g _ => ?_
    rw [← Group.Abelianization.ker_of, ← Subgroup.comap_map_eq]
    exact Subgroup.mem_comap.mpr
      ((QuotientGroup.eq_one_iff _).mp (congrArg Additive.toMul (congrFun h g)))
  -- The derived subgroup is a module over the integral group ring of the abelianization.
  let D := commutator G
  let _ : CommGroup D := { (inferInstance : Group D) with
    mul_comm := fun a b => Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hG ▸ Subgroup.commutator_mem_commutator a.2 b.2))) }
  let conj : G →* Module.End ℤ (Additive D) :=
    { toFun := fun g =>
        (MonoidHom.toAdditive (MulAut.conjNormal (H := D) g).toMonoidHom).toIntLinearMap
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp }
  let ρ : Representation ℤ (Group.Abelianization G) (Additive D) :=
    QuotientGroup.lift D conj fun t ht => LinearMap.ext fun m => Subtype.ext <| by
      have h : t * (m.toMul : G) = m.toMul * t := congrArg Subtype.val (mul_comm ⟨t, ht⟩ m.toMul)
      change t * (m.toMul : G) * t⁻¹ = m.toMul
      rw [h, mul_inv_cancel_right]
  -- Each `g` is `t g * h` with `t g` in the derived subgroup and `h` in the image of `ψ`.
  have hsplit (g : G) : ∃ t : D, (t : G)⁻¹ * g ∈ ψ.range := by
    obtain ⟨h, hh, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
    refine ⟨⟨h * t * h⁻¹, (inferInstance : D.Normal).conj_mem t ht h⟩, ?_⟩
    simpa [mul_assoc] using hh
  choose t ht using hsplit
  let N : Submodule (MonoidAlgebra ℤ (Group.Abelianization G)) ρ.asModule :=
    { carrier := {m | ((ρ.asModuleEquiv m).toMul : G) ∈ ψ.range}
      zero_mem' := ψ.range.one_mem
      add_mem' := fun ha hb => ψ.range.mul_mem ha hb
      smul_mem' := fun r m hm => by
        induction r using MonoidAlgebra.induction_on with
        | of a =>
          obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of G a
          have hg : Group.Abelianization.of g = Group.Abelianization.of ((t g : G)⁻¹ * g) := by
            rw [map_mul, show Group.Abelianization.of (t g : G)⁻¹ = 1 from
              (QuotientGroup.eq_one_iff _).mpr (inv_mem (t g).2), one_mul]
          rw [Set.mem_ofPred_eq, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_of, hg]
          exact ψ.range.mul_mem (ψ.range.mul_mem (ht g) hm) (ψ.range.inv_mem (ht g))
        | add r s hr hs => rw [add_smul]; exact ψ.range.mul_mem hr hs
        | smul k r hr => rw [smul_assoc]; exact ψ.range.zpow_mem hr k }
  -- Modulo the image of `ψ`, the first factor is a crossed homomorphism.
  let d : G → ρ.asModule ⧸ N := fun g => N.mkQ (ρ.asModuleEquiv.symm (Additive.ofMul (t g)))
  have hd_eq {g : G} {s : D} (hs : (s : G)⁻¹ * g ∈ ψ.range) :
      d g = N.mkQ (ρ.asModuleEquiv.symm (Additive.ofMul s)) := by
    have h : ((s⁻¹ * t g : D) : G) ∈ ψ.range := by
      simpa [mul_assoc] using mul_mem hs (inv_mem (ht g))
    rw [mul_comm] at h
    refine (Submodule.Quotient.eq N).mpr ?_
    rw [sub_eq_add_neg]
    exact h
  have hd : IsCrossedHom (groupRingChar G) d := fun g g' => by
    rw [hd_eq (g := g * g') (s := MulAut.conjNormal g (t g') * t g)
      (by simpa [mul_assoc] using mul_mem (ht g) (ht g')), ofMul_mul, map_add, map_add, add_comm]
    congr 1
    exact congrArg N.mkQ (ρ.asModuleEquiv_symm_map_rho (Group.Abelianization.of g) _)
  have hd0 := h₂ hsup hd fun g => (hd_eq (s := 1) (by simp)).trans (map_zero N.mkQ)
  rw [← MonoidHom.range_eq_top, ← top_le_iff, ← hsup, sup_le_iff]
  exact ⟨le_rfl, fun a ha => (Submodule.Quotient.mk_eq_zero N).mp
    ((hd_eq (g := a) (s := ⟨a, ha⟩) (by simp)).symm.trans (congrFun hd0 a))⟩

/--
**Primitive-preserving endomorphisms of free metabelian groups are automorphisms.** Let $n$ be a
natural number and let $\varphi$ be an endomorphism of the free metabelian group $M_n$ of rank $n$.
If $\varphi(y)$ is primitive for each primitive $y \in M_n$, then $\varphi$ is bijective, and so it
is an automorphism of $M_n$. This gives a Lean proof of the statement below, which answers Kourovka
Problem 14.85 positively.

A positive answer is claimed in Ionin & Semidetnov 2026 (arXiv:2608.29219).

Source: V. Ionin and A. Semidetnov, On some more problems from the Kourovka Notebook, preprint,
arXiv:2608.29219 (2026), Section 1, Answer 1.2: every primitive-preserving endomorphism of M_n is an
automorphism (the abstract states that the solutions were found with the assistance of large
language models and checked by the authors). The question is
Kourovka Notebook, 21st issue, Problem 14.85 (not read; unverified).
-/
public theorem primitivePreservingEndomorphismIsAutomorphism_holds :
    primitivePreservingEndomorphismIsAutomorphism := by
  intro n φ hφ
  have hsurj : Function.Surjective φ := by
    refine surjective_of_isCrossedHom derivedSeries_two φ
      (fun hd hφd => eq_zero_of_finiteType hφ (by simp) hd hφd)
      (fun hsup _ _ _ _ hd hφd => ?_)
    have : Group.FG (Group.Abelianization (FreeMetabelianGroup n)) :=
      Group.fg_of_surjective (Group.Abelianization.surjective_of _)
    refine eq_zero_of_finiteType hφ (top_le_iff.mp
      ((closure_range_groupRingChar _).symm.le.trans (AddSubgroup.closure_mono ?_))) hd hφd
    rintro _ ⟨g, rfl⟩
    obtain ⟨_, ⟨h, rfl⟩, t, ht, rfl⟩ :=
      Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
    exact ⟨h, by simp [groupRingChar_eq_one ht]⟩
  -- A right inverse of `φ` is surjective by the same criterion, so `φ` is injective.
  choose f hf using fun i => hsurj (gen i)
  obtain ⟨ψ, hψ⟩ := exists_hom derivedSeries_two f
  have hφψ (g : FreeMetabelianGroup n) : φ (ψ g) = g :=
    DFunLike.congr_fun (hom_ext_gen (F := φ.comp ψ) (F' := MonoidHom.id _)
      fun i => by simp [hψ, hf]) g
  have hψsurj : Function.Surjective ψ := by
    refine surjective_of_isCrossedHom derivedSeries_two ψ
      (fun hd hψd => eq_zero_of_rightInverse hφψ (fun _ => rfl) hd hψd)
      (fun hsup _ _ _ _ hd hψd => eq_zero_of_rightInverse hφψ (fun g => ?_) hd hψd)
    obtain ⟨_, ⟨h, rfl⟩, t, ht, rfl⟩ :=
      Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
    have ht' : groupRingChar _ (ψ (φ t)) = 1 :=
      Group.Abelianization.commutator_le_ker ((groupRingChar _).comp (ψ.comp φ)) ht
    simp [groupRingChar_eq_one ht, ht', hφψ]
  exact ⟨((Function.LeftInverse.rightInverse_of_surjective hφψ hψsurj)).injective, hsurj⟩

end MathlibExt.GroupTheory.FreeMetabelianPrimitivePreservingKourovka14Problem85Wanted
