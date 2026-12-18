/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import MathlibExt.GroupTheory.UnitriangularSylow

/-!
# Complete flags: adapted bases and Sylow subgroups

A complete flag of a vector space $W$ of finite dimension $n$ over a field $K$ is a chain of
subspaces $0 = V_0 \subseteq V_1 \subseteq \cdots \subseteq V_n = W$ with $\dim V_i = i$,
written here as a monotone family `V : Fin (n + 1) → Submodule K W` with `finrank (V i) = i`.

Choosing a vector of each $V_{i+1}$ outside $V_i$ gives an ordered basis whose first $i$
vectors span $V_i$. In such a basis, the endomorphisms that map every $V_i$ into itself and
induce the identity on every quotient $V_{i+1} / V_i$ are exactly those whose matrix is upper
triangular with all diagonal entries equal to $1$.

Over $\mathbb{F}_p$, the invertible such maps form the group $U(F)$ of the flag $F$. The adapted
basis carries $U(F)$ onto the upper unitriangular matrices, which form a Sylow subgroup of
$\mathrm{GL}_n(\mathbb{F}_p)$ for $p$ (`Matrix.GeneralLinearGroup.upperUnitriangular_sylow`).
Conjugating by $g$ moves $U(F)$ to $U(gF)$, and any two Sylow subgroups for $p$ are conjugate, so
each of them is the group of some complete flag.

## Main results

* `WantedExt.GroupTheory.FlagStabilizersWanted.adaptedBasis_unitriangular`: over
  $\mathbb{F}_p$, a basis adapted to a complete flag exists, and in it the matrices of these
  endomorphisms are exactly the upper unitriangular ones.
* `WantedExt.GroupTheory.FlagStabilizersWanted.sylow_eq_flagUnipotent`: the group $U(F)$ of every
  complete flag $F$ is a Sylow subgroup of $\mathrm{GL}(W)$ for $p$, every such subgroup is one of
  them, and $U(gF) = g\,U(F)\,g^{-1}$.

## References

* [J. S. Milne, *Group Theory* (Example 5.10, p. 81)][milne2025gt]
-/

public section

namespace WantedExt.GroupTheory.FlagStabilizersWanted

open Module

section Helpers

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Each step of a complete flag is a strict inclusion. -/
private lemma flag_castSucc_lt_succ (V : Fin (finrank K W + 1) → Submodule K W)
    (hV : Monotone V) (hdim : ∀ i, finrank K (V i) = i) (i : Fin (finrank K W)) :
    V i.castSucc < V i.succ := by
  refine lt_of_le_of_ne (hV (Fin.castSucc_le_succ i)) fun h => ?_
  have h' := congrArg (fun S : Submodule K W => finrank K S) h
  simp only [hdim, Fin.val_castSucc, Fin.val_succ] at h'
  omega

/-- Vectors chosen in each step of a complete flag span its terms. -/
private lemma span_image_eq_flag [FiniteDimensional K W] (V : Fin (finrank K W + 1) → Submodule K W)
    (hV : Monotone V) (hdim : ∀ i, finrank K (V i) = i) (v : Fin (finrank K W) → W)
    (hv : ∀ i, v i ∈ V i.succ) (hv' : ∀ i, v i ∉ V i.castSucc) (k : Fin (finrank K W + 1)) :
    Submodule.span K (v '' {j | j.val < k.val}) = V k := by
  induction k using Fin.induction with
  | zero =>
    have hempty : {j : Fin (finrank K W) | j.val < (0 : Fin (finrank K W + 1)).val} = ∅ := by
      ext j
      simp
    rw [hempty, Set.image_empty, Submodule.span_empty, eq_comm, ← Submodule.finrank_eq_zero]
    simpa using hdim 0
  | succ i ih =>
    have hset : {j : Fin (finrank K W) | j.val < i.succ.val} =
        insert i {j | j.val < i.castSucc.val} := by
      ext j
      simp only [Fin.val_succ, Fin.val_castSucc, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Fin.ext_iff]
      omega
    rw [hset, Set.image_insert_eq, Submodule.span_insert, ih]
    have hle : K ∙ v i ⊔ V i.castSucc ≤ V i.succ :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv i))
        (hV (Fin.castSucc_le_succ i))
    have hlt : V i.castSucc < K ∙ v i ⊔ V i.castSucc := by
      refine lt_of_le_of_ne le_sup_right fun h => hv' i ?_
      rw [h]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have hrank := Submodule.finrank_lt_finrank_of_lt hlt
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [hdim, Fin.val_succ]
    rw [hdim, Fin.val_castSucc] at hrank
    omega

/-- A complete flag has an adapted basis: its first `i` vectors span the `i`-th term. -/
private lemma exists_basis_flag [FiniteDimensional K W] (V : Fin (finrank K W + 1) → Submodule K W)
    (hV : Monotone V) (hdim : ∀ i, finrank K (V i) = i) :
    ∃ b : Basis (Fin (finrank K W)) K W,
      ∀ i : Fin (finrank K W + 1), V i = Submodule.span K (b '' {j | j.val < i.val}) := by
  have hstep := flag_castSucc_lt_succ V hV hdim
  choose v hv hv' using fun i => IsConcreteLE.exists_of_lt (hstep i)
  have hspan := span_image_eq_flag V hV hdim v hv hv'
  have htop : V (Fin.last _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa using hdim (Fin.last _))
  have hrange : (⊤ : Submodule K W) ≤ Submodule.span K (Set.range v) := by
    rw [← htop, ← hspan (Fin.last _)]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hrange (by simp), fun i => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank, hspan i]

/-- A vector lies in the span of an initial segment of a basis when its coordinates vanish past
that segment. -/
private lemma mem_span_image_iff {n : ℕ} (b : Basis (Fin n) K W) (k : ℕ) (x : W) :
    x ∈ Submodule.span K (b '' {j | j.val < k}) ↔ ∀ j, b.repr x j ≠ 0 → j.val < k := by
  rw [Basis.mem_span_image]
  exact ⟨fun h j hj => h (Finsupp.mem_support_iff.mpr hj),
    fun h j hj => h j (Finsupp.mem_support_iff.mp hj)⟩

end Helpers

/-- **The matrices of flag automorphisms acting trivially on successive quotients.** Let $p$ be a
prime and $W$ a finite-dimensional vector space over $\mathbb{F}_p$ of dimension $n$, and let
$0 = V_0 \subseteq V_1 \subseteq \cdots \subseteq V_n = W$ be a complete flag, with
$\dim V_i = i$. Then there is an ordered basis $e_1, \ldots, e_n$ of $W$ such that
$e_1, \ldots, e_i$ span $V_i$ for every $i$. In this basis, a linear endomorphism $f$ of $W$
maps every $V_i$ into itself and induces the identity on every quotient $V_i / V_{i-1}$ exactly
when its matrix is upper triangular with every diagonal entry equal to $1$.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 5, Example 5.10, p. 81, which
constructs such a basis and identifies the matrices in it. -/
theorem adaptedBasis_unitriangular (p : ℕ) [Fact p.Prime] (W : Type*)
    [AddCommGroup W] [Module (ZMod p) W] [FiniteDimensional (ZMod p) W]
    (V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) (hV : Monotone V)
    (hdim : ∀ i, finrank (ZMod p) (V i) = i) :
    ∃ b : Basis (Fin (finrank (ZMod p) W)) (ZMod p) W,
      (∀ i : Fin (finrank (ZMod p) W + 1),
        V i = Submodule.span (ZMod p) (b '' {j | j.val < i.val})) ∧
      ∀ f : W →ₗ[ZMod p] W,
        ((∀ i, ∀ v ∈ V i, f v ∈ V i) ∧
          ∀ i : Fin (finrank (ZMod p) W), ∀ v ∈ V i.succ, f v - v ∈ V i.castSucc) ↔
        ((LinearMap.toMatrix b b f).IsUpperTriangular ∧ ∀ i, LinearMap.toMatrix b b f i i = 1) := by
  obtain ⟨b, hb⟩ := exists_basis_flag V hV hdim
  refine ⟨b, hb, fun f => ?_⟩
  have hmem : ∀ (k : Fin (finrank (ZMod p) W + 1)) (x : W),
      x ∈ V k ↔ ∀ j, b.repr x j ≠ 0 → j.val < k.val := fun k x => by
    rw [hb k, mem_span_image_iff]
  have hbasis : ∀ j : Fin (finrank (ZMod p) W), b j ∈ V j.succ := fun j => by
    rw [hmem]
    intro l hl
    rw [Basis.repr_self, Finsupp.single_apply] at hl
    split_ifs at hl with h
    · simp [← h]
    · exact absurd rfl hl
  constructor
  · rintro ⟨hpres, hquot⟩
    refine ⟨fun i j hji => ?_, fun i => ?_⟩
    · rw [LinearMap.toMatrix_apply]
      by_contra hne
      have h := (hmem j.succ (f (b j))).mp (hpres _ _ (hbasis j)) i hne
      have hji' : j.val < i.val := hji
      rw [Fin.val_succ] at h
      omega
    · rw [LinearMap.toMatrix_apply]
      have h := (hmem i.castSucc _).mp (hquot i (b i) (hbasis i)) i
      rw [map_sub, Basis.repr_self, Finsupp.sub_apply, Finsupp.single_eq_same,
        Fin.val_castSucc] at h
      by_contra hne
      exact absurd (h (sub_ne_zero.mpr hne)) (lt_irrefl _)
  · rintro ⟨htri, hdiag⟩
    have hcol : ∀ i j : Fin (finrank (ZMod p) W), b.repr (f (b j)) i ≠ 0 → i ≤ j :=
      fun i j h => by
        by_contra hlt
        exact h (by simpa [LinearMap.toMatrix_apply] using htri (not_le.mp hlt))
    refine ⟨fun k v hv => ?_, fun i v hv => ?_⟩
    · rw [hb k] at hv ⊢
      refine Submodule.span_induction (p := fun v _ => f v ∈ Submodule.span (ZMod p)
        (b '' {j | j.val < k.val})) ?_ (by simp) (fun x y _ _ hx hy => ?_)
        (fun a x _ hx => ?_) hv
      · rintro _ ⟨j, hj, rfl⟩
        rw [mem_span_image_iff]
        intro l hl
        exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (hcol l j hl)) hj
      · rw [map_add]
        exact add_mem hx hy
      · rw [map_smul]
        exact Submodule.smul_mem _ a hx
    · rw [hb i.succ] at hv
      rw [hb i.castSucc]
      refine Submodule.span_induction (p := fun v _ => f v - v ∈ Submodule.span (ZMod p)
        (b '' {j | j.val < i.castSucc.val})) ?_ (by simp) (fun x y _ _ hx hy => ?_)
        (fun a x _ hx => ?_) hv
      · rintro _ ⟨j, hj, rfl⟩
        rw [mem_span_image_iff]
        intro l hl
        rw [map_sub, Basis.repr_self, Finsupp.sub_apply, Finsupp.single_apply] at hl
        have hlj : l ≤ j := by
          by_contra hlt
          have hjl : j ≠ l := fun h => hlt (h ▸ le_refl _)
          simp only [hjl, ↓reduceIte, sub_zero] at hl
          exact hlt (hcol l j hl)
        have hne : l ≠ j := by
          rintro rfl
          have hd := hdiag l
          rw [LinearMap.toMatrix_apply] at hd
          simp [hd] at hl
        simp only [Set.mem_ofPred_eq, Fin.val_succ] at hj
        rw [Fin.val_castSucc]
        have := Fin.lt_def.mp (lt_of_le_of_ne hlj hne)
        omega
      · rw [map_add, add_sub_add_comm]
        exact add_mem hx hy
      · rw [map_smul, ← smul_sub]
        exact Submodule.smul_mem _ a hx


section SylowHelpers

variable {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

/-- A vector lies in the image of a subspace under an invertible map exactly when its image under
the inverse lies in the subspace. -/
private lemma mem_map_units_iff (g : LinearMap.GeneralLinearGroup (ZMod p) W)
    (S : Submodule (ZMod p) W) (y : W) :
    y ∈ S.map (g : W →ₗ[ZMod p] W) ↔
      ((g⁻¹ : LinearMap.GeneralLinearGroup (ZMod p) W) : W →ₗ[ZMod p] W) y ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_apply_eq_self]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_apply_eq_self]

/-- The images of a complete flag under an invertible map form a complete flag. -/
private lemma isFlag_map (V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) (hV : Monotone V)
    (hdim : ∀ i, finrank (ZMod p) (V i) = i) (g : LinearMap.GeneralLinearGroup (ZMod p) W) :
    Monotone (fun i => (V i).map (g : W →ₗ[ZMod p] W)) ∧
      ∀ i, finrank (ZMod p) ((V i).map (g : W →ₗ[ZMod p] W)) = i := by
  refine ⟨fun i j hij => Submodule.map_mono (hV hij), fun i => ?_⟩
  rw [← LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap, LinearEquiv.finrank_map_eq,
    hdim]

/-- The spans of the initial segments of a basis form a complete flag. -/
private lemma exists_flag [FiniteDimensional (ZMod p) W] :
    ∃ V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W,
      Monotone V ∧ ∀ i, finrank (ZMod p) (V i) = i := by
  let b := Module.finBasis (ZMod p) W
  refine ⟨fun i => Submodule.span (ZMod p) (b '' {j | j.val < i.val}), fun i k hik =>
    Submodule.span_mono (Set.image_mono fun j (hj : j.val < i.val) =>
      (lt_of_lt_of_le hj hik : j.val < k.val)), fun i => ?_⟩
  have hli := b.linearIndependent.comp (Subtype.val : {j : Fin (finrank (ZMod p) W) //
    j.val < i.val} → Fin (finrank (ZMod p) W)) Subtype.val_injective
  have h := finrank_span_eq_card hli
  rw [Fintype.card_fin_lt_of_le (Nat.lt_succ_iff.mp i.isLt)] at h
  change finrank (ZMod p) (Submodule.span (ZMod p) (b '' {j | j.val < i.val})) = i
  have hrange : b '' {j | j.val < i.val} = Set.range (b ∘ (Subtype.val :
      {j : Fin (finrank (ZMod p) W) // j.val < i.val} → Fin (finrank (ZMod p) W))) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨j, hj, rfl⟩
  rw [hrange, h]

end SylowHelpers

/-- **Sylow $p$-subgroups of $\mathrm{GL}(V)$ from complete flags.** Let $p$ be a prime and $W$ a
finite-dimensional vector space over $\mathbb{F}_p$ of dimension $n$. For a complete flag
$F = (V_i)_{0 \le i \le n}$ of $W$ (monotone, with $\dim V_i = i$), let $U(F)$ be the set of
$g \in \mathrm{GL}(W)$ that map every $V_i$ into itself and induce the identity on every quotient
$V_i / V_{i-1}$. Then every $U(F)$ is a Sylow $p$-subgroup of $\mathrm{GL}(W)$, every Sylow
$p$-subgroup is $U(F)$ for some complete flag $F$, and for $g \in \mathrm{GL}(W)$, writing $gF$
for the flag of images $g(V_i)$, $U(gF) = g\,U(F)\,g^{-1}$.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 5, Example 5.10, p. 81, which shows
that the groups $U(F)$ are Sylow $p$-subgroups, that $U(gF) = g\,U(F)\,g^{-1}$, and that the
Sylow $p$-subgroups are precisely these groups. -/
theorem sylow_eq_flagUnipotent (p : ℕ) [Fact p.Prime] (W : Type*)
    [AddCommGroup W] [Module (ZMod p) W] [FiniteDimensional (ZMod p) W] :
    let IsFlag : (Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) → Prop :=
      fun V => Monotone V ∧ ∀ i, finrank (ZMod p) (V i) = i
    let U : (Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) →
        Set (LinearMap.GeneralLinearGroup (ZMod p) W) :=
      fun V => {g | (∀ i, ∀ v ∈ V i, (g : W →ₗ[ZMod p] W) v ∈ V i) ∧
        ∀ i : Fin (finrank (ZMod p) W), ∀ v ∈ V i.succ,
          (g : W →ₗ[ZMod p] W) v - v ∈ V i.castSucc}
    (∀ V, IsFlag V → ∃ P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W),
        (P : Set (LinearMap.GeneralLinearGroup (ZMod p) W)) = U V) ∧
      (∀ P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W), ∃ V, IsFlag V ∧
        (P : Set (LinearMap.GeneralLinearGroup (ZMod p) W)) = U V) ∧
      ∀ (g : LinearMap.GeneralLinearGroup (ZMod p) W) V, IsFlag V →
        U (fun i => (V i).map (g : W →ₗ[ZMod p] W)) = {x | ∃ h ∈ U V, x = g * h * g⁻¹} := by
  intro IsFlag U
  have hinv : ∀ (g : LinearMap.GeneralLinearGroup (ZMod p) W) (w : W),
      ((g⁻¹ : LinearMap.GeneralLinearGroup (ZMod p) W) : W →ₗ[ZMod p] W)
        ((g : W →ₗ[ZMod p] W) w) = w := fun g w => by
    rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_apply_eq_self]
  have hinv' : ∀ (g : LinearMap.GeneralLinearGroup (ZMod p) W) (w : W),
      (g : W →ₗ[ZMod p] W)
        (((g⁻¹ : LinearMap.GeneralLinearGroup (ZMod p) W) : W →ₗ[ZMod p] W) w) = w :=
    fun g w => by
      rw [← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        one_apply_eq_self]
  have hconj : ∀ (g : LinearMap.GeneralLinearGroup (ZMod p) W) V, IsFlag V →
      U (fun i => (V i).map (g : W →ₗ[ZMod p] W)) = {x | ∃ h ∈ U V, x = g * h * g⁻¹} := by
    intro g V _
    ext x
    simp only [U, Set.mem_ofPred_eq, mem_map_units_iff]
    constructor
    · rintro ⟨hpres, hquot⟩
      refine ⟨g⁻¹ * x * g, ⟨fun i v hv => ?_, fun i v hv => ?_⟩, by group⟩
      · have h := hpres i ((g : W →ₗ[ZMod p] W) v) (by rwa [hinv])
        simpa only [Units.val_mul, mul_apply_eq_comp] using h
      · have h := hquot i ((g : W →ₗ[ZMod p] W) v) (by rwa [hinv])
        rw [map_sub, hinv] at h
        simpa only [Units.val_mul, mul_apply_eq_comp] using h
    · rintro ⟨h, ⟨hpres, hquot⟩, rfl⟩
      refine ⟨fun i v hv => ?_, fun i v hv => ?_⟩
      · simp only [Units.val_mul, mul_apply_eq_comp, hinv]
        exact hpres i _ hv
      · simp only [Units.val_mul, mul_apply_eq_comp, map_sub, hinv]
        exact hquot i _ hv
  have : Finite (W →ₗ[ZMod p] W) := Module.finite_of_finite (ZMod p)
  have hsylow : ∀ V, IsFlag V → ∃ P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W),
      (P : Set (LinearMap.GeneralLinearGroup (ZMod p) W)) = U V := by
    rintro V ⟨hV, hdim⟩
    obtain ⟨b, -, hb⟩ := adaptedBasis_unitriangular p W V hV hdim
    let φ : LinearMap.GeneralLinearGroup (ZMod p) W ≃* GL (Fin (finrank (ZMod p) W)) (ZMod p) :=
      Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv
    let H : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) W) :=
      (Matrix.GeneralLinearGroup.upperUnitriangular p (finrank (ZMod p) W)).map
        φ.symm.toMonoidHom
    obtain ⟨-, hfac, hcardU, -⟩ :=
      Matrix.GeneralLinearGroup.upperUnitriangular_sylow p (finrank (ZMod p) W)
    have hcard : Nat.card H =
        p ^ (Nat.card (LinearMap.GeneralLinearGroup (ZMod p) W)).factorization p := by
      rw [show Nat.card H = Nat.card ((Matrix.GeneralLinearGroup.upperUnitriangular p
          (finrank (ZMod p) W)).map φ.symm.toMonoidHom) from rfl,
        Subgroup.card_map_of_injective (f := φ.symm.toMonoidHom) φ.symm.injective, hcardU,
        Nat.card_congr φ.toEquiv, hfac]
    refine ⟨Sylow.ofCard H hcard, ?_⟩
    ext g
    change g ∈ H ↔ g ∈ U V
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm,
      Matrix.GeneralLinearGroup.mem_upperUnitriangular]
    exact (hb g).symm
  refine ⟨hsylow, fun P => ?_, hconj⟩
  obtain ⟨V₀, hV₀⟩ := exists_flag (p := p) (W := W)
  obtain ⟨P₀, hP₀⟩ := hsylow V₀ hV₀
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (LinearMap.GeneralLinearGroup (ZMod p) W) P₀ P
  refine ⟨fun i => (V₀ i).map (g : W →ₗ[ZMod p] W), isFlag_map V₀ hV₀.1 hV₀.2 g, ?_⟩
  rw [hconj g V₀ hV₀, Sylow.coe_smul, hP₀]
  ext x
  simp only [Set.mem_smul_set, MulAut.smul_def, MulAut.conj_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩

end WantedExt.GroupTheory.FlagStabilizersWanted
