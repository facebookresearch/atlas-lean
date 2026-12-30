/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.LocalProjector
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.BlockTrace
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Characters

/-!
# Odd and even columns of the principal block

The translates of the regular character recover every entry of the interpolating operator.
The character formula for those entries implies that the operator is an idempotent and
commutes with all left-right translations.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open Matrix BurnsidePaqb

private abbrev O := integralClosure ℤ ℂ

/-- **Coefficient maps for the local group algebra.** Let $O$ be the ring of algebraic integers
in $\mathbb C$ and $I$ a maximal ideal. Then $O_I$ embeds into $\mathbb C$ over $O$ and admits
a ring homomorphism into $O/I$. No residue characteristic is prescribed.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2, coefficient rings)][breuerCTBlocks]. -/
public theorem block_local_maps (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] :
    ∃ j : Localization.AtPrime I →+* ℂ, Function.Injective j ∧
      (∀ o : integralClosure ℤ ℂ, j (algebraMap _ _ o) = (o : ℂ)) ∧
      Nonempty (Localization.AtPrime I →+* (integralClosure ℤ ℂ) ⧸ I) := by
  let R := Localization.AtPrime I
  let f : O →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  have hf (s : I.primeCompl) : IsUnit (f s) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hz : (s : O) = 0 := Subtype.ext h
    exact s.property (hz ▸ I.zero_mem)
  let j : R →+* ℂ := IsLocalization.lift hf
  have hinj : Function.Injective j := by
    apply (IsLocalization.lift_injective_iff hf).mpr
    intro x y
    rw [(IsLocalization.injective R I.primeCompl_le_nonZeroDivisors).eq_iff]
    exact Subtype.coe_injective.eq_iff.symm
  let residueField : Field (O ⧸ I) := Ideal.Quotient.field I
  have hr : ∀ s : I.primeCompl, IsUnit (Ideal.Quotient.mk I s) := fun s ↦
    isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp s.property)
  exact ⟨j, hinj, fun o ↦ IsLocalization.lift_eq hf o, ⟨IsLocalization.lift hr⟩⟩

private def Acts {G : Type} [Group G] [Fintype G] (U : Matrix G G ℂ) (f : Irr G → ℂ) :=
  ∀ (c : Irr G) (b : G), U *ᵥ (fun x ↦ Irr.charFun G c (x * b)) =
    f c • (fun x ↦ Irr.charFun G c (x * b))

private theorem regular_delta {G : Type} [Group G] [Fintype G] [DecidableEq G] (b : G) :
    (Fintype.card G : ℂ) • Pi.single b (1 : ℂ) =
      ∑ c : Irr G, Irr.charFun G c 1 • (fun x ↦ Irr.charFun G c (x * b⁻¹)) := by
  funext x
  by_cases hx : x = b
  · subst x
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      mul_inv_cancel, ← sq] using (sum_deg_sq G).symm
  · simpa only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne hx, smul_eq_mul, mul_zero] using
      (regular_character_vanishes G (x * b⁻¹) (mt mul_inv_eq_one.mp hx)).symm

private theorem entry_of_acts {G : Type} [Group G] [Fintype G] {U : Matrix G G ℂ} {f : Irr G → ℂ}
    (h : Acts U f) (a b : G) : (Fintype.card G : ℂ) * U a b =
      ∑ c : Irr G, Irr.charFun G c 1 * f c * Irr.charFun G c (a * b⁻¹) := by
  classical
  have he := congrFun (congrArg (U *ᵥ ·) (regular_delta b)) a
  simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.mulVec_sum, h _ _,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_assoc] at he ⊢
  exact he

private theorem unique_of_acts {G : Type} [Group G] [Fintype G] {A B : Matrix G G ℂ}
    {f : Irr G → ℂ} (hA : Acts A f) (hB : Acts B f) : A = B := by
  ext i j
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    ((entry_of_acts hA i j).trans (entry_of_acts hB i j).symm)

open Classical in
/-- **Recovering a projector from its action on character translates.** Let $G$ be finite and let
$R$ be a commutative ring embedded in $\mathbb C$. Suppose a matrix $E$ over $R$ fixes every
translate of every character in a set $B$ of ordinary irreducibles, and kills all translates of
the other irreducibles. Then $E$ is idempotent and its $(a,b)$ entry, multiplied by $|G|$, is
$\sum_{\chi\in B}\chi(1)\chi(ab^{-1})$ under the embedding. Either $B$ or its complement can
be empty.

Source: [T. Breuer, *Blocks of Character Tables*
(§3.3-13, idempotent coefficients)][breuerCTBlocks]. -/
public theorem projector_of_translate_action {G R : Type} [Group G] [Fintype G] [CommRing R]
    (j : R →+* ℂ) (hji : Function.Injective j) (B : Finset (Irr G)) (E : Matrix G G R)
    (hE : ∀ (c : Irr G) (b : G), j.mapMatrix E *ᵥ (fun x ↦ Irr.charFun G c (x * b)) =
      if c ∈ B then (fun x ↦ Irr.charFun G c (x * b)) else 0) :
    E * E = E ∧ ∀ a b : G, (Fintype.card G : ℂ) * j (E a b) =
      ∑ c ∈ B, Irr.charFun G c 1 * Irr.charFun G c (a * b⁻¹) := by
  classical
  let f (c : Irr G) : ℂ := if c ∈ B then 1 else 0
  have hspec : Acts (j.mapMatrix E) f := by
    intro c b
    rw [hE]
    by_cases hc : c ∈ B <;> simp [f, hc]
  constructor
  · apply Matrix.map_injective hji
    change j.mapMatrix (E * E) = j.mapMatrix E
    apply unique_of_acts _ hspec
    intro c b
    rw [map_mul, ← mulVec_mulVec, hspec, mulVec_smul, hspec, smul_smul]
    by_cases hc : c ∈ B <;> simp [f, hc]
  · intro a b
    have he := entry_of_acts hspec a b
    simpa [f, mul_ite, ite_mul, Finset.sum_ite_mem] using he

open Classical in
/-- **Matrix of the principal congruence projector.** For a finite group $G$ and a maximal ideal
$I$ of the complex algebraic integers $O$, the localization $O_I$ embeds in $\mathbb C$ extending
inclusion of $O$. There exists an idempotent matrix $E$ indexed by $G$ over $O_I$ such that
$|G|E_{ab}=\sum_{\chi\in B}\chi(1)\chi(ab^{-1})$ for all $a,b\in G$, with entries viewed through
this embedding. Here $B$ consists of the irreducible ordinary characters congruent to the trivial
character on all class sums modulo $I$. The statement includes the trivial group.

Source: [T. Breuer, *Blocks of Character Tables* (§§3.1–3.2, block idempotents)][breuerCTBlocks]. -/
public theorem exists_principal_matrix {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] :
    ∃ j : Localization.AtPrime I →+* ℂ, Function.Injective j ∧
      (∀ o : integralClosure ℤ ℂ, j (algebraMap _ _ o) = (o : ℂ)) ∧
      ∃ E : Matrix G G (Localization.AtPrime I), E * E = E ∧ ∀ a b : G,
        (Fintype.card G : ℂ) * j (E a b) = ∑ c ∈ principalCongruenceClass G I,
          Irr.charFun G c 1 * Irr.charFun G c (a * b⁻¹) := by
  classical
  obtain ⟨j, hji, hj, _⟩ := block_local_maps I
  obtain ⟨E, hE⟩ := exists_local_spectrum (G := G) I j hj
  exact ⟨j, hji, hj, E, projector_of_translate_action j hji _ E hE⟩

private lemma chi_mul_swap {G : Type} [Group G] (c : Irr G) (x y : G) :
    Irr.charFun G c (x * y) = Irr.charFun G c (y * x) := by
  simp only [Irr.charFun_eq_repBundle_char, Representation.char_mul_comm _ x y]

/-- **Translation symmetry of block coefficient matrices.** In a finite group $G$, let the
entries of a matrix $E$ over $R$ be identified by an embedding into $\mathbb C$ with the ordinary
coefficient formula for a set $B$ of irreducibles. Then $E$ commutes with every left-right
translation $x\mapsto hxg$. The set $B$ need not be a block.

Source: [T. Breuer, *Blocks of Character Tables* (§3.3-13, central idempotents)][breuerCTBlocks]. -/
public theorem commute_of_projector_entries {R G : Type} [CommRing R] [Group G] [Fintype G]
    [DecidableEq G] (j : R →+* ℂ) (hji : Function.Injective j) (E : Matrix G G R)
    (B : Finset (Irr G)) (hentry : ∀ a b : G, (Fintype.card G : ℂ) * j (E a b) =
      ∑ c ∈ B, Irr.charFun G c 1 * Irr.charFun G c (a * b⁻¹)) (h g : G) :
    let σ : Equiv.Perm G := (Equiv.mulLeft h).trans (Equiv.mulRight g)
    Commute (σ.permMatrix R) E := by
  intro σ
  have hsym (y : G) : σ.symm y = h⁻¹ * y * g⁻¹ := by
    apply σ.injective
    rw [σ.apply_symm_apply]
    change y = h * (h⁻¹ * y * g⁻¹) * g
    group
  apply Matrix.ext
  intro x y
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply, id_eq, hsym]
  apply hji
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))
  rw [hentry, hentry]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  change Irr.charFun G c ((h * x * g) * y⁻¹) = Irr.charFun G c (x * (h⁻¹ * y * g⁻¹)⁻¹)
  rw [show h * x * g * y⁻¹ = h * (x * g * y⁻¹) by group, chi_mul_swap c h]
  congr 1
  group

private theorem exists_kernel {G : Type} [Group G] [Fintype G] (I : Ideal O) [I.IsMaximal]
    [I.LiesOver (Ideal.span ({2} : Set ℤ))] : ∃ f : G → G → ℂ,
      (∀ x y, (Fintype.card G : ℂ) * f x y = ∑ c ∈ principalCongruenceClass G I,
        Irr.charFun G c 1 * Irr.charFun G c (x * y⁻¹)) ∧
      ∀ h g : G, Odd (orderOf h) → Even (orderOf g) → ∑ x : G, f x (h⁻¹ * x * g⁻¹) = 0 := by
  classical
  obtain ⟨j, hji, _, E, hE, hentry⟩ := exists_principal_matrix (G := G) I
  obtain ⟨_, _, _, ⟨r⟩⟩ := block_local_maps I
  have h2 : (2 : O) ∈ I := by
    simpa using (Ideal.mem_of_liesOver I (Ideal.span ({2} : Set ℤ)) 2).mp
      (Ideal.mem_span_singleton_self (2 : ℤ))
  have ch : CharP (O ⧸ I) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [Nat.cast_ofNat, map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr h2))
  have cz : CharZero (Localization.AtPrime I) := ⟨fun m n he ↦ Nat.cast_injective (R := ℂ)
    (by simpa only [map_natCast] using congrArg j he)⟩
  refine ⟨fun x y ↦ j (E x y), hentry, ?_⟩
  intro h g hh hg
  let σ : Equiv.Perm G := (Equiv.mulLeft h).trans (Equiv.mulRight g)
  have hsym (y : G) : σ.symm y = h⁻¹ * y * g⁻¹ := by
    apply σ.injective
    rw [σ.apply_symm_apply]
    change y = h * (h⁻¹ * y * g⁻¹) * g
    group
  have hc : Commute (σ.permMatrix _) E := commute_of_projector_entries j hji E _ hentry h g
  have hz := trace_zero_of_odd_even r E hh hg hE hc
  change (E * σ.permMatrix _).trace = 0 at hz
  have hz' : ∑ x : G, E x (h⁻¹ * x * g⁻¹) = 0 := by
    simpa only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Matrix.trace, Matrix.diag,
      Matrix.submatrix_apply, id_eq, hsym] using hz
  simpa only [map_sum, map_zero] using congrArg j hz'

/-- **Averaging conjugates inside a translated class sum.** For any irreducible ordinary
character $\chi$ of a finite group and $g,h,x\in G$, summing $\chi(xux^{-1}h)$ over the class
of $g$ yields its class scalar times $\chi(h)$. The answer is independent of $x$.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1, central characters)][breuerCTBlocks]. -/
public theorem sum_class_cyclic {G : Type} [Group G] [Fintype G] (c : Irr G) (g h x : G) :
    ∑ u ∈ conjClass g, Irr.charFun G c (x * u * x⁻¹ * h) =
      ((conjClass g).card * Irr.charFun G c g / Irr.charFun G c 1) * Irr.charFun G c h := by
  have he (u : G) : Irr.charFun G c (x * u * x⁻¹ * h) = Irr.charFun G c (u * (x⁻¹ * h * x)) := by
    rw [show x * u * x⁻¹ * h = x * (u * x⁻¹ * h) by group, chi_mul_swap c x]
    simp only [mul_assoc]
  have hv : Irr.charFun G c (x⁻¹ * h * x) = Irr.charFun G c h := by
    rw [mul_assoc, chi_mul_swap c x⁻¹, mul_inv_cancel_right]
  simp only [he, sum_charFun_translate, hv]

/-- **Orthogonality of odd and even columns in the principal two-block.** Let $G$ be finite, $h$
of odd order and $g$ of even order. Let $B$ consist of the ordinary irreducible characters whose
central character reduces to the trivial central character modulo a maximal ideal above two in
the complex algebraic integers. Then $\sum_{\chi\in B}\chi(h)\chi(g)=0$. The identity is allowed
as the odd-order element. Inverting $h$ gives the version with its character value conjugated.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§12, Theorem 12.13, equation (12.14))][dade1971simple]. -/
public theorem principal_odd_even_columns {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    {h g : G} (hh : Odd (orderOf h)) (hg : Even (orderOf g)) :
    ∑ c ∈ principalCongruenceClass G I, Irr.charFun G c h * Irr.charFun G c g = 0 := by
  classical
  obtain ⟨f, hf, hzero⟩ := exists_kernel (G := G) I
  let B := principalCongruenceClass G I
  let χ := Irr.charFun G
  have hsum (u : G) (hu : u ∈ conjClass g) :
      ∑ x : G, ∑ c ∈ B, χ c 1 * χ c (x * u * x⁻¹ * h) = 0 := by
    obtain ⟨d, hd⟩ := isConj_iff.mp (mem_conjClass_iff.mp hu)
    have huv : orderOf u = orderOf g := by rw [← hd, ← MulAut.conj_apply, MulEquiv.orderOf_eq]
    have he (x : G) : (∑ c ∈ B, χ c 1 * χ c (x * u * x⁻¹ * h)) =
        (Fintype.card G : ℂ) * f x (h⁻¹ * x * u⁻¹) := by
      simpa only [B, χ, _root_.mul_inv_rev, inv_inv, ← mul_assoc] using (hf x (h⁻¹ * x * u⁻¹)).symm
    rw [Finset.sum_congr rfl (fun x _ ↦ he x), ← Finset.mul_sum, hzero h u hh (huv ▸ hg), mul_zero]
  have hall := Finset.sum_eq_zero hsum
  have hs : ∀ u : G, (∑ x : G, ∑ c ∈ B, χ c 1 * χ c (x * u * x⁻¹ * h)) = _ := fun _ ↦
    Finset.sum_comm
  simp_rw [hs] at hall
  rw [Finset.sum_comm] at hall
  have hs' (c : Irr G) : (∑ u ∈ conjClass g, ∑ x : G, χ c 1 * χ c (x * u * x⁻¹ * h)) =
      (Fintype.card G : ℂ) * ((conjClass g).card * (χ c h * χ c g)) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, show ∀ x : G, (∑ u ∈ conjClass g, χ c (x * u * x⁻¹ * h)) = _ from
      sum_class_cyclic c g h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn : χ c 1 ≠ 0 := by
      let V := (Irr.repBundle G c).val
      have hsimp : CategoryTheory.Simple V := (Irr.repBundle G c).property
      let ρ : Representation ℂ G V := V.ρ
      have hirr : ρ.IsIrreducible := irreducible_of_simple_fdrep_aux G V ρ rfl
      have hV : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
      change Irr.charFun G c 1 ≠ 0
      rw [Irr.charFun_one]
      exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'
    dsimp only [χ] at *
    field_simp
  simp_rw [hs', ← Finset.mul_sum] at hall
  have hc : (conjClass g).card ≠ 0 := Finset.card_ne_zero.mpr ⟨g, mem_conjClass_iff.mpr (.refl g)⟩
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hall).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).resolve_left (Nat.cast_ne_zero.mpr hc)

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
