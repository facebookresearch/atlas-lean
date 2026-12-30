/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.WeightContraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# Cohomology on an étale coordinate chart

First project onto exponent p−1 in the directions of the wedge and zero
elsewhere. The projection kills boundaries. Replacing each coordinate
factor by the divided differential adds an exact form, so the resulting
products give the same basis of classes.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open KaehlerDifferential ExteriorAlgebra Module FrobeniusGeometry

private theorem expand_basis {R S ι : Type} [CommRing R] [CommRing S] [Fintype ι]
    {f : R →+* S} {m : ι → S} (h : BasisAlong f m) (a : S) :
    ∃ c : ι → R, ∑ i, f (c i) * m i = a := by
  let := f.toAlgebra
  obtain ⟨b, hb⟩ := h
  refine ⟨b.repr a, ?_⟩
  simp_rw [← hb]
  exact b.sum_repr a

private theorem basis_cancel {R S ι : Type} [CommRing R] [CommRing S]
    {f : R →+* S} {m : ι → S} (h : BasisAlong f m) (a : R) (i : ι)
    (ha : f a * m i = 0) : a = 0 := by
  let := f.toAlgebra
  obtain ⟨b, hb⟩ := h
  rw [← hb] at ha
  change a • b i = 0 at ha
  simpa using congrArg (b.coord i) ha

variable {p d r : ℕ} {A : Type} [CommRing A] [Algebra (ZMod p) A]

abbrev Degree (p : ℕ) (A : Type) [CommRing A] [Algebra (ZMod p) A] (r : ℕ) :=
  ↥(⋀[A]^r Ω[A⁄ZMod p])

abbrev Indices (d r : ℕ) := ↥(Set.powersetCard (Fin d) r)

namespace Weight

theorem wedge_closed (u : Fin r → Ω[A⁄ZMod p])
    (h : ∀ i, deRham (ZMod p) A (ι A (u i)) = 0) :
    deRham (ZMod p) A (ιMulti A r u) = 0 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [ιMulti_succ_apply, deRham_mul, h, ih (Matrix.vecTail u) (fun i => h i.succ),
      mul_zero, zero_mul, add_zero]

theorem wedge_difference (u v : Fin r → Ω[A⁄ZMod p])
    (hu : ∀ i, deRham (ZMod p) A (ι A (u i)) = 0)
    (hv : ∀ i, deRham (ZMod p) A (ι A (v i)) = 0)
    (e : ∀ i, ∃ a, u i = v i + D (ZMod p) A a) :
    ∃ y, deRham (ZMod p) A y = ιMulti A r u - ιMulti A r v := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := e 0
    obtain ⟨y, hy⟩ := ih (Matrix.vecTail u) (Matrix.vecTail v)
      (fun i => hu i.succ) (fun i => hv i.succ) (fun i => e i.succ)
    have h := wedge_closed (Matrix.vecTail u) (fun i => hu i.succ)
    have inv : CliffordAlgebra.involute (ι A (v 0)) = -ι A (v 0) :=
      CliffordAlgebra.involute_ι (Q := 0) _
    refine ⟨a • ιMulti A n (Matrix.vecTail u) - ι A (v 0) * y, ?_⟩
    rw [map_sub, deRham_smul, h, smul_zero, add_zero, deRham_mul, hv, zero_mul,
      zero_add, inv, hy, neg_mul, mul_sub, ιMulti_succ_apply, ιMulti_succ_apply,
      ha, map_add, add_mul]
    abel

variable [Fact p.Prime]

variable (x : Fin d → A) (b : Basis (Fin d) A Ω[A⁄ZMod p])
    (hb : ∀ i, b i = D (ZMod p) A (x i))

def key (p : ℕ) [Fact p.Prime] (s : Indices d r) :=
  residue p (Set.powersetCard.ofFinEmbEquiv.symm s)

def representative (s : Indices d r) : Degree p A r :=
  powerProduct x (key p s) • (b.exteriorPower r) s

theorem rep_eq (s : Indices d r) :
    (representative x b s).val =
      ιMulti A r (fun i =>
        let j := (Set.powersetCard.ofFinEmbEquiv.symm s) i
        x j ^ (p - 1) • b j) := by
  rw [representative, Submodule.coe_smul, exteriorPower.basis_apply]
  exact residue_wedge x b _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective

include hb in
theorem rep_closed (s : Indices d r) :
    deRham (ZMod p) A (representative x b s).val = 0 := by
  rw [rep_eq]
  apply wedge_closed
  intro i
  dsimp only
  rw [hb, basic_closed]

include hb in
theorem on_basis (w : Residues p d) (s : Indices d r) :
    all x b (powerProduct x w • ((b.exteriorPower r) s).val) =
      if w = key p s then (representative x b s).val else 0 := by
  rw [representative, Submodule.coe_smul, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family_apply_coe]
  let f := Set.powersetCard.ofFinEmbEquiv.symm s
  rw [ιMulti_family, project_monomial x b hb w f f.injective]
  split
  · rename_i h
    subst w
    rw [ite_eq_left (show residue p f = key p s from rfl)]
    rfl
  · rename_i h
    rw [ite_eq_right (show w ≠ key p s from h)]

variable [CharP A p]
    (hm : BasisAlong (frobenius A p) (fun w : Residues p d => powerProduct x w))

include hb hm in
theorem expand_project (y : Degree p A r) :
    ∃ a : Indices d r → A, all x b y.val =
      ∑ s, a s ^ p • (representative x b s).val := by
  let e := b.exteriorPower r
  choose c hc using fun s => expand_basis hm (e.repr y s)
  refine ⟨fun s => c s (key p s), ?_⟩
  conv_lhs => rw [← e.sum_repr y, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Submodule.coe_smul, ← hc, Finset.sum_smul, map_sum, Finset.sum_eq_single (key p s)]
  · rw [frobenius_def, mul_smul, project_smul, on_basis x b hb, ite_eq_left rfl]
  · intro w _ h
    rw [frobenius_def, mul_smul, project_smul, on_basis x b hb, ite_eq_right h, smul_zero]
  · simp

include hb hm in
theorem project_kills (y : Forms p A) :
    all x b (deRham (ZMod p) A y) = 0 := by
  rw [all, project_d]
  induction y using DirectSum.Decomposition.inductionOn fun i => ⋀[A]^i Ω[A⁄ZMod p] with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | homogeneous y =>
    obtain ⟨c, hc⟩ := expand_project x b hb hm y
    rw [hc, map_sum]
    apply Finset.sum_eq_zero
    intro s _
    rw [deRham_pow_smul p (CharP.cast_eq_zero A p), rep_closed x b hb, smul_zero]

include hm in
theorem unique (a : Indices d r → A)
    (h : (∑ s, a s ^ p • (representative x b s).val) = 0) : ∀ s, a s = 0 := by
  have e : ∑ s, (a s ^ p * powerProduct x (key p s)) • (b.exteriorPower r) s = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul, mul_smul, representative,
      Submodule.coe_zero] using h
  intro s
  exact basis_cancel hm (a s) (key p s)
    (Fintype.linearIndependent_iff.mp (b.exteriorPower r).linearIndependent _ e s)

variable {B : Type} [CommRing B] {q : B →+* A} (L : Lift p q)

include hb hm in
theorem project_lift (s : Indices d r) :
    all x b (mapₛₗ _ L.zeta ((b.exteriorPower r) s).val) = (representative x b s).val := by
  let f := Set.powersetCard.ofFinEmbEquiv.symm s
  let u (i : Fin r) := L.zeta (b (f i))
  let v (i : Fin r) := x (f i) ^ (p - 1) • b (f i)
  have hv (i) : deRham (ZMod p) A (ι A (v i)) = 0 := by
    unfold v
    rw [hb, basic_closed]
  have e (i : Fin r) : ∃ a, u i = v i + D (ZMod p) A a := by
    dsimp only [u, v]
    rw [hb]
    obtain ⟨c, hc⟩ := L.onto (x (f i))
    obtain ⟨t, ht⟩ := L.correction c
    exact ⟨q t, by rw [← hc, L.zeta_D _ _ ht]⟩
  obtain ⟨y, hy⟩ := wedge_difference u v (fun _ => L.zeta_closed _) hv e
  have h := project_kills x b hb hm y
  have he : ιMulti A r v = (representative x b s).val := (rep_eq x b s).symm
  rw [hy, map_sub, he, sub_eq_zero] at h
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
    ιMulti_family, mapₛₗ_ιMulti]
  refine h.trans ?_
  conv_lhs => rw [representative, Submodule.coe_smul]
  rw [on_basis x b hb, ite_eq_left rfl]

include hb hm in
theorem project_sum (c : Indices d r → A) :
    all x b (mapₛₗ _ L.zeta (∑ s, c s • ((b.exteriorPower r) s).val)) =
      ∑ s, c s ^ p • (representative x b s).val := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mapₛₗ_smul, primePowerEndomorphism_apply, project_smul, project_lift x b hb hm]

end Weight

namespace Lift

open Weight

variable [Fact p.Prime]

variable {B : Type} [CommRing B] {q : B →+* A} (L : Lift p q)

theorem closed (y : Forms p A) : deRham (ZMod p) A (mapₛₗ _ L.zeta y) = 0 := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [mapₛₗ_algebraMap, primePowerEndomorphism_apply, deRham_algebraMap,
      Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, L.char, zero_smul, map_zero]
  | ι m => rw [mapₛₗ_ι, L.zeta_closed]
  | mul a b ha hb => rw [map_mul, deRham_mul, ha, hb, mul_zero, zero_mul, add_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- For a nonzero algebra étale over a polynomial algebra over the prime field,
a smooth Witt lift with a Frobenius lift gives representatives of all de Rham
classes in every degree. An input mapping to a boundary must vanish. -/
theorem affine [Nontrivial A] (g : Poly p d →ₐ[ZMod p] A) (hg : g.Etale) (r : ℕ) :
    (∀ y : Degree p A r, deRham (ZMod p) A y.val = 0 →
      ∃ (z : Degree p A r) (t : Forms p A), deRham (ZMod p) A t = y.val - mapₛₗ _ L.zeta z.val) ∧
    (∀ (z : Degree p A r) (t : Forms p A),
      deRham (ZMod p) A t = mapₛₗ _ L.zeta z.val → z = 0) := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap (ZMod p) A).injective p
  let x (i : Fin d) := g (.X i)
  obtain ⟨b, hb⟩ := parameter_basis g hg
  have hm := monomial_basis g hg
  constructor
  · intro y hy
    obtain ⟨c, hc⟩ := expand_project x b hb hm y
    let z : Degree p A r := ∑ s, c s • (b.exteriorPower r) s
    have e : Weight.all x b y.val = Weight.all x b (mapₛₗ _ L.zeta z.val) := by
      simp only [z, Submodule.coe_sum, Submodule.coe_smul]
      exact hc.trans (project_sum x b hb hm L c).symm
    obtain ⟨t, ht⟩ := project_boundary x b (List.finRange d)
      (y.val - mapₛₗ _ L.zeta z.val) (by rw [map_sub, hy, L.closed, sub_zero])
    rw [map_sub, e, sub_self, sub_zero] at ht
    exact ⟨z, t, ht⟩
  · intro z t ht
    have h := project_kills x b hb hm t
    rw [ht] at h
    conv_lhs at h => rw [← (b.exteriorPower r).sum_repr z, Submodule.coe_sum]
    simp only [Submodule.coe_smul] at h
    rw [project_sum x b hb hm L] at h
    have hz := unique x b hm _ h
    apply (b.exteriorPower r).ext_elem
    intro i
    rw [hz, map_zero, Finsupp.zero_apply]

end Lift

theorem boundary_component (t : Forms p A) (r : ℕ) :
    let π := DirectSum.decompose fun i => ⋀[A]^i Ω[A⁄ZMod p]
    (π (deRham (ZMod p) A t) (r + 1)).val = deRham (ZMod p) A (π t r).val := by
  dsimp only
  induction t using DirectSum.Decomposition.inductionOn fun i => ⋀[A]^i Ω[A⁄ZMod p] with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hu, hv]
  | @homogeneous i y =>
    have h := deRham_mem_exteriorPower y.property
    by_cases e : i = r
    · subst i
      rw [DirectSum.decompose_of_mem_same (fun i => ⋀[A]^i Ω[A⁄ZMod p]) h,
        DirectSum.decompose_of_mem_same (fun i => ⋀[A]^i Ω[A⁄ZMod p]) y.property]
    · rw [DirectSum.decompose_of_mem_ne (fun i => ⋀[A]^i Ω[A⁄ZMod p]) h
          (Nat.succ_ne_succ_iff.mpr e),
        DirectSum.decompose_of_mem_ne (fun i => ⋀[A]^i Ω[A⁄ZMod p]) y.property e, map_zero]

theorem boundary_degree_zero (t : Forms p A) (h : deRham (ZMod p) A t ∈ ⋀[A]^0 Ω[A⁄ZMod p]) :
    deRham (ZMod p) A t = 0 := by
  rw [← DirectSum.decompose_of_mem_same (fun i => ⋀[A]^i Ω[A⁄ZMod p]) h]
  clear h
  induction t using DirectSum.Decomposition.inductionOn fun i => ⋀[A]^i Ω[A⁄ZMod p] with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      hu, hv, add_zero]
  | homogeneous y =>
    exact DirectSum.decompose_of_mem_ne _ (deRham_mem_exteriorPower y.property) (Nat.succ_ne_zero _)

theorem boundary_degree_succ (t : Forms p A)
    (h : deRham (ZMod p) A t ∈ ⋀[A]^(r + 1) Ω[A⁄ZMod p]) :
    ∃ s : Degree p A r, deRham (ZMod p) A s.val = deRham (ZMod p) A t :=
  ⟨_, (boundary_component t r).symm.trans (DirectSum.decompose_of_mem_same _ h)⟩

theorem vanish [Fact p.Prime] (g : Poly p d →ₐ[ZMod p] A) (hg : g.Etale)
    (hr : d < r) (z : Degree p A r) : z = 0 := by
  obtain ⟨b, _⟩ := parameter_basis g hg
  apply (b.exteriorPower r).ext_elem
  intro s
  have h := Finset.card_le_univ s.val
  rw [Fintype.card_fin, show s.val.card = r from s.property] at h
  exact (hr.not_ge h).elim

end MathlibExt.AlgebraicGeometry.DeligneIllusie
