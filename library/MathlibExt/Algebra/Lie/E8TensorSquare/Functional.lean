/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Diagram
public import MathlibExt.Algebra.Lie.E8TensorSquare.Irreducible

/-!
# Functionals on the tensor square

A product of forms on six arguments gives a functional on the tensor square of the third tensor
power of the adjoint module. If it does not vanish on a pair of extremal vectors, the tensor square
of the module with highest weight `ω₁ + ω₈` has a nonzero singular vector of its weight.
-/

@[expose] public section

open Module Set Function
open scoped TensorProduct
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing
-- The enveloping algebra acts on tensor products through the Lie bracket, not on the left factor.
attribute [-instance] IsScalarTower.to_smulCommClass IsScalarTower.to_smulCommClass'

namespace MathlibExt.Algebra.Lie.E8TensorSquare

-- The pure tensor of six vectors.
private noncomputable def pt (t : Fin 6 → Ad) : M3 ⊗[ℂ] M3 :=
  ((t 0 ⊗ₜ t 1) ⊗ₜ t 2) ⊗ₜ ((t 3 ⊗ₜ t 4) ⊗ₜ t 5)

-- The pure tensor as a multilinear map.
private noncomputable def ptM : (Fin 6 → Ad) →ₘₗ[ℂ] M3 ⊗[ℂ] M3 :=
  MultilinearMap.mk' pt
    (fun t j x y => by
      fin_cases j <;> simp [pt, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun t j c x => by
      fin_cases j <;> simp [pt, ← TensorProduct.smul_tmul'])

-- The coordinate basis of the adjoint module.
private noncomputable def bA : Basis (Fin 8 ⊕ Root) ℂ Ad :=
  (EuclideanSpace.basisFun (Fin 8 ⊕ Root) ℂ).toBasis

-- The product basis of the third tensor power.
private noncomputable def b3 : Basis (((Fin 8 ⊕ Root) × (Fin 8 ⊕ Root)) × (Fin 8 ⊕ Root)) ℂ M3 :=
  (bA.tensorProduct bA).tensorProduct bA

-- The indices of an element of the product basis.
private def ix (i : (((Fin 8 ⊕ Root) × (Fin 8 ⊕ Root)) × (Fin 8 ⊕ Root)) ×
    (((Fin 8 ⊕ Root) × (Fin 8 ⊕ Root)) × (Fin 8 ⊕ Root))) : Fin 6 → Fin 8 ⊕ Root :=
  ![i.1.1.1, i.1.1.2, i.1.2, i.2.1.1, i.2.1.2, i.2.2]

private theorem basis_pt (i) : (b3.tensorProduct b3) i = pt fun k => bA (ix i k) := by
  obtain ⟨⟨⟨i1, i2⟩, i3⟩, ⟨⟨i4, i5⟩, i6⟩⟩ := i
  simp [pt, b3, ix, Basis.tensorProduct_apply]

-- Linear maps agreeing on pure tensors are equal.
private theorem ext_pt {N : Type*} [AddCommGroup N] [Module ℂ N] {φ ψ : M3 ⊗[ℂ] M3 →ₗ[ℂ] N}
    (h : ∀ t, φ (pt t) = ψ (pt t)) : φ = ψ :=
  (b3.tensorProduct b3).ext fun i => by rw [basis_pt]; exact h _

-- A form on six arguments gives a functional on the tensor square of the third tensor power.
private theorem exists_lift {ν : Q} {f : (Fin 6 → Ad) → ℂ} (h : GoodOn Finset.univ ν f) :
    ∃ Φ : M3 ⊗[ℂ] M3 →ₗ[ℂ] ℂ, ∀ t, Φ (pt t) = f t := by
  let F : (Fin 6 → Ad) →ₘₗ[ℂ] ℂ := MultilinearMap.mk' f
    (fun t j x y => h.add t j (Finset.mem_univ _) x y)
    (fun t j c x => h.smul t j (Finset.mem_univ _) c x)
  let Φ : M3 ⊗[ℂ] M3 →ₗ[ℂ] ℂ := (b3.tensorProduct b3).constr ℂ fun i => f fun k => bA (ix i k)
  have hF : Φ.compMultilinearMap ptM = F := by
    refine Module.Basis.ext_multilinear (fun _ => bA) fun v => ?_
    have h1 : ix (((v 0, v 1), v 2), ((v 3, v 4), v 5)) = v := by
      funext k; fin_cases k <;> rfl
    have h2 : ptM (fun k => bA (v k)) =
        (b3.tensorProduct b3) (((v 0, v 1), v 2), ((v 3, v 4), v 5)) := by
      rw [basis_pt, h1]; rfl
    change Φ (ptM fun k => bA (v k)) = f fun k => bA (v k)
    rw [h2, Basis.constr_basis, h1]
  exact ⟨Φ, fun t => MultilinearMap.congr_fun hF t⟩

private theorem lie_pt (x : L) (t : Fin 6 → Ad) : ⁅x, pt t⁆ = ∑ j, pt (update t j ⁅x, t j⁆) := by
  rw [Fin.sum_univ_six]
  simp [pt, TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

-- The functional of a form is killed by the lowering generators.
private theorem lift_gF {ν : Q} {f : (Fin 6 → Ad) → ℂ} (h : GoodOn Finset.univ ν f)
    {Φ : M3 ⊗[ℂ] M3 →ₗ[ℂ] ℂ} (hΦ : ∀ t, Φ (pt t) = f t) (i : Fin 8) (m : M3 ⊗[ℂ] M3) :
    Φ ⁅gF i, m⁆ = 0 := by
  have h1 : Φ ∘ₗ (LieModule.toEnd ℂ L (M3 ⊗[ℂ] M3) (gF i)) = 0 := by
    refine ext_pt fun t => ?_
    rw [LinearMap.comp_apply, LieModule.toEnd_apply_apply, lie_pt, map_sum, LinearMap.zero_apply]
    have h2 : ∀ j ∈ Finset.univ, Φ (pt (update t j ⁅gF i, t j⁆)) =
        -1 * f (update t j (gen (Sum.inl i) (t j))) := fun j hj => by
      rw [hΦ, gF_Ad, ← h.smul t j hj, neg_one_smul]; rfl
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, h.act]
    simp [chi]
  exact LinearMap.congr_fun h1 m

-- The functional of a form has the weight of the form.
private theorem lift_gH {ν : Q} {f : (Fin 6 → Ad) → ℂ} (h : GoodOn Finset.univ ν f)
    {Φ : M3 ⊗[ℂ] M3 →ₗ[ℂ] ℂ} (hΦ : ∀ t, Φ (pt t) = f t) (i : Fin 8) (m : M3 ⊗[ℂ] M3) :
    Φ ⁅gH i, m⁆ = (ip (al i) ν : ℂ) * Φ m := by
  have h1 : Φ ∘ₗ (LieModule.toEnd ℂ L (M3 ⊗[ℂ] M3) (gH i)) = (ip (al i) ν : ℂ) • Φ := by
    refine ext_pt fun t => ?_
    rw [LinearMap.comp_apply, LieModule.toEnd_apply_apply, lie_pt, map_sum, LinearMap.smul_apply,
      hΦ]
    have h2 : ∀ j ∈ Finset.univ, Φ (pt (update t j ⁅gH i, t j⁆)) =
        f (update t j (gen (Sum.inr i) (t j))) := fun j _ => by
      rw [hΦ, gH_Ad]; rfl
    rw [Finset.sum_congr rfl h2, h.act]
    rfl
  exact LinearMap.congr_fun h1 m

-- A form not vanishing on the tensor square of `VL` gives a singular vector of its weight.
private theorem exists_singular_VV {ν : Q} {f : (Fin 6 → Ad) → ℂ} (h : GoodOn Finset.univ ν f)
    {Φ : M3 ⊗[ℂ] M3 →ₗ[ℂ] ℂ} (hΦ : ∀ t, Φ (pt t) = f t) {v w : M3} (hv : v ∈ VU) (hw : w ∈ VU)
    (hne : Φ (v ⊗ₜ w) ≠ 0) : ∃ u : VV, u ≠ 0 ∧ T.Singular ν u := by
  refine T.exists_singular_of_functional C_injective weighted_VV (∑ j, 2 * lam j)
    (fun x hx => Finset.sum_le_sum fun j _ => hx j) (Φ ∘ₗ (inclVV : VV →ₗ[ℂ] M3 ⊗[ℂ] M3))
    (fun i m => ?_) (fun x hx m hm => ?_) ⟨(⟨v, hv⟩ : VL) ⊗ₜ (⟨w, hw⟩ : VL), hne⟩
  · rw [T_f_smul, LinearMap.comp_apply]
    exact (congrArg Φ (LieModuleHom.map_lie inclVV (gF i) m)).trans (lift_gF h hΦ i _)
  · by_contra hcon
    refine hx (C_injective (funext fun i => ?_))
    rw [C_mulVec, C_mulVec]
    have h1 := hm i
    rw [T_h_smul, C_mulVec] at h1
    have h2 := congrArg (Φ ∘ₗ (inclVV : VV →ₗ[ℂ] M3 ⊗[ℂ] M3)) h1
    rw [map_smul, LinearMap.comp_apply,
      show (inclVV : VV →ₗ[ℂ] M3 ⊗[ℂ] M3) ⁅gH i, m⁆ = ⁅gH i, inclVV m⁆ from
        LieModuleHom.map_lie inclVV (gH i) m, lift_gH h hΦ] at h2
    have h3 : (ip (al i) ν : ℂ) = ip (al i) x := mul_right_cancel₀ hcon h2
    exact_mod_cast h3.symm

/-! ### Evaluation on extremal vectors -/

/-- The vectors of a list, up to sign, pairing to `2` with a vector given by its simple pairings. -/
def splittingsAux (l : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (w0 w1 w2 w3 w4 w5 w6 w7 : ℤ) :
    List Q :=
  l.flatMap fun (a0, a1, a2, a3, a4, a5, a6, a7) =>
    let s := a0 * w0 + a1 * w1 + a2 * w2 + a3 * w3 + a4 * w4 + a5 * w5 + a6 * w6 + a7 * w7
    if s = 2 then [![a0, a1, a2, a3, a4, a5, a6, a7]]
    else if s = -2 then [-![a0, a1, a2, a3, a4, a5, a6, a7]] else []

/-- For `m` of norm `4`, the list of the roots `a` for which `m - a` is a root. -/
def splittings (m : Q) : List Q :=
  splittingsAux posTuples (ip (al 0) m) (ip (al 1) m) (ip (al 2) m) (ip (al 3) m) (ip (al 4) m)
    (ip (al 5) m) (ip (al 6) m) (ip (al 7) m)

private theorem splittings_eq (m : Q) : splittings m = posList.flatMap fun a =>
    if ip a m = 2 then [a] else if ip a m = -2 then [-a] else [] := by
  rw [splittings, splittingsAux, posList, List.flatMap_map]
  refine List.flatMap_congr fun a _ => ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  have h : ip ![a0, a1, a2, a3, a4, a5, a6, a7] m = a0 * ip (al 0) m + a1 * ip (al 1) m +
      a2 * ip (al 2) m + a3 * ip (al 3) m + a4 * ip (al 4) m + a5 * ip (al 5) m +
      a6 * ip (al 6) m + a7 * ip (al 7) m := (ip_eq_sum _ m).trans (Fin.sum_univ_eight _)
  simp only [ofTuple, h]

private theorem isRoot_sub_iff {m a : Q} (hm : ip m m = 4) (ha : IsRoot a) :
    IsRoot (m - a) ↔ ip a m = 2 := by
  rw [isRoot_iff, ip_sub_left, ip_sub_right, ip_sub_right, hm, ha.ip_self, ip_comm m a]
  omega

private theorem isRoot_of_mem_splittings {m a : Q} (hm : ip m m = 4) (h : a ∈ splittings m) :
    IsRoot a ∧ IsRoot (m - a) := by
  rw [splittings_eq, List.mem_flatMap] at h
  obtain ⟨b, hb, hab⟩ := h
  have hbr := (posList_isRoot _ hb).1
  split_ifs at hab with h1 h2
  · rw [List.mem_singleton.1 hab]
    exact ⟨hbr, (isRoot_sub_iff hm hbr).2 h1⟩
  · rw [List.mem_singleton.1 hab]
    exact ⟨hbr.neg, (isRoot_sub_iff hm hbr.neg).2 (by rw [ip_neg_left, h2, neg_neg])⟩
  · exact absurd hab List.not_mem_nil

private theorem qv_apply (φ : Ad ⊗[ℂ] Ad →ₗ[ℂ] ℂ) {m : Q} (hm : ip m m = 4) :
    φ (qv m) = ((splittings m).map fun a => (epsZ a m : ℂ) * φ (rvec a ⊗ₜ rvec (m - a))).sum := by
  have h1 : φ (qv m) = ∑ a : Root, φ (qt m a.1) := by rw [qv_eq, map_sum]
  have h2 : ∀ l : List Q, (∀ a ∈ l, IsRoot a) →
      (l.map fun a => φ (qt m a) + φ (qt m (-a))).sum =
      ((l.flatMap fun a => if ip a m = 2 then [a] else if ip a m = -2 then [-a] else []).map
        fun a => φ (qt m a)).sum := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha := hl a List.mem_cons_self
      have h3 := isRoot_sub_iff hm ha
      have h4 := isRoot_sub_iff hm ha.neg
      rw [ip_neg_left] at h4
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        ih fun a ha => hl a (List.mem_cons_of_mem _ ha)]
      congr 1
      split_ifs with h5 h6
      · rw [qt_of_not (a := -a) (fun h => by have := h4.1 h; omega)]; simp
      · rw [qt_of_not (a := a) (fun h => h5 (h3.1 h))]; simp
      · rw [qt_of_not (a := a) (fun h => h5 (h3.1 h)),
          qt_of_not (a := -a) (fun h => h6 (by have := h4.1 h; omega))]; simp
  rw [h1, sum_root (fun a => φ (qt m a)), h2 _ fun a ha => (posList_isRoot a ha).1, ← splittings_eq]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [qt, map_smul, eps_eq, smul_eq_mul]

/-- The integral value of a product of factors on one summand of a pair of extremal vectors. -/
def evalTerm (d : List Factor) (m β m' β' a a' : Q) : ℤ :=
  FormProduct.valZ d ![cq a, cq (m - a), cq β, cq a', cq (m' - a'), cq β']

/-- The integral value of a product of factors on a pair of extremal vectors. -/
def evalPair (d : List Factor) (m β m' β' : Q) : ℤ :=
  ((splittings m).map fun a => ((splittings m').map fun a' =>
    if evalTerm d m β m' β' a a' = 0 then 0 else
      epsZ a m * (epsZ a' m' * evalTerm d m β m' β' a a')).sum).sum

private theorem lift_ext {d : List Factor} {Φ : M3 ⊗[ℂ] M3 →ₗ[ℂ] ℂ}
    (hΦ : ∀ t, Φ (pt t) = FormProduct.val d t)
    {m β m' β' : Q} (hm : ip m m = 4) (hβ : IsRoot β) (hm' : ip m' m' = 4) (hβ' : IsRoot β') :
    Φ ((qv m ⊗ₜ rvec β) ⊗ₜ (qv m' ⊗ₜ rvec β')) = (evalPair d m β m' β' : ℂ) := by
  let φ1 : Ad ⊗[ℂ] Ad →ₗ[ℂ] ℂ := Φ ∘ₗ ((TensorProduct.mk ℂ M3 M3).flip (qv m' ⊗ₜ rvec β')) ∘ₗ
    ((TensorProduct.mk ℂ (Ad ⊗[ℂ] Ad) Ad).flip (rvec β))
  let φ2 : Q → Ad ⊗[ℂ] Ad →ₗ[ℂ] ℂ := fun a => Φ ∘ₗ
    (TensorProduct.mk ℂ M3 M3 ((rvec a ⊗ₜ rvec (m - a)) ⊗ₜ rvec β)) ∘ₗ
    ((TensorProduct.mk ℂ (Ad ⊗[ℂ] Ad) Ad).flip (rvec β'))
  have h1 : Φ ((qv m ⊗ₜ rvec β) ⊗ₜ (qv m' ⊗ₜ rvec β')) = φ1 (qv m) := rfl
  have h2 : ∀ a, φ1 (rvec a ⊗ₜ rvec (m - a)) = φ2 a (qv m') := fun a => rfl
  have h3 : ∀ a ∈ splittings m, ∀ a' ∈ splittings m', φ2 a (rvec a' ⊗ₜ rvec (m' - a')) =
      (evalTerm d m β m' β' a a' : ℂ) := by
    intro a ha a' ha'
    have h4 : φ2 a (rvec a' ⊗ₜ rvec (m' - a')) =
        Φ (pt fun j => rvec (![a, m - a, β, a', m' - a', β'] j)) := rfl
    have h5 : (fun j => cq (![a, m - a, β, a', m' - a', β'] j)) =
        ![cq a, cq (m - a), cq β, cq a', cq (m' - a'), cq β'] := by
      funext j; fin_cases j <;> rfl
    rw [h4, hΦ, FormProduct.val_rvec, h5, evalTerm]
    obtain ⟨p1, p2⟩ := isRoot_of_mem_splittings hm ha
    obtain ⟨p3, p4⟩ := isRoot_of_mem_splittings hm' ha'
    intro j
    fin_cases j
    · exact p1
    · exact p2
    · exact hβ
    · exact p3
    · exact p4
    · exact hβ'
  rw [h1, qv_apply _ hm, evalPair, Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [h2, qv_apply _ hm', Function.comp_apply, Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun a' ha' => ?_
  rw [h3 a ha a' ha', Function.comp_apply]
  split_ifs with h
  · rw [h]; simp
  · push_cast; rfl

/-- Conditions on factors and two extremal vectors that give a nonzero singular vector. -/
def IsWitness (e : List Factor × Q × Q × Q × Q) : Prop :=
  FormProduct.wf e.1 ∧ FormProduct.slots e.1 = Finset.univ ∧
  (ip e.2.1 e.2.1 = 4 ∧ IsRoot e.2.2.1 ∧ ip e.2.1 e.2.2.1 = 2) ∧
  (ip e.2.2.2.1 e.2.2.2.1 = 4 ∧ IsRoot e.2.2.2.2 ∧ ip e.2.2.2.1 e.2.2.2.2 = 2) ∧
  evalPair e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 ≠ 0

/-- Being a witness is decidable. -/
instance instDecidablePredIsWitness : DecidablePred IsWitness :=
  fun e => by unfold IsWitness; infer_instance

/-- A witness gives a nonzero singular vector of its weight in the tensor square `VV`. -/
theorem IsWitness.exists_singular {e : List Factor × Q × Q × Q × Q} (h : IsWitness e) :
    ∃ u : VV, u ≠ 0 ∧ T.Singular (FormProduct.wt e.1) u := by
  obtain ⟨d, m, β, m', β'⟩ := e
  obtain ⟨h1, h2, ⟨h3, h4, h5⟩, ⟨h6, h7, h8⟩, h9⟩ := h
  have hg := FormProduct.goodOn d h1
  rw [h2] at hg
  obtain ⟨Φ, hΦ⟩ := exists_lift hg
  refine exists_singular_VV hg hΦ (ext_mem _ m β rfl h3 h4 h5) (ext_mem _ m' β' rfl h6 h7 h8) ?_
  rw [lift_ext hΦ h3 h4 h6 h7]
  exact_mod_cast h9

end MathlibExt.Algebra.Lie.E8TensorSquare
