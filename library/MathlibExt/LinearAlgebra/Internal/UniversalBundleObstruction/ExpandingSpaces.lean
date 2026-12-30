/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

/-!
# Expanding spaces of vectors over an extension field
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module

universe u
variable {k K V : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

-- A `k`-subspace `P` of `V` is expanding when it has positive finite dimension, spans `V` over
-- `K`, and `dim_K V · dim_k W < dim_k P · dim_K (K W)` for every subspace `W` of `P` other than `0`
-- and `P`.
structure Expands (K : Type u) [Field K] [Module K V] (P : Submodule k V) : Prop where
  pos : 0 < Module.finrank k P
  full : Submodule.span K (P : Set V) = ⊤
  strict : ∀ W : Submodule k V, W ≤ P → W ≠ ⊥ → W ≠ P →
    Module.finrank K V * Module.finrank k W < Module.finrank k P * Set.finrank K (W : Set V)

section
variable {F E G : Type u} [Field F] [AddCommGroup E] [Module F E] [AddCommGroup G] [Module F G]

-- Rank-nullity on a subspace.
theorem map_inf_ker_dim (U : Submodule F E) [FiniteDimensional F U] (p : E →ₗ[F] G) :
    finrank F (U.map p) + finrank F (U ⊓ LinearMap.ker p : Submodule F E) = finrank F U := by
  let a := p.domRestrict U
  let i := U.subtype.comp (LinearMap.ker a).subtype
  have hi : Function.Injective i := U.subtype_injective.comp (LinearMap.ker a).subtype_injective
  have hr : LinearMap.range i = U ⊓ LinearMap.ker p := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val.property, y.property⟩
    · rintro ⟨hu, hp⟩
      exact ⟨⟨⟨x, hu⟩, hp⟩, rfl⟩
  rw [← hr, LinearMap.finrank_range_of_inj hi, ← LinearMap.range_domRestrict]
  exact a.finrank_range_add_finrank_ker

private theorem dim_pos {U : Submodule F E} [FiniteDimensional F U] (h : U ≠ ⊥) :
    0 < finrank F U := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp h)

end

variable [FiniteDimensional K V] {P : Submodule k V} [FiniteDimensional k P]

omit [Algebra k K] [IsScalarTower k K V] [FiniteDimensional k P] in
-- Let `V` be finite-dimensional over `K`, `P` expanding, `U` a `k`-subspace of `P` and `R` a
-- `K`-subspace containing `U`. Then `dim_K V · dim_k U ≤ dim_k P · dim_K R`, with equality only if
-- `U = 0` and `R = 0`, or `U = P` and `R = V`.
theorem Expands.bound (h : Expands K P) {U : Submodule k V} {R : Submodule K V}
    (hu : U ≤ P) (hi : ∀ v ∈ U, v ∈ R) :
    finrank K V * finrank k U ≤ finrank k P * finrank K R ∧
    (finrank k P * finrank K R ≤ finrank K V * finrank k U →
      (U = ⊥ ∧ R = ⊥) ∨ (U = P ∧ R = ⊤)) := by
  by_cases h0 : U = ⊥
  · subst U
    simp only [finrank_bot, mul_zero, zero_le, true_and]
    intro hle
    left
    exact Submodule.finrank_eq_zero.mp ((mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_left
      h.pos.ne')
  have hs : Submodule.span K (U : Set V) ≤ R := Submodule.span_le.mpr fun v hv ↦ hi v hv
  by_cases he : U = P
  · subst U
    rw [h.full] at hs
    rw [top_unique hs, finrank_top, mul_comm]
    exact ⟨le_rfl, fun _ ↦ .inr ⟨rfl, rfl⟩⟩
  have ht := (h.strict U hu h0 he).trans_le (Nat.mul_le_mul_left _ (Submodule.finrank_mono hs))
  exact ⟨ht.le, fun hc ↦ False.elim (ht.not_ge hc)⟩

-- Let `k` be algebraically closed and `V` finite-dimensional over `K`. A `K`-linear endomorphism of
-- `V` that maps an expanding subspace `P` into itself acts on `P` as multiplication by an element
-- of `k`.
theorem Expands.schur [IsAlgClosed k] (h : Expands K P) (A : V →ₗ[K] V)
    (ha : ∀ v ∈ P, A v ∈ P) : ∃ a : k, ∀ v ∈ P, A v = a • v := by
  have := Module.nontrivial_of_finrank_pos h.pos
  let B := (A.restrictScalars k).restrict (p := P) (fun {x} hx ↦ ha x hx)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue B
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  let T : V →ₗ[K] V := A - algebraMap k K c • LinearMap.id
  let S := T.restrictScalars k
  have ht (v : V) : T v = A v - c • v := by simp [T, algebraMap_smul]
  have hs : P.map S ≤ P := by
    rintro _ ⟨v, hv, rfl⟩
    change T v ∈ P
    rw [ht]
    exact P.sub_mem (ha v hv) (P.smul_mem c hv)
  have h₁ := h.bound hs (R := LinearMap.range T) (by
    rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  have h₂ := h.bound (inf_le_left : P ⊓ LinearMap.ker S ≤ P)
    (R := LinearMap.ker T) (fun _ hv ↦ hv.2)
  have hde := map_inf_ker_dim P S
  have hdk := T.finrank_range_add_finrank_ker
  have hsum : finrank K V * finrank k (P.map S) +
      finrank K V * finrank k (P ⊓ LinearMap.ker S : Submodule k V) =
      finrank k P * finrank K (LinearMap.range T) + finrank k P * finrank K (LinearMap.ker T) := by
    rw [← mul_add, ← mul_add, hde, hdk, mul_comm]
  have hle := h₁.1
  rcases h₂.2 (by omega) with H | H
  · have hx0 : x.val ∈ P ⊓ LinearMap.ker S := by
      refine ⟨x.property, ?_⟩
      change T x.val = 0
      rw [ht]
      exact sub_eq_zero.mpr (congrArg (fun z : P ↦ z.val) hx.apply_eq_smul)
    rw [H.1, Submodule.mem_bot] at hx0
    exact False.elim (hx.2 (Subtype.ext hx0))
  · refine ⟨c, fun v _ ↦ sub_eq_zero.mp ?_⟩
    rw [← ht]
    exact (show v ∈ LinearMap.ker T by rw [H.2]; trivial)

variable {B : Type u} [AddCommGroup B] [Module k B] [Module K B] [IsScalarTower k K B]
  [FiniteDimensional K B] {n : ℕ} {π : Fin n → B →ₗ[K] V}
  {U : Submodule k B} {R : Submodule K B}

-- A `k`-subspace `U` contained in a `K`-subspace `R` of `B`, and `K`-linear maps `π i : B → V`
-- that send `U` into `P` and together are injective on `U`.
structure Copies (P : Submodule k V) (π : Fin n → B →ₗ[K] V)
    (U : Submodule k B) (R : Submodule K B) : Prop where
  incl : ∀ x ∈ U, x ∈ R
  maps : ∀ x ∈ U, ∀ i, π i x ∈ P
  separates : ∀ x ∈ U, (∀ i, π i x = 0) → x = 0

omit [FiniteDimensional K V] [FiniteDimensional k P] [FiniteDimensional K B] in
private theorem Copies.ker (h : Copies P π U R) (j : Fin n) :
    Copies P π (U ⊓ LinearMap.ker ((π j).restrictScalars k)) (R ⊓ LinearMap.ker (π j)) :=
  ⟨fun x hx ↦ ⟨h.incl x hx.1, hx.2⟩, fun x hx ↦ h.maps x hx.1, fun x hx ↦ h.separates x hx.1⟩

omit [FiniteDimensional K V] [FiniteDimensional k P] [FiniteDimensional K B] in
private theorem Copies.coord (h : Copies P π U R) (hU : U ≠ ⊥) :
    ∃ j, U.map ((π j).restrictScalars k) ≠ ⊥ := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  by_contra! hn
  apply h0 (h.separates x hx _)
  intro j
  have hm : π j x ∈ U.map ((π j).restrictScalars k) := ⟨x, hx, rfl⟩
  rwa [hn, Submodule.mem_bot] at hm

variable [FiniteDimensional k U]

omit [FiniteDimensional K B] [FiniteDimensional k U] [FiniteDimensional k P] in
private theorem Copies.image (h : Copies P π U R) (e : Expands K P) (j : Fin n) :
    finrank K V * finrank k (U.map ((π j).restrictScalars k)) ≤
      finrank k P * finrank K (R.map (π j)) ∧
    (finrank k P * finrank K (R.map (π j)) ≤
      finrank K V * finrank k (U.map ((π j).restrictScalars k)) →
      U.map ((π j).restrictScalars k) ≠ ⊥ →
      U.map ((π j).restrictScalars k) = P ∧ R.map (π j) = ⊤) := by
  have H := e.bound (U := U.map ((π j).restrictScalars k)) (R := R.map (π j))
    (by rintro _ ⟨v, hv, rfl⟩; exact h.maps v hv j)
    (by rintro _ ⟨v, hv, rfl⟩; exact ⟨v, h.incl v hv, rfl⟩)
  exact ⟨H.1, fun ht h0 ↦ (H.2 ht).resolve_left (fun z ↦ h0 z.1)⟩

omit [FiniteDimensional k P] in
private theorem copies_bound_aux (e : Expands K P) (m : ℕ) (h : Copies P π U R)
    (hm : finrank k U = m) : finrank K V * finrank k U ≤ finrank k P * finrank K R := by
  induction m using Nat.strong_induction_on generalizing U R with
  | ind m ih =>
    by_cases h0 : U = ⊥
    · rw [h0, finrank_bot, mul_zero]; exact Nat.zero_le _
    obtain ⟨j, hj⟩ := h.coord h0
    let f := (π j).restrictScalars k
    have hp := dim_pos hj
    have h₁ := map_inf_ker_dim U f
    have h₂ := map_inf_ker_dim R (π j)
    have : FiniteDimensional k (U ⊓ LinearMap.ker f : Submodule k B) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have hl : finrank k (U ⊓ LinearMap.ker f : Submodule k B) < m := by
      change 0 < finrank k (U.map f) at hp
      omega
    have hb := ih _ hl (h.ker j) rfl
    have hi := Nat.add_le_add (h.image e j).1 hb
    rw [← mul_add, ← mul_add, h₁, h₂] at hi
    exact hi

omit [FiniteDimensional k P] in
-- Let `V` and `B` be finite-dimensional over `K` and `U` over `k`. If `P` is expanding and `U`,
-- `R` satisfy `Copies`, then `dim_K V · dim_k U ≤ dim_k P · dim_K R`.
theorem Copies.bound (h : Copies P π U R) (e : Expands K P) :
    finrank K V * finrank k U ≤ finrank k P * finrank K R := copies_bound_aux e _ h rfl

omit [FiniteDimensional k P] in
private theorem Copies.tight (h : Copies P π U R) (e : Expands K P)
    (ht : finrank k P * finrank K R ≤ finrank K V * finrank k U)
    {j : Fin n} (hj : U.map ((π j).restrictScalars k) ≠ ⊥) :
    U.map ((π j).restrictScalars k) = P ∧ R.map (π j) = ⊤ ∧
    finrank k P * finrank K (R ⊓ LinearMap.ker (π j) : Submodule K B) ≤
      finrank K V * finrank k (U ⊓ LinearMap.ker ((π j).restrictScalars k) : Submodule k B) ∧
    finrank k (U ⊓ LinearMap.ker ((π j).restrictScalars k) : Submodule k B) < finrank k U := by
  have : FiniteDimensional k (U ⊓ LinearMap.ker ((π j).restrictScalars k) : Submodule k B) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hi := h.image e j
  have hk := (h.ker j).bound e
  have h₁ := map_inf_ker_dim U ((π j).restrictScalars k)
  have h₂ := map_inf_ker_dim R (π j)
  rw [← h₁, ← h₂, mul_add, mul_add] at ht
  obtain ⟨h₃, h₄⟩ := hi.2 (by have := hi.1; omega) hj
  have := dim_pos hj
  exact ⟨h₃, h₄, by have := hi.1; omega, by omega⟩

variable [IsAlgClosed k]

omit [FiniteDimensional K B] [FiniteDimensional k U] in
private theorem Copies.simple (h : Copies P π U R) (e : Expands K P) (j : Fin n)
    (hj : U.map ((π j).restrictScalars k) = P) (hfull : R.map (π j) = ⊤)
    (hker : R ⊓ LinearMap.ker (π j) = ⊥) :
    ∃ w : Fin n → k, w ≠ 0 ∧ ∀ v ∈ P, ∃ x ∈ U, ∀ i, π i x = w i • v := by
  let f := (π j).domRestrict R
  have hf : Function.Bijective f := by
    refine ⟨?_, LinearMap.range_eq_top.mp ((LinearMap.range_domRestrict _ _).trans hfull)⟩
    intro x y hxy
    have hz : x.val - y.val ∈ R ⊓ LinearMap.ker (π j) :=
      ⟨R.sub_mem x.property y.property, by
        change π j (x.val - y.val) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hxy⟩
    rw [hker, Submodule.mem_bot] at hz
    exact Subtype.ext (sub_eq_zero.mp hz)
  let a := LinearEquiv.ofBijective f hf
  let g := R.subtype.comp a.symm.toLinearMap
  have hπ (v : V) : π j (g v) = v := a.apply_symm_apply v
  have hg (v : V) (hv : v ∈ P) : g v ∈ U := by
    obtain ⟨x, hx, he⟩ := (show v ∈ U.map ((π j).restrictScalars k) by rwa [hj])
    have he' : a (⟨x, h.incl x hx⟩ : R) = v := he
    rw [← he']
    change (a.symm (a ⟨x, h.incl x hx⟩)).val ∈ U
    rwa [a.symm_apply_apply]
  choose w hw using fun i ↦ e.schur ((π i).comp g) (fun v hv ↦ h.maps _ (hg v hv) i)
  refine ⟨w, ?_, fun v hv ↦ ⟨g v, hg _ hv, fun i ↦ hw i v hv⟩⟩
  intro hw0
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show P ≠ ⊥ from fun he ↦ e.pos.ne' (Submodule.finrank_eq_zero.mpr he))
  have ht : π j (g v) = w j • v := hw j v hv
  rw [hπ, hw0, Pi.zero_apply, zero_smul] at ht
  exact hv0 ht

private theorem copies_line_aux (e : Expands K P) (m : ℕ) (h : Copies P π U R)
    (ht : finrank k P * finrank K R ≤ finrank K V * finrank k U)
    (hm : finrank k U = m) (hU : U ≠ ⊥) :
    ∃ w : Fin n → k, w ≠ 0 ∧ ∀ v ∈ P, ∃ x ∈ U, ∀ i, π i x = w i • v := by
  induction m using Nat.strong_induction_on generalizing U R with
  | ind m ih =>
    obtain ⟨j, hj⟩ := h.coord hU
    obtain ⟨hu, hr, hk, hlt⟩ := h.tight e ht hj
    let U' := U ⊓ LinearMap.ker ((π j).restrictScalars k)
    have : FiniteDimensional k U' := Submodule.finiteDimensional_of_le inf_le_left
    by_cases h0 : U' = ⊥
    · rw [show U ⊓ LinearMap.ker ((π j).restrictScalars k) = ⊥ from h0, finrank_bot, mul_zero] at hk
      exact h.simple e j hu hr (Submodule.finrank_eq_zero.mp
        ((mul_eq_zero.mp (Nat.eq_zero_of_le_zero hk)).resolve_left e.pos.ne'))
    obtain ⟨w, hw, hw'⟩ := ih _ (hlt.trans_eq hm) (h.ker j) hk rfl h0
    refine ⟨w, hw, fun v hv ↦ ?_⟩
    obtain ⟨x, hx, hx'⟩ := hw' v hv
    exact ⟨x, hx.1, hx'⟩

-- In the setting of `Copies.bound`, let `k` be algebraically closed, `U ≠ 0` and
-- `dim_k P · dim_K R ≤ dim_K V · dim_k U`. Then there is a nonzero `w ∈ kⁿ` such that for every
-- `v ∈ P` some element of `U` has coordinates `(w i) v`.
theorem Copies.line (h : Copies P π U R) (e : Expands K P)
    (ht : finrank k P * finrank K R ≤ finrank K V * finrank k U) (hU : U ≠ ⊥) :
    ∃ w : Fin n → k, w ≠ 0 ∧ ∀ v ∈ P, ∃ x ∈ U, ∀ i, π i x = w i • v :=
  copies_line_aux e _ h ht rfl hU

private theorem copies_polar_aux (e : Expands K P) (m : ℕ) (h : Copies P π U R)
    (ht : finrank k P * finrank K R ≤ finrank K V * finrank k U) (hm : finrank k U = m)
    (φ : V →ₗ[k] k) (v : V) (hv : v ∈ P) (x : B) (hx : x ∈ U) :
    ∃ y ∈ U, ∀ i, π i y = φ (π i x) • v := by
  induction m using Nat.strong_induction_on generalizing U R x with
  | ind m ih =>
    by_cases h0 : U = ⊥
    · rw [h0, Submodule.mem_bot] at hx
      exact ⟨0, U.zero_mem, fun i ↦ by simp [hx]⟩
    obtain ⟨w, hw, hline⟩ := h.line e ht h0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    change w j ≠ 0 at hj
    have hmap : U.map ((π j).restrictScalars k) ≠ ⊥ := by
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show P ≠ ⊥ from fun he ↦ e.pos.ne' (Submodule.finrank_eq_zero.mpr he))
      obtain ⟨y, hy, he⟩ := hline u hu
      intro hbot
      have he' : π j y ∈ U.map ((π j).restrictScalars k) := ⟨y, hy, rfl⟩
      rw [hbot, Submodule.mem_bot, he] at he'
      exact (smul_ne_zero hj hu0) he'
    obtain ⟨-, -, hk, hlt⟩ := h.tight e ht hmap
    have : FiniteDimensional k (U ⊓ LinearMap.ker ((π j).restrictScalars k) : Submodule k B) :=
      Submodule.finiteDimensional_of_le inf_le_left
    let u := (w j)⁻¹ • π j x
    obtain ⟨z, hz, hez⟩ := hline u (P.smul_mem _ (h.maps x hx j))
    have hxz : x-z ∈ U ⊓ LinearMap.ker ((π j).restrictScalars k) := by
      refine ⟨U.sub_mem hx hz, ?_⟩
      change π j (x-z) = 0
      rw [map_sub, hez, show w j • u = π j x from smul_inv_smul₀ hj _, sub_self]
    obtain ⟨y, hy, hey⟩ := ih _ (hlt.trans_eq hm) (h.ker j) hk rfl _ hxz
    obtain ⟨t, ht', het⟩ := hline v hv
    refine ⟨y + φ u • t, U.add_mem hy.1 (U.smul_mem _ ht'), fun i ↦ ?_⟩
    rw [map_add, LinearMap.map_smul_of_tower, hey, het, map_sub, hez, map_sub, map_smul,
      smul_eq_mul, sub_smul, smul_smul, mul_comm (φ u), sub_add_cancel]

-- In the setting of `Copies.bound`, let `k` be algebraically closed and
-- `dim_k P · dim_K R ≤ dim_K V · dim_k U`. For every `k`-linear `φ : V → k`, `v ∈ P` and `x ∈ U`,
-- some element of `U` has coordinates `φ (π i x) v`.
theorem Copies.polar (h : Copies P π U R) (e : Expands K P)
    (ht : finrank k P * finrank K R ≤ finrank K V * finrank k U)
    (φ : V →ₗ[k] k) (v : V) (hv : v ∈ P) (x : B) (hx : x ∈ U) :
    ∃ y ∈ U, ∀ i, π i y = φ (π i x) • v := copies_polar_aux e _ h ht rfl φ v hv x hx

end MathlibExt.LinearAlgebra.SectionPencil.Internal
