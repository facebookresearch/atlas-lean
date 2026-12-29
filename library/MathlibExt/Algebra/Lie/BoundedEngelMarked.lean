/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.BoundedEngelWords
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Exterior markings for a finite alphabet

Mark every odd letter by a distinct exterior generator. Applying the cyclic bound to
the marked action and then extracting the exterior coefficient gives a stabilizer bound
modulo a two-sided ideal of the original algebra.
-/

namespace LieAlgebra.BoundedEngel.Internal

open LieModule
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K : Type} [Field K] {B : Type} [Ring B] [Algebra K B]

private def CyclicBound (K : Type) [Field K] (n m : ℕ) : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra K L] (M : Type) [AddCommGroup M]
    [Module K M] [LieRingModule L M] [LieModule K L M],
    (∀ (x : L) (u : M), (toEnd K L M x ^ n) u = 0) → ∀ (v : M) (xs : List L),
    (∀ x ∈ xs, ⁅x, v⁆ = 0) → xs.length = m → ∀ ys : List L,
    (xs.map (toEnd K L M)).prod ((ys.map (toEnd K L M)).prod v) = 0

/- Apply the cyclic bound on the left module modulo a left ideal. -/
private theorem cyclic_mod {n m : ℕ} (cyc : CyclicBound K n m) (L : LieSubalgebra K B)
    (hn : ∀ x ∈ L, x ^ n = 0) (J : Ideal B) (b : B) (xs ys : List L)
    (hx : ∀ x ∈ xs, x.val * b ∈ J) (hl : xs.length = m) :
    (xs.map Subtype.val).prod * ((ys.map Subtype.val).prod * b) ∈ J := by
  let _ : LieRingModule B (B ⧸ J) := LieRingModule.ofAssociativeModule
  let _ : LieModule K B (B ⧸ J) := LieModule.ofAssociativeModule
  have word (zs : List L) (v : B ⧸ J) :
      (zs.map (toEnd K L (B ⧸ J))).prod v = (zs.map Subtype.val).prod • v := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_smul,
        mul_apply_eq_comp, ih]
      rfl
  have bound (x : L) (u : B ⧸ J) : (toEnd K L (B ⧸ J) x ^ n) u = 0 := by
    simpa only [List.map_replicate, List.prod_replicate, hn x.val x.2, zero_smul] using
      word (List.replicate n x) u
  let q := Submodule.Quotient.mk (p := J)
  have act (x y : B) : x • q y = q (x * y) := (Submodule.Quotient.mk_smul J x y).symm
  have stab (x : L) (h : x ∈ xs) : ⁅x, q b⁆ = 0 := by
    change x.val • q b = 0
    rw [act]
    exact (Submodule.Quotient.mk_eq_zero J).mpr (hx x h)
  have h := cyc L (B ⧸ J) bound (q b) xs stab hl ys
  rw [word, word, act, act] at h
  exact (Submodule.Quotient.mk_eq_zero J).mp h

private theorem scalar_mem (P : TwoSidedIdeal B) (r : K) {x : B} (hx : x ∈ P) : r • x ∈ P := by
  rw [Algebra.smul_def]
  exact P.mul_mem_left _ _ hx

section TensorIdeal

variable {D : Type} [Ring D] [Algebra K D]

private def tensorIdeal (K D : Type) [Field K] [Ring D] [Algebra K D] [Algebra K B]
    (P : TwoSidedIdeal B) : Ideal (B ⊗[K] D) where
  carrier := Submodule.span K {z | ∃ x ∈ P, ∃ t : D, z = x ⊗ₜ[K] t}
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' a z hz := by
    let U := Submodule.span K {z | ∃ x ∈ P, ∃ t : D, z = x ⊗ₜ[K] t}
    change a * z ∈ U
    induction hz using Submodule.span_induction with
    | zero => rw [mul_zero]; exact U.zero_mem
    | add _ _ _ _ hx hy => rw [mul_add]; exact U.add_mem hx hy
    | smul r _ _ hx => rw [mul_smul_comm]; exact U.smul_mem r hx
    | mem z hz =>
      obtain ⟨x, hx, t, rfl⟩ := hz
      induction a using TensorProduct.inductionOn with
      | add _ _ hx hy => rw [add_mul]; exact U.add_mem hx hy
      | tmul y s =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.subset_span ⟨y * x, P.mul_mem_left _ _ hx, s * t, rfl⟩

private theorem tensor_mem (P : TwoSidedIdeal B) (x : B) (hx : x ∈ P) (t : D) :
    x ⊗ₜ[K] t ∈ tensorIdeal K D P :=
  Submodule.subset_span (R := K) (s := {z | ∃ x ∈ P, ∃ t : D, z = x ⊗ₜ[K] t}) ⟨x, hx, t, rfl⟩

private theorem extract_mem (P : TwoSidedIdeal B) (x : B) (t : D)
    (h : x ⊗ₜ[K] t ∈ tensorIdeal K D P) (φ : Module.Dual K D) (hφ : φ t = 1) : x ∈ P := by
  let f := (TensorProduct.rid K B).toLinearMap ∘ₗ φ.lTensor B
  have he (x : B) (u : D) : f (x ⊗ₜ[K] u) = φ u • x := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul]
  have aux (z : B ⊗[K] D) (hz : z ∈ tensorIdeal K D P) : f z ∈ P := by
    change z ∈ Submodule.span K {z | ∃ x ∈ P, ∃ t : D, z = x ⊗ₜ[K] t} at hz
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero]; exact P.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
    | smul r _ _ hx => rw [map_smul]; exact scalar_mem P r hx
    | mem z hz =>
      obtain ⟨y, hy, u, rfl⟩ := hz
      rw [he]
      exact scalar_mem P _ hy
  simpa only [he, hφ, one_smul] using aux _ h

end TensorIdeal

private abbrev Ext (K : Type) [Field K] (j : ℕ) := ExteriorAlgebra K (Fin j → K)

private def markedLie (E O : Submodule K B) (j : ℕ) : LieSubalgebra K (B ⊗[K] Ext K j) :=
  LieSubalgebra.lieSpan K _ ({z | ∃ x ∈ E, z = x ⊗ₜ[K] 1} ∪
    {z | ∃ x ∈ O, ∃ v : Fin j → K, z = x ⊗ₜ[K] ExteriorAlgebra.ι K v})

/- A top degree basis element supplies both the labels and the coefficient to extract. -/
private theorem labels (K : Type) [Field K] (j : ℕ) :
    ∃ (vs : List (Fin j → K)) (φ : Module.Dual K (Ext K j)),
      vs.length = j ∧ φ (vs.map (ExteriorAlgebra.ι K)).prod = 1 := by
  let e := Pi.basisFun K (Fin j)
  let s := (Finset.univ : Finset (Fin j))
  have hs : s.card = j := by simp [s]
  have h := ExteriorAlgebra.basis_apply_ofCard e hs
  unfold ExteriorAlgebra.ιMulti_family at h
  rw [ExteriorAlgebra.ιMulti_apply] at h
  let v := e ∘ Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hs)
  refine ⟨List.ofFn v, e.ExteriorAlgebra.coord s, List.length_ofFn, ?_⟩
  rw [List.map_ofFn]
  change e.ExteriorAlgebra.coord s (List.ofFn fun i => ExteriorAlgebra.ι K (v i)).prod = 1
  rw [← show e.ExteriorAlgebra s = (List.ofFn fun i => ExteriorAlgebra.ι K (v i)).prod from h]
  simp [Module.Basis.coord_apply]

/- Choose a parity for each occurrence and reserve one label for each odd occurrence. -/
private theorem mark_word (E O : Submodule K B) (xs : List B) (hx : ∀ x ∈ xs, x ∈ E ∨ x ∈ O) :
    ∃ k : ℕ, ∀ (j : ℕ) (vs : List (Fin j → K)), vs.length = k →
      ∃ ys : List (markedLie E O j), ys.length = xs.length ∧
        (ys.map Subtype.val).prod = xs.prod ⊗ₜ[K] (vs.map (ExteriorAlgebra.ι K)).prod ∧
        ∀ z ∈ ys, ∃ x ∈ xs, ∃ t : Ext K j, z.val = x ⊗ₜ[K] t := by
  induction xs with
  | nil =>
    refine ⟨0, fun j vs hv => ?_⟩
    rw [List.length_eq_zero_iff.mp hv]
    exact ⟨[], rfl, by simp only [List.map_nil, List.prod_nil, Algebra.TensorProduct.one_def],
      by simp⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    obtain ⟨k, hk⟩ := ih hx.2
    rcases hx.1 with he | ho
    · refine ⟨k, fun j vs hv => ?_⟩
      obtain ⟨ys, hy, hp, hm⟩ := hk j vs hv
      let a : markedLie E O j := ⟨x ⊗ₜ[K] 1, LieSubalgebra.subset_lieSpan (.inl ⟨x, he, rfl⟩)⟩
      refine ⟨a :: ys, by simp [hy], ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, hp, List.prod_cons]
        change x ⊗ₜ[K] (1 : Ext K j) * _ = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      · rw [List.forall_mem_cons]
        refine ⟨⟨x, List.mem_cons_self, 1, rfl⟩, fun z hz => ?_⟩
        obtain ⟨y, hy', t, h⟩ := hm z hz
        exact ⟨y, List.mem_cons_of_mem _ hy', t, h⟩
    · refine ⟨k + 1, fun j vs hv => ?_⟩
      cases vs with
      | nil => simp at hv
      | cons v vs =>
        obtain ⟨ys, hy, hp, hm⟩ := hk j vs (Nat.succ.inj hv)
        let a : markedLie E O j := ⟨x ⊗ₜ[K] ExteriorAlgebra.ι K v,
          LieSubalgebra.subset_lieSpan (.inr ⟨x, ho, v, rfl⟩)⟩
        refine ⟨a :: ys, by simp [hy], ?_, ?_⟩
        · rw [List.map_cons, List.prod_cons, hp, List.prod_cons, List.map_cons, List.prod_cons]
          exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
        · rw [List.forall_mem_cons]
          refine ⟨⟨x, List.mem_cons_self, ExteriorAlgebra.ι K v, rfl⟩, fun z hz => ?_⟩
          obtain ⟨y, hy', t, h⟩ := hm z hz
          exact ⟨y, List.mem_cons_of_mem _ hy', t, h⟩

private theorem marked_product {n m : ℕ} (cyc : CyclicBound K n m) (E O : Submodule K B)
    (henv : ∀ j : ℕ, ∀ z ∈ markedLie E O j, z ^ n = 0) (P : TwoSidedIdeal B)
    (b : B) (xs : List B) (hl : xs.length = m) (hx : ∀ x ∈ xs, x ∈ E ∨ x ∈ O)
    (hb : ∀ x ∈ xs, x * b ∈ P) (ys : List B) (hy : ∀ y ∈ ys, y ∈ E ∨ y ∈ O) :
    xs.prod * ys.prod * b ∈ P := by
  obtain ⟨k, hk⟩ := mark_word E O xs hx
  obtain ⟨l, hl'⟩ := mark_word E O ys hy
  obtain ⟨vs, φ, hv, hφ⟩ := labels K (k + l)
  obtain ⟨us, hu, hp, he⟩ := hk (k + l) (vs.take k) (by simp [hv])
  obtain ⟨ws, _, hq, _⟩ := hl' (k + l) (vs.drop k) (by simp [hv])
  have hz : ∀ u ∈ us, u.val * (b ⊗ₜ[K] 1) ∈ tensorIdeal K (Ext K (k + l)) P := by
    intro u h
    obtain ⟨x, hxs, t, ht⟩ := he u h
    rw [ht, Algebra.TensorProduct.tmul_mul_tmul]
    exact tensor_mem P _ (hb x hxs) _
  have hc := cyclic_mod cyc _ (henv (k + l)) _ _ us ws hz (hu.trans hl)
  rw [hp, hq, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    ← List.prod_append (l₁ := (vs.take k).map (ExteriorAlgebra.ι K)), ← List.map_append,
    List.take_append_drop] at hc
  exact extract_mem P _ _ hc φ hφ

private theorem marked_stabilizer {n m : ℕ} (cyc : CyclicBound K n m) (E O : Submodule K B)
    (henv : ∀ j : ℕ, ∀ z ∈ markedLie E O j, z ^ n = 0)
    (hgen : Algebra.adjoin K {x | x ∈ E ∨ x ∈ O} = ⊤) (P : TwoSidedIdeal B)
    (b : B) (xs : List B) (hl : xs.length = m) (hx : ∀ x ∈ xs, x ∈ E ∨ x ∈ O)
    (hb : ∀ x ∈ xs, x * b ∈ P) (a : B) : xs.prod * a * b ∈ P := by
  let S := {x | x ∈ E ∨ x ∈ O}
  have word (r : B) (hr : r ∈ Submonoid.closure S) :
      ∃ ys : List B, (∀ y ∈ ys, y ∈ S) ∧ ys.prod = r := by
    induction hr using Submonoid.closure_induction with
    | mem r hr => exact ⟨[r], by simpa using hr, List.prod_singleton⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul _ _ _ _ h₁ h₂ =>
      obtain ⟨ys, hys, rfl⟩ := h₁
      obtain ⟨zs, hzs, rfl⟩ := h₂
      exact ⟨ys ++ zs, List.forall_mem_append.mpr ⟨hys, hzs⟩, List.prod_append⟩
  have ha : a ∈ Submodule.span K (Submonoid.closure S : Set B) := by
    rw [← Algebra.adjoin_eq_span]
    change a ∈ Algebra.adjoin K {x | x ∈ E ∨ x ∈ O}
    rw [hgen]
    trivial
  induction ha using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨ys, hy, rfl⟩ := word r hr
    exact marked_product cyc E O henv P b xs hl hx hb ys hy
  | zero => rw [mul_zero, zero_mul]; exact P.zero_mem
  | add _ _ _ _ hv hw => rw [mul_add, add_mul]; exact P.add_mem hv hw
  | smul r _ _ hv => rw [mul_smul_comm, smul_mul_assoc]; exact scalar_mem P r hv

private theorem marked_even {n : ℕ} (E O : Submodule K B)
    (henv : ∀ j : ℕ, ∀ z ∈ markedLie E O j, z ^ n = 0) (x : B) (hx : x ∈ E) : x ^ n = 0 := by
  have he := henv 0 (x ⊗ₜ[K] 1) (LieSubalgebra.subset_lieSpan (.inl ⟨x, hx, rfl⟩))
  rw [Algebra.TensorProduct.tmul_pow, one_pow] at he
  obtain ⟨vs, φ, hv, hφ⟩ := labels K 0
  rw [List.length_eq_zero_iff.mp hv, List.map_nil, List.prod_nil] at hφ
  have hf := congrArg (fun z => TensorProduct.rid K B (φ.lTensor B z)) he
  simpa only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hφ, one_smul, map_zero] using hf

/-- The cyclic and envelope bounds give a vanishing length for each finite homogeneous alphabet. -/
public theorem finite_alphabet [CharZero K] (n m : ℕ)
    (cyc : ∀ (L : Type) [LieRing L] [LieAlgebra K L] (M : Type) [AddCommGroup M]
      [Module K M] [LieRingModule L M] [LieModule K L M],
      (∀ (x : L) (u : M), (toEnd K L M x ^ n) u = 0) → ∀ (v : M) (xs : List L),
      (∀ x ∈ xs, ⁅x, v⁆ = 0) → xs.length = m → ∀ ys : List L,
      (xs.map (toEnd K L M)).prod ((ys.map (toEnd K L M)).prod v) = 0)
    (B : Type) [Ring B] [Algebra K B] (E O : Submodule K B)
    (hee : ∀ x ∈ E, ∀ y ∈ E, x * y - y * x ∈ E)
    (heo : ∀ x ∈ E, ∀ y ∈ O, x * y - y * x ∈ O)
    (hoo : ∀ x ∈ O, ∀ y ∈ O, x * y + y * x ∈ E)
    (henv : ∀ j : ℕ, ∀ z ∈ LieSubalgebra.lieSpan K (B ⊗[K] ExteriorAlgebra K (Fin j → K))
      ({z | ∃ x ∈ E, z = x ⊗ₜ[K] 1} ∪
       {z | ∃ x ∈ O, ∃ v : Fin j → K, z = x ⊗ₜ[K] ExteriorAlgebra.ι K v}), z ^ n = 0)
    (hgen : Algebra.adjoin K {x | x ∈ E ∨ x ∈ O} = ⊤)
    (ι : Type) [Finite ι] (g : ι → B) (hg : ∀ i, g i ∈ E ∨ g i ∈ O) :
    ∃ k : ℕ, ∀ xs : List ι, xs.length = k → (xs.map g).prod = 0 := by
  by_contra! h
  obtain ⟨P, hp, hs⟩ := prime_of_words g h
  obtain ⟨xs, hl, hx⟩ := hs m
  apply hx
  refine prime_words P hp E O hee heo hoo n m ?_ ?_ (xs.map g) (by simpa using hl) ?_
  · exact marked_even E O henv
  · exact marked_stabilizer (n := n) cyc E O henv hgen P
  · intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact hg i

end LieAlgebra.BoundedEngel.Internal
