/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CanonicalForms
import MathlibExt.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat

/-!
# The pairing given by a system of canonical forms

Let `S` be a system of canonical forms for a head action on a simplicial set `X`, and let `Y` be the
subcomplex of the simplices of status `base`, those obtained from vertices by strict composition.
The simplices of type (I) and (II) defined by the status form a regular pairing of the simplices of
`X` which do not belong to `Y`. Hence a map `Y ⟶ U` extends to `X`, relatively to an inner fibration
of quasicategories, if it sends the edges `S.path x` to equivalences (`SSet.CanSystem.exists_lift`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

variable {X : SSet.{u}}

namespace CanSystem
variable {H : HeadAction X} (S : CanSystem H) {n : ℕ}

private lemma cons_mem_degenerate_of_eq {v : X _⦋1⦌} {z : X _⦋n⦌} (h : v = X.σ 0 (initVertex z)) :
    H.cons v z ∈ X.degenerate _ := by
  rw [h, H.cons_id]; exact X.σ_mem_degenerate _ _

private lemma mem_degenerate_of_status {z : X _⦋n⦌} (h : S.status n z = .deg) :
    z ∈ X.degenerate _ := by
  induction n with
  | zero => simp [status] at h
  | succ n ih =>
    by_cases hz : H.Strict z
    · obtain ⟨v, z, hv, rfl⟩ := strict_elim hz
      rw [S.status_cons v z hv] at h
      cases hb : S.status n z with
      | base => rw [hb] at h; cases h
      | deg => exact H.cons_mem_degenerate _ _ hv (ih hb)
      | one i | two k y i =>
        rw [hb] at h; simp only [step] at h; split_ifs at h with hv'
        exact cons_mem_degenerate_of_eq hv'
      | s0 k x =>
        rw [hb] at h; simp only [step] at h; split_ifs at h with hv'
        obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv hb
        exact cons_mem_degenerate_of_eq ((h₁.eq_id (hv.trans h₃) hv').trans (by rw [h₃]))
    · by_contra hd
      by_cases hc : S.can z = z
      · rw [(S.status_nonstrict hz hd).1 hc] at h; cases h
      · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h

private lemma status_edge (u : X _⦋1⦌) : S.status 1 u = .base := by
  have h : X.δ 0 u = initVertex (X.δ 0 u) := (initVertex_zero _).symm
  have : u = H.cons u (X.δ 0 u) := (H.pre_σ u).symm
  rw [this, S.status_cons _ _ h]
  rfl

private lemma two_bound {z : X _⦋n⦌} {k i : ℕ} {y : X _⦋n + 1⦌} (h : S.status n z = .two k y i) :
    i + k ≤ n := by
  induction n generalizing i with
  | zero => simp [status] at h
  | succ n ih =>
    by_cases hz : H.Strict z
    · obtain ⟨v, z, hv, rfl⟩ := strict_elim hz
      rw [S.status_cons v z hv] at h
      cases hb : S.status n z with
      | base | deg | one i =>
        rw [hb] at h; simp only [step] at h; first | (split_ifs at h) | (cases h)
      | two k y i =>
        rw [hb] at h; simp only [step] at h; split_ifs at h
        cases h
        have := ih hb
        omega
      | s0 k' x' =>
        rw [hb] at h; simp only [step] at h; split_ifs at h
        cases h
        have := (S.s0_inv hb).2.2.2
        omega
    · by_cases hd : z ∈ X.degenerate _
      · rw [status, ite_eq_right hz, ite_eq_left hd] at h; cases h
      by_cases hc : S.can z = z
      · rw [(S.status_nonstrict hz hd).1 hc] at h; cases h
      · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h
        omega

/- The simplex `z` is of type (II), the simplex `y` is the simplex of type (I) attached to `z`, and
`z` is the face of `y` with index `i`. The parameter `k` is the one of the status of `z`. -/
private def Pair (z : X _⦋n⦌) (y : X _⦋n + 1⦌) (i k : ℕ) : Prop :=
  (∃ x : X _⦋k + 1⦌, S.status n z = .s0 k x ∧ y = H.cons (S.path x) z ∧ i = 0) ∨
    S.status n z = .two k y i

variable {S}

private lemma Pair.status_one {z : X _⦋n⦌} {y : X _⦋n + 1⦌} {i k : ℕ} (h : S.Pair z y i k) :
    S.status (n + 1) y = .one i := by
  obtain ⟨x, h, rfl, rfl⟩ | h := h
  · have := (S.s0_inv h).1
    exact S.status_path h this.δ_zero_path this.pre_path
  · exact (S.two_spec h).1

private lemma Pair.δ_eq {z : X _⦋n⦌} {y : X _⦋n + 1⦌} {i k : ℕ} (h : S.Pair z y i k) :
    ∃ hi : i < n + 2, X.δ ⟨i, hi⟩ y = z := by
  obtain ⟨x, h, rfl, rfl⟩ | h := h
  · have := S.s0_inv h
    exact ⟨by omega, H.δ_zero_cons _ _ (this.1.δ_zero_path.trans this.2.2.1.symm)⟩
  · exact (S.two_spec h).2.2

private lemma Pair.lt {z : X _⦋n⦌} {y : X _⦋n + 1⦌} {i k : ℕ} (h : S.Pair z y i k) :
    k < n ∧ i ≤ n := by
  obtain ⟨x, h, rfl, rfl⟩ | h := h
  · exact ⟨(S.s0_inv h).2.2.2, by omega⟩
  · have := S.two_bound h
    have := (S.two_inv h).1
    omega

private lemma Pair.notMem_degenerate {z : X _⦋n⦌} {y : X _⦋n + 1⦌} {i k : ℕ} (h : S.Pair z y i k) :
    z ∉ X.degenerate _ := by
  intro hd
  obtain ⟨x, h, rfl, rfl⟩ | h := h <;> obtain h' | h' := S.status_of_mem_degenerate hd <;>
    rw [h'] at h <;> cases h

private lemma Pair.unique {z : X _⦋n⦌} {y y' : X _⦋n + 1⦌} {i i' k k' : ℕ} (h : S.Pair z y i k)
    (h' : S.Pair z y' i' k') : y = y' ∧ i = i' ∧ k = k' := by
  obtain ⟨x, h, rfl, rfl⟩ | h := h <;> obtain ⟨x', h', rfl, rfl⟩ | h' := h' <;>
    have e := h.symm.trans h'
  · obtain ⟨rfl, hx⟩ := Status.s0.inj e
    obtain rfl := eq_of_heq hx
    exact ⟨rfl, rfl, rfl⟩
  · cases e
  · cases e
  · obtain ⟨rfl, rfl, rfl⟩ := Status.two.inj e
    exact ⟨rfl, rfl, rfl⟩

private lemma Pair.face {z : X _⦋n⦌} {y : X _⦋n + 1⦌} {i k : ℕ} (h : S.Pair z y i k)
    (j : Fin (n + 2)) (hj : j.val ≠ i) : Small (S.status n (X.δ j y)) k i := by
  obtain ⟨x, h, rfl, rfl⟩ | h := h
  · obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · exact absurd rfl hj
    obtain _ | n := n
    · exact absurd (S.s0_inv h).2.2.2 (Nat.not_lt_zero _)
    · exact S.path_face h j
  · exact S.two_face h j hj

private lemma Pair.small_iff {z : X _⦋n⦌} {y : X _⦋n + 1⦌} {i k : ℕ} (h : S.Pair z y i k)
    (k' i' : ℕ) : Small (S.status n z) k' i' ↔ k < k' ∨ (k = k' ∧ i < i') := by
  obtain ⟨x, h, rfl, rfl⟩ | h := h <;> rw [h] <;> exact Iff.rfl

private lemma exists_pair (z : X _⦋n⦌) (h : S.status n z ≠ .base) (hd : z ∉ X.degenerate _) :
    (∃ (y : X _⦋n + 1⦌) (i k : ℕ), S.Pair z y i k) ∨
      ∃ (m : ℕ) (w : X _⦋m⦌) (y : X _⦋m + 1⦌) (i k : ℕ), S.Pair w y i k ∧ (SSet.S.mk z : X.S) =
        SSet.S.mk y := by
  cases hb : S.status n z with
  | base => exact absurd hb h
  | deg => exact absurd (S.mem_degenerate_of_status hb) hd
  | s0 k x => exact .inl ⟨_, 0, k, .inl ⟨x, hb, rfl, rfl⟩⟩
  | two k y i => exact .inl ⟨y, i, k, .inr hb⟩
  | one i =>
    right
    obtain _ | n := n
    · simp [status] at hb
    obtain ⟨rfl, k, x, h₁, h₂, h₃⟩ | ⟨h₁, hi, k, h₂⟩ := S.one_spec hb
    · exact ⟨n, _, _, 0, k, .inl ⟨x, h₁, rfl, rfl⟩, by rw [← h₃]⟩
    · exact ⟨n, _, _, i, k, .inr h₂, rfl⟩

section pairing
variable (S) (Y : X.Subcomplex)

/- The simplices of type (II), with the attached simplices of type (I). -/
private structure Cell where
  /- The dimension of the simplex of type (II). -/
  n : ℕ
  /- The simplex of type (II). -/
  z : X _⦋n⦌
  /- The simplex of type (I). -/
  y : X _⦋n + 1⦌
  /- The index of `z` as a face of `y`. -/
  i : ℕ
  /- The parameter of the status of `z`. -/
  k : ℕ
  pair : S.Pair z y i k

variable {S}

private lemma Cell.ext' {a b : S.Cell} (h : (SSet.S.mk a.z : X.S) = SSet.S.mk b.z) : a = b := by
  obtain ⟨n, z, y, i, k, h₁⟩ := a
  obtain ⟨n', z', y', i', k', h₂⟩ := b
  obtain rfl : n = n' := SSet.S.dim_eq_of_mk_eq h
  obtain rfl : z = z' := (SSet.S.ext_iff _ _).mp h
  obtain ⟨rfl, rfl, rfl⟩ := h₁.unique h₂
  rfl

/- The index of the simplex of type (II) as a face of the simplex of type (I). -/
private def Cell.index (a : S.Cell) : Fin (a.n + 2) := ⟨a.i, a.pair.δ_eq.choose⟩

private lemma Cell.δ_index (a : S.Cell) : X.δ a.index a.y = a.z := a.pair.δ_eq.choose_spec

variable (hY : ∀ {n : ℕ} (z : X _⦋n⦌), z ∈ Y.obj _ ↔ S.status n z = .base)

/- The pairing core given by the simplices of type (I) and (II). -/
private def pairingCore : Y.PairingCore where
  ι := S.Cell
  dim a := a.n
  simplex a := a.y
  index a := a.index
  nonDegenerate₁ a h := by
    obtain h | h := S.status_of_mem_degenerate h <;> rw [a.pair.status_one] at h <;> cases h
  nonDegenerate₂ a h := by
    rw [a.δ_index] at h
    exact a.pair.notMem_degenerate h
  notMem₁ a h := by
    rw [hY, a.pair.status_one] at h; cases h
  notMem₂ a h := by
    rw [a.δ_index, hY] at h
    obtain ⟨x, h', -, -⟩ | h' := a.pair <;> rw [h'] at h <;> cases h
  injective_type₁' {a b} h := by
    apply Cell.ext'
    obtain ⟨n, z, y, i, k, h₁⟩ := a
    obtain ⟨n', z', y', i', k', h₂⟩ := b
    obtain rfl : n = n' := Nat.succ.inj (SSet.S.dim_eq_of_mk_eq h)
    obtain rfl : y = y' := (SSet.S.ext_iff _ _).mp h
    obtain rfl : i = i' := Status.one.inj (h₁.status_one.symm.trans h₂.status_one)
    obtain ⟨_, rfl⟩ := h₁.δ_eq
    obtain ⟨_, rfl⟩ := h₂.δ_eq
    rfl
  injective_type₂' {a b} h := by
    rw [a.δ_index, b.δ_index] at h
    exact Cell.ext' h
  type₁_ne_type₂' a b h := by
    rw [b.δ_index] at h
    obtain ⟨n, z, y, i, k, h₁⟩ := a
    obtain ⟨n', z', y', i', k', h₂⟩ := b
    obtain rfl : n + 1 = n' := SSet.S.dim_eq_of_mk_eq h
    obtain rfl : y = z' := (SSet.S.ext_iff _ _).mp h
    obtain ⟨x, h', -, -⟩ | h' := h₂ <;> rw [h₁.status_one] at h' <;> cases h'
  surjective' x := by
    obtain ⟨n, z, hz₁, hz₂, rfl⟩ := x.mk_surjective
    obtain ⟨y, i, k, h⟩ | ⟨m, w, y, i, k, h, h'⟩ := S.exists_pair z (fun h => hz₂ ((hY z).mpr h))
      hz₁
    · exact ⟨⟨n, z, y, i, k, h⟩, .inr (by rw [Cell.δ_index]; rfl)⟩
    · exact ⟨⟨m, w, y, i, k, h⟩, .inl h'⟩

private instance isProper_pairingCore : (S.pairingCore Y hY).IsProper where
  isUniquelyCodimOneFace a := by
    refine (SSet.S.IsUniquelyCodimOneFace.iff _ _).mpr ⟨a.index, rfl, fun j hj => ?_⟩
    replace hj : X.δ j a.y = a.z := hj.trans a.δ_index
    obtain ⟨n, z, y, i, k, h⟩ := a
    by_contra hne
    have := h.face j (fun h => hne (Fin.ext h))
    replace this : Small (S.status n z) k i := (congrArg (fun w => Small (S.status n w) k i) hj).mp
      this
    rw [h.small_iff] at this
    omega

/- The rank function of the pairing core. -/
private def weakRank : (S.pairingCore Y hY).WeakRankFunction ℕ where
  rank a := a.k * (a.n + 2) + a.i
  lt {a b} h hd := by
    obtain ⟨h₁, h₂⟩ := h
    change a.n = b.n at hd
    obtain ⟨f, hf, hf'⟩ := SSet.N.le_iff_exists_mono.1 h₂.le
    obtain ⟨n, z, y, i, k, ha⟩ := a
    obtain ⟨n', z', y', i', k', hb⟩ := b
    obtain rfl : n = n' := hd
    obtain ⟨j, rfl⟩ := SimplexCategory.eq_δ_of_mono f
    replace hf' : X.δ j y' = z := hf'.trans (Cell.δ_index ⟨n, z, y, i, k, ha⟩)
    have hj : j.val ≠ i' := by
      rintro hj
      apply h₁
      apply Cell.ext'
      refine congrArg _ (hf'.symm.trans (Eq.trans ?_ (Cell.δ_index ⟨n, z', y', i', k', hb⟩)))
      exact congrArg (fun j => X.δ j y') (Fin.ext hj)
    have := (congrArg (fun w => Small (S.status n w) k' i') hf').mp (hb.face j hj)
    rw [ha.small_iff] at this
    have := ha.lt
    have := hb.lt
    change k * (n + 2) + i < k' * (n + 2) + i'
    obtain h | ⟨rfl, h⟩ := ‹k < k' ∨ _›
    · have : (k + 1) * (n + 2) ≤ k' * (n + 2) := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this
      omega
    · omega

private instance isRegular_pairingCore : (S.pairingCore Y hY).IsRegular :=
  (S.weakRank Y hY).isRegular

open MathlibExt.AlgebraicTopology.QuasicategoricalModels

include hY in
/- Let `S` be a system of canonical forms on `X`, and `Y` the subcomplex of `X` whose simplices are
those of status `base`. Let `p : U ⟶ V` be an inner fibration of quasicategories. A lifting problem
of `Y.ι` against `p`, given by `f : Y ⟶ U` and `g : X ⟶ V`, has a solution if `f` sends the edge
`S.path x` to an equivalence of `U` for every canonical simplex `x` which is not strict and for
which `S.path x` belongs to `Y`. -/
theorem exists_lift {U V : SSet.{u}} {p : U ⟶ V} [InnerFibration p] [Quasicategory V]
    (f : (Y : SSet.{u}) ⟶ U) (g : X ⟶ V) (hf : f ≫ p = Y.ι ≫ g)
    (he : ∀ {k : ℕ} (x : X _⦋k + 1⦌), S.IsCan x → ¬ H.Strict x → ∀ hp : S.path x ∈ Y.obj (op ⦋1⦌),
      IsEquivalenceEdge U (f.app _ ⟨S.path x, hp⟩)) :
    ∃ F : X ⟶ U, Y.ι ≫ F = f ∧ F ≫ p = g := by
  refine (S.pairingCore Y hY).exists_lift hf ?_
  rintro ⟨n, z, y, i, k, h⟩
  change Subcomplex.CellLift p f g n (Cell.index ⟨n, z, y, i, k, h⟩) y
  have hin := h.lt
  obtain ⟨x, h, rfl, rfl⟩ | h := h
  · obtain _ | n := n
    · exact absurd hin.1 (Nat.not_lt_zero _)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv h
    have hp : X.δ 0 (S.path x) = initVertex z := h₁.δ_zero_path.trans h₃.symm
    have hE : X.map (firstEdge (n + 1)).op (H.cons (S.path x) z) = S.path x := H.initEdge_cons _ _
      hp
    have hm : S.path x ∈ Y.obj (op ⦋1⦌) := (hY _).mpr (S.status_edge _)
    refine cellLift_of_special _ (by rw [hE]; exact hm) ?_
    convert he x h₁ h₂ hm
  · refine cellLift_of_inner _ ?_ ?_ _
    · have := (S.two_inv h).2
      rw [Fin.lt_def]; exact this
    · rw [Fin.lt_def]; exact Nat.lt_succ_of_le hin.2

end pairing

end CanSystem

end SSet
