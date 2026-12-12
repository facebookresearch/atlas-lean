/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Nondegenerate subspaces of a finite symplectic space

Count incidences between a nondegenerate subspace and an ordered pair of its vectors pairing
to one. The pair spans a nondegenerate plane, and removing that plane reduces both dimensions
by two. This yields the Gaussian binomial count without assuming an order formula for the
symplectic group.
-/

open Module Submodule
open LinearMap (BilinForm)

namespace LinearMap.BilinForm.SympSubspaceCount

open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private abbrev Pair (B : LinearMap.BilinForm K V) := {p : V × V // B p.1 p.2 = 1}

private abbrev ND (B : LinearMap.BilinForm K V) (s : ℕ) :=
  {U : Submodule K V // (B.restrict U).Nondegenerate ∧ finrank K U = 2 * s}

private abbrev plane {B : LinearMap.BilinForm K V} (p : Pair B) :=
  span K ({p.val.1, p.val.2} : Set V)

private def incidenceEquiv (B : LinearMap.BilinForm K V) (s : ℕ) :
    (Σ U : ND B s, Pair (B.restrict U.val)) ≃
      (Σ p : Pair B, {U : ND B s // plane p ≤ U.val}) where
  toFun x := ⟨⟨(x.2.val.1.val, x.2.val.2.val), x.2.prop⟩, x.1,
    span_le.mpr (by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | he
      · exact x.2.val.1.prop
      · exact (Set.mem_singleton_iff.mp he) ▸ x.2.val.2.prop)⟩
  invFun x := ⟨x.2.val, ⟨(⟨x.1.val.1, x.2.prop (subset_span (Set.mem_insert _ _))⟩,
    ⟨x.1.val.2, x.2.prop (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩),
    x.1.prop⟩⟩
  left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl

private theorem count_incidence [_root_.Finite K] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (r c f : ℕ)
    (hU : ∀ U : ND B r, Nat.card (Pair (B.restrict U.val)) = f)
    (hP : ∀ p : Pair B, Nat.card {U : ND B r // plane p ≤ U.val} = c) :
    Nat.card (ND B r) * f = Nat.card (Pair B) * c := by
  classical
  have : _root_.Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite (ND B r)
  let _ := Fintype.ofFinite (Pair B)
  have h := Nat.card_congr (incidenceEquiv B r)
  rwa [Nat.card_sigma, Nat.card_sigma, Finset.sum_const_nat (fun i _ => hU i),
    Finset.sum_const_nat (fun i _ => hP i), Finset.card_univ, Finset.card_univ,
    Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at h

private theorem count_zero (B : LinearMap.BilinForm K V) [FiniteDimensional K V] :
    Nat.card (ND B 0) = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨⊥, ?_, by simp⟩, fun U => ?_⟩
  · exact ⟨fun _ _ => Subsingleton.elim .., fun _ _ => Subsingleton.elim ..⟩
  · exact Subtype.ext (Submodule.finrank_eq_zero.mp (by simpa using U.prop.2))

private def pairFactor (q m : ℕ) := (q ^ (2 * m) - 1) * q ^ (2 * m - 1)

private theorem card_pair [Finite K] [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) {m : ℕ} (hd : Module.finrank K V = 2 * m) :
    Nat.card (Pair B) = pairFactor (Nat.card K) m := by
  classical
  have : Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite V
  let e : Pair B ≃ (Σ x : {v : V // v ≠ 0}, {y : V // B x.1 y = 1}) :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨⟨x, fun hx => by simp [hx] at h⟩, y, h⟩
      invFun := fun ⟨x, y⟩ => ⟨(x.1, y.1), y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfiber (x : {v : V // v ≠ 0}) :
      Nat.card {y : V // B x.1 y = 1} = Nat.card K ^ (2 * m - 1) := by
    have hn : B x.1 ≠ 0 := fun h => x.2 (hB.1 _ fun y => DFunLike.congr_fun h y)
    have he : {y : V // B x.1 y = 1} ≃ LinearMap.ker (B x.1) :=
      AddMonoidHom.fiberEquivKerOfSurjective (f := (B x.1).toAddMonoidHom)
        (LinearMap.surjective hn) 1
    have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    rw [Nat.card_congr he, Module.natCard_eq_pow_finrank (K := K)]
    congr 1
    omega
  have hcount : Fintype.card {v : V // v ≠ 0} = Nat.card K ^ (2 * m) - 1 := by
    rw [Fintype.card_subtype_compl (fun v : V => v = 0), Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K), hd]
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, hcount, pairFactor]

section Plane

variable {B : BilinForm K V}

variable (ha : B.IsAlt) (p : {q : V × V // B q.1 q.2 = 1})
include ha

/-- The two vectors of a normalized alternating pair span a plane. -/
private theorem finrank_H : finrank K (plane p) = 2 := by
  obtain ⟨⟨x, y⟩, hxy⟩ := p
  change B x y = 1 at hxy
  have hyx : B y x = -1 := by rw [← ha.neg_eq, hxy]
  have hli : LinearIndependent K ![x, y] := LinearIndependent.pair_iff.mpr fun a c hac => by
    have hc := congrArg (B x) hac
    have ha' := congrArg (B y) hac
    exact ⟨by simpa [ha.self_eq_zero, hyx] using ha', by simpa [ha.self_eq_zero, hxy] using hc⟩
  have h := finrank_span_eq_card hli
  rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at h

variable [FiniteDimensional K V]

/-- The form restricted to the plane is already nondegenerate. -/
private theorem nondegenerate_restrict_H : (B.restrict (plane p)).Nondegenerate := by
  have hAlt : (B.restrict (plane p)).IsAlt := fun x => ha.self_eq_zero x.val
  apply hAlt.nondegenerate_of_finrank_eq_two _ (finrank_H ha p)
  intro hzero
  let x : plane p := ⟨p.1.1, subset_span (by simp)⟩
  let y : plane p := ⟨p.1.2, subset_span (by simp)⟩
  have h : B p.1.1 p.1.2 = 0 := LinearMap.congr_fun₂ hzero x y
  exact one_ne_zero (p.2.symm.trans h)

/-- Removing a normalized plane decreases the dimension by two. -/
private theorem finrank_orthogonal_H (hn : B.Nondegenerate) {n : ℕ}
    (hd : finrank K V = 2 * (n + 1)) :
    finrank K (B.orthogonal (plane p)) = 2 * n := by
  rw [finrank_orthogonal hn, finrank_H ha p, hd]
  omega

/-- The orthogonal complement of a normalized plane is again nondegenerate. -/
private theorem nondegenerate_restrict_orthogonal_H (hn : B.Nondegenerate) :
    (B.restrict (B.orthogonal (plane p))).Nondegenerate := by
  rw [restrict_nondegenerate_iff_isCompl_orthogonal ha.isRefl, orthogonal_orthogonal hn ha.isRefl]
  exact (isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl
    (nondegenerate_restrict_H ha p)).symm

end Plane

section Fiber

variable [FiniteDimensional K V] {B : LinearMap.BilinForm K V}

private theorem restrict_nondegenerate_iff_radical (hB : B.IsRefl) (U : Submodule K V) :
    (B.restrict U).Nondegenerate ↔ ∀ x ∈ U, (∀ y ∈ U, B y x = 0) → x = 0 := by
  rw [restrict_nondegenerate_iff_isCompl_orthogonal hB, isCompl_orthogonal_iff_disjoint hB,
    Submodule.disjoint_def]
  rfl

private def containingPlaneEquiv (hB : B.IsAlt) (H : Submodule K V)
    (hH : (B.restrict H).Nondegenerate) (hd : Module.finrank K H = 2) (r : ℕ) :
    {U : ND B (r + 1) // H ≤ U.val} ≃ ND (B.restrict (B.orthogonal H)) r := by
  let T := B.orthogonal H
  let down (U : Submodule K V) := U.comap T.subtype
  let up (Z : Submodule K T) := H ⊔ Z.map T.subtype
  have hc : IsCompl H T := isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hH
  have up_down (U : Submodule K V) (h : H ≤ U) : up (down U) = U := by
    change H ⊔ (U.comap T.subtype).map T.subtype = U
    rw [Submodule.map_comap_subtype, ← sup_inf_assoc_of_le T h, hc.sup_eq_top, top_inf_eq]
  have down_up (Z : Submodule K T) : down (up Z) = Z := by
    apply Submodule.map_injective_of_injective T.subtype_injective
    change ((H ⊔ Z.map T.subtype).comap T.subtype).map T.subtype = Z.map T.subtype
    rw [Submodule.map_comap_subtype, inf_comm, sup_comm H,
      sup_inf_assoc_of_le H (T.map_subtype_le Z), hc.inf_eq_bot, sup_bot_eq]
  have rank_up (Z : Submodule K T) : Module.finrank K (up Z) = 2 + Module.finrank K Z := by
    have hj : Disjoint H (Z.map T.subtype) := hc.disjoint.mono_right (T.map_subtype_le Z)
    have hr := H.finrank_sup_add_finrank_inf_eq (Z.map T.subtype)
    rw [hj.eq_bot, finrank_bot, add_zero, hd, Submodule.finrank_map_subtype_eq] at hr
    exact hr
  have hT : (B.restrict T).IsRefl := fun x y h => hB.isRefl (x : V) (y : V) h
  have nd_down (U : Submodule K V) (h : H ≤ U) :
      (B.restrict U).Nondegenerate ↔ ((B.restrict T).restrict (down U)).Nondegenerate := by
    rw [restrict_nondegenerate_iff_radical hB.isRefl, restrict_nondegenerate_iff_radical hT]
    constructor
    · intro hU x hx hxorth
      apply Subtype.ext
      apply hU (x : V) hx
      intro y hy
      rw [← up_down U h] at hy
      obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
      change B (a + (b : V)) (x : V) = 0
      rw [map_add, LinearMap.add_apply, x.property a ha, zero_add]
      exact hxorth b hb
    · intro hZ x hx hxorth
      have hxT : x ∈ T := fun y hy => hxorth y (h hy)
      exact congrArg Subtype.val (hZ ⟨x, hxT⟩ hx (fun y hy => hxorth (y : V) hy))
  refine {
    toFun := fun ⟨⟨U, hU, hdU⟩, h⟩ => ⟨down U, (nd_down U h).mp hU, ?_⟩
    invFun := fun ⟨Z, hZ, hdZ⟩ => ⟨⟨up Z, (nd_down (up Z) le_sup_left).mpr ?_, ?_⟩, le_sup_left⟩
    left_inv := fun U => Subtype.ext (Subtype.ext (up_down U.val.val U.property))
    right_inv := fun Z => Subtype.ext (down_up Z.val) }
  · have hr := rank_up (down U)
    rw [up_down U h, hdU] at hr
    change Module.finrank K (down U) = 2 * r
    omega
  · rwa [down_up]
  · rw [rank_up, hdZ]
    omega

private theorem card_containing_plane (hB : B.IsAlt) (H : Submodule K V)
    (hH : (B.restrict H).Nondegenerate) (hd : Module.finrank K H = 2) (r : ℕ) :
    Nat.card {U : ND B (r + 1) // H ≤ U.val} = Nat.card (ND (B.restrict (B.orthogonal H)) r) :=
  Nat.card_congr (containingPlaneEquiv hB H hH hd r)

end Fiber

open MathlibExt

private abbrev answer (q n r : ℕ) :=
  q ^ (2 * r * (n - r)) * MathlibExt.gaussBinom (q ^ 2) n r

private theorem cast_gauss (Q n r : ℕ) :
    ((gaussBinom Q n r : ℕ) : ℤ) = gaussBinom (Q : ℤ) n r := by
  induction n generalizing r with
  | zero => cases r <;> simp
  | succ n ih => cases r <;> simp [gaussBinom_succ_succ, ih]

private theorem gauss_step {Q n r : ℕ} (hQ : 1 < Q) (hr : r ≤ n) :
    gaussBinom Q (n + 1) (r + 1) * (Q ^ (r + 1) - 1) =
      gaussBinom Q n r * (Q ^ (n + 1) - 1) := by
  have hpow (k : ℕ) : 1 < Q ^ (k + 1) := Nat.one_lt_pow (by omega) hQ
  have hP (k : ℕ) : qPochFin (Q : ℤ) k ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [qPochFin_succ]
      apply mul_ne_zero ih
      have hk : (1 : ℤ) < (Q : ℤ) ^ (k + 1) := by exact_mod_cast hpow k
      omega
  have h₀ := gaussBinom_mul_qPochFin_mul_qPochFin (Q : ℤ) n r hr
  have h₁ := gaussBinom_mul_qPochFin_mul_qPochFin (Q : ℤ) (n + 1) (r + 1) (by omega)
  rw [Nat.succ_sub_succ_eq_sub, qPochFin_succ, qPochFin_succ] at h₁
  have hstep : gaussBinom (Q : ℤ) (n + 1) (r + 1) * (1 - (Q : ℤ) ^ (r + 1)) =
      gaussBinom (Q : ℤ) n r * (1 - (Q : ℤ) ^ (n + 1)) := by
    apply mul_right_cancel₀ (mul_ne_zero (hP r) (hP (n - r)))
    rw [← h₀] at h₁
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h₁
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_mul, Nat.cast_sub (hpow r).le, Nat.cast_sub (hpow n).le,
    Nat.cast_one, Nat.cast_pow, cast_gauss]
  simpa only [← neg_sub (1 : ℤ), mul_neg, neg_inj] using hstep

private theorem close_step {q n r c : ℕ} (hq : 1 < q) (hr : r ≤ n)
    (h : c * pairFactor q (r + 1) = pairFactor q (n + 1) * answer q n r) :
    c = answer q (n + 1) (r + 1) := by
  have hpos : 0 < pairFactor q (r + 1) := by
    apply Nat.mul_pos _ (Nat.pow_pos (by omega))
    have hp : 1 < q ^ (2 * (r + 1)) := Nat.one_lt_pow (by omega) hq
    omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h]
  have hg := gauss_step (Q := q ^ 2) (Nat.one_lt_pow (by decide) hq) hr
  simp only [← pow_mul] at hg
  have he : (2 * (n + 1) - 1) + 2 * r * (n - r) =
      2 * (r + 1) * ((n + 1) - (r + 1)) + (2 * (r + 1) - 1) := by
    simp only [Nat.succ_sub_succ_eq_sub, Nat.mul_succ, Nat.add_mul]
    omega
  unfold pairFactor answer
  calc
    _ = (q ^ (2 * (n + 1) - 1) * q ^ (2 * r * (n - r))) *
        (gaussBinom (q ^ 2) n r * (q ^ (2 * (n + 1)) - 1)) := by ac_rfl
    _ = _ := by rw [← pow_add, he, pow_add, ← hg]; ac_rfl

private theorem nd_count (K : Type*) [Field K] [Finite K] (n r : ℕ) (hr : r ≤ n)
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (hd : finrank K V = 2 * n) : Nat.card (ND B r) = answer (Nat.card K) n r := by
  induction n generalizing r V with
  | zero =>
    obtain rfl : r = 0 := by omega
    simpa [answer] using count_zero B
  | succ n ih =>
    cases r with
    | zero => simpa [answer] using count_zero B
    | succ r =>
      have hr' : r ≤ n := by omega
      let q := Nat.card K
      have smaller (p : Pair B) : Nat.card {U : ND B (r + 1) // plane p ≤ U.val} =
          answer q n r := by
        rw [card_containing_plane ha (plane p) (nondegenerate_restrict_H ha p) (finrank_H ha p)]
        exact ih r hr' (B.orthogonal (plane p)) (B.restrict (B.orthogonal (plane p)))
          (fun v => ha.self_eq_zero v.val) (nondegenerate_restrict_orthogonal_H ha p hn)
          (finrank_orthogonal_H ha p hn hd)
      have fibers (U : ND B (r + 1)) :
          Nat.card (Pair (B.restrict U.val)) = pairFactor q (r + 1) := card_pair U.prop.1 U.prop.2
      have h := count_incidence B (r + 1) (answer q n r) (pairFactor q (r + 1)) fibers smaller
      rw [card_pair hn hd] at h
      exact close_step Finite.one_lt_card hr' h

end LinearMap.BilinForm.SympSubspaceCount

namespace LinearMap.BilinForm

open Module SympSubspaceCount

/-- **Nondegenerate subspaces of a finite symplectic space.** Let $B$ be a nondegenerate
alternating bilinear form on a $2n$-dimensional vector space over a field of order $q$.
For $0\le r\le n$, the number of $2r$-dimensional subspaces on which $B$ restricts to a
nondegenerate form is

$$q^{2r(n-r)}\binom nr_{q^2}.$$

Alternation requires $B(v,v)=0$ in every characteristic. The zero subspace and the whole
space each contribute one at their respective endpoints, also when $n=0$.

Source: S. P. Glasby, A. C. Niemeyer and C. E. Praeger, *Random generation of direct sums of
finite non-degenerate subspaces*, Linear Algebra and its Applications 649 (2022), 408–432,
[DOI](https://doi.org/10.1016/j.laa.2022.05.016), read in
[arXiv:2111.02198v2](https://arxiv.org/pdf/2111.02198v2), §4, (4) and (6), p. 12, and
Proposition 4.1, pp. 12–13. Proposition 4.1(b) gives the equivalent $\omega$-product count for
even $2\le e\le d-2$. The displayed Gaussian-binomial form uses $d=2n,\ e=2r$; the endpoint
cases $r=0$ and $r=n$ are included here. -/
public theorem natCard_nondegenerate_symplectic_subspace (K V : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (n r : ℕ) (hd : finrank K V = 2 * n) (hr : r ≤ n) :
    Nat.card {U : Submodule K V // (B.restrict U).Nondegenerate ∧ finrank K U = 2 * r} =
      (Nat.card K) ^ (2 * r * (n - r)) * MathlibExt.gaussBinom (Nat.card K ^ 2) n r :=
  nd_count K n r hr V B ha hn hd

end LinearMap.BilinForm
