/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.PairKernel
import MathlibExt.NumberTheory.BoundedTernary.Intertwining
import MathlibExt.NumberTheory.BoundedTernary.LineCount
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Labels for simultaneous conjugacy

Under the hypotheses of `exists_pair_labels`, record the signed
determinant of a primitive intertwiner and a single square root modulo its absolute
value. Equal labels imply simultaneous conjugacy over the integers by a matrix of
determinant one.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2)

variable {n k : ℤ}

-- Keep the determinant outside the type of the intertwiner so two labels can be
-- compared without transporting vectors across equalities of moduli.
private def HasRootKernel (T X : M₂ ℤ) {d : ℕ} (r : ZMod d) : Prop :=
  ∀ (hd : d ≠ 0) (p : d.primeFactors),
    let R := ZMod (p.val ^ d.factorization p.val)
    ∀ w, (Int.castRingHom R).mapMatrix T *ᵥ w = 0 ↔
      (Int.castRingHom R).mapMatrix X *ᵥ w = (ZMod.equivPi d hd r p) • w

private lemma root_of_intertwiner {T X Y X' Y' : M₂ ℤ}
    (hd : T.det ≠ 0) (ht : ∀ p : ℕ, p.Prime → ∃ i j, ¬(p : ℤ) ∣ T i j)
    (hx : X' * T = T * X) (hy : Y' * T = T * Y)
    (hs : X * X = n • (1 : M₂ ℤ)) (hc : IsCoprime (X 1 0) (X 0 0 - X 1 1)) :
    T.det ∣ (X * Y - Y * X).det ∧
      ∃ r : ZMod T.det.natAbs, r ^ 2 = (n : ZMod T.det.natAbs) ∧ HasRootKernel T X r := by
  obtain ⟨hdvd, h⟩ := kernel_eq_eigenspace hd ht hx hy hs hc
  let e := ZMod.equivPi T.det.natAbs (Int.natAbs_ne_zero.mpr hd)
  choose u hu hv using fun p : T.det.natAbs.primeFactors => h p.val p.property
  refine ⟨hdvd, e.symm u, e.injective ?_, ?_⟩
  · rw [map_pow, map_intCast, e.apply_symm_apply]
    exact funext hu
  · intro _ p R w
    change _ ↔ _ = (e (e.symm u) p) • w
    rw [e.apply_symm_apply]
    exact hv p w

private lemma same_label {A B X : M₂ ℤ} {d : ℕ} {r : ZMod d}
    (hd : A.det ≠ 0) (he : B.det = A.det) (h : A.det.natAbs = d)
    (ha : HasRootKernel A X r) (hb : HasRootKernel B X r) :
    ∃ G : M₂ ℤ, G.det = 1 ∧ G * A = B ∧
      ∀ U V W : M₂ ℤ, V * A = A * U → W * B = B * U → W * G = G * V := by
  apply exists_conjugator_of_kernel hd he
  subst d
  intro p hp R w hw
  have h0 := Int.natAbs_ne_zero.mpr hd
  exact (hb h0 ⟨p, hp⟩ w).mpr ((ha h0 ⟨p, hp⟩ w).mp hw)

private abbrev RootLabels (n Δ : ℤ) :=
  Bool × (Σ d : ↥Δ.natAbs.divisors, {r : ZMod d.val // r ^ 2 = (n : ZMod d.val)})

private lemma label_card (hn : n ≠ 0) (hk : k ^ 2 ≠ 4 * n ^ 2) :
    let Δ := 4 * n ^ 2 - k ^ 2
    Finite (RootLabels n Δ) ∧
      Nat.card (RootLabels n Δ) ≤ 2 * Δ.natAbs.divisors.card ^ 2 * Int.gcd (2 * n) (k - 2 * n) := by
  classical
  intro Δ
  let D := Δ.natAbs.divisors
  let R (d : ↥D) := {r : ZMod d.val // r ^ 2 = (n : ZMod d.val)}
  have hΔ : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hk.symm)
  have inst (d : ↥D) : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  have fr (d : ↥D) : Finite (R d) := by unfold R; infer_instance
  have hr (d : ↥D) : Nat.card (R d) ≤ D.card * Int.gcd (2 * n) (k - 2 * n) := by
    have hd := (Nat.mem_divisors.mp d.property).1
    exact (card_sq_roots_le (NeZero.ne d.val) hn (k := k) (Int.natCast_dvd.mpr hd)).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card (Nat.divisors_subset_of_dvd hΔ hd)))
  change Finite (Bool × Σ d, R d) ∧ Nat.card (Bool × Σ d, R d) ≤ _
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_prod, Nat.card_sigma, show Nat.card Bool = 2 by simp]
  calc
    _ ≤ 2 * ∑ _d : ↥D, D.card * Int.gcd (2 * n) (k - 2 * n) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun d _ => hr d)
    _ = _ := by simp [D, sq, mul_assoc]

/-- Let `X i,Y i` be integral two by two matrices with both squares `nI` and
anticommutator `kI`, where `n ≠ 0` and `Δ = 4n² - k² ≠ 0`. Fix an index `a` such
that the commutator at `a` has determinant `Δ`, the lower left entry of `X a` is
coprime to the difference of its diagonal entries and no `X i` equals `-X a`.
There is a labeling by at most `2 τ(|Δ|)² gcd(2n,k - 2n)` labels, with `τ` the
positive divisor count, such that pairs with equal labels are simultaneously
conjugate by an integral matrix of determinant one. -/
public theorem exists_pair_labels {ι : Type*} (X Y : ι → M₂ ℤ) (a : ι)
    (hn : n ≠ 0) (hk : k ^ 2 ≠ 4 * n ^ 2)
    (hx : ∀ i, X i * X i = n • (1 : M₂ ℤ)) (hy : ∀ i, Y i * Y i = n • (1 : M₂ ℤ))
    (hs : ∀ i, X i * Y i + Y i * X i = k • (1 : M₂ ℤ))
    (hd : (X a * Y a - Y a * X a).det = 4 * n ^ 2 - k ^ 2)
    (hc : IsCoprime (X a 1 0) (X a 0 0 - X a 1 1))
    (ha : ∀ i, X i + X a ≠ 0) :
    ∃ (L : Type) (f : ι → L), Finite L ∧
      Nat.card L ≤ 2 * (4 * n ^ 2 - k ^ 2).natAbs.divisors.card ^ 2 *
        Int.gcd (2 * n) (k - 2 * n) ∧
      ∀ i j, f i = f j → ∃ G : M₂ ℤ, G.det = 1 ∧
        X j * G = G * X i ∧ Y j * G = G * Y i := by
  let Δ := 4 * n ^ 2 - k ^ 2
  let L := RootLabels n Δ
  let value (l : L) : ℤ := if l.1 then l.2.1.val else -(l.2.1.val : ℤ)
  have hex (i : ι) : ∃ l : L, ∃ A : M₂ ℤ, A.det ≠ 0 ∧ A.det = value l ∧
      A.det.natAbs = l.2.1.val ∧ HasRootKernel A (X a) l.2.2.val ∧
      X i * A = A * X a ∧ Y i * A = A * Y a := by
    obtain ⟨A, h0, ht, hX, hY⟩ := exists_primitive_intertwiner
      (hx a) (hy a) (hs a) (hx i) (hy i) (hs i) hn hk (ha i)
    obtain ⟨hdiv, r, hr, he⟩ := root_of_intertwiner h0 ht hX hY (hx a) hc
    rw [hd] at hdiv
    have hm : A.det.natAbs ∈ Δ.natAbs.divisors :=
      Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hdiv,
        Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hk.symm)⟩
    refine ⟨⟨decide (0 ≤ A.det), ⟨⟨A.det.natAbs, hm⟩, ⟨r, hr⟩⟩⟩, A, h0, ?_,
      rfl, he, hX, hY⟩
    by_cases h : 0 ≤ A.det
    · simp [value, h, abs_of_nonneg h]
    · simp [value, h, abs_of_neg (lt_of_not_ge h)]
  choose f hf using hex
  obtain ⟨hfin, hbound⟩ := label_card hn hk
  refine ⟨L, f, hfin, hbound, ?_⟩
  intro i j he
  obtain ⟨A, hA, hdet, heq, hr, hxA, hyA⟩ := hf i
  have hj := hf j
  rw [← he] at hj
  obtain ⟨B, _, hdet', _, hr', hxB, hyB⟩ := hj
  obtain ⟨G, hG, _, hconj⟩ := same_label hA (hdet'.trans hdet.symm) heq hr hr'
  exact ⟨G, hG, hconj _ _ _ hxA hxB, hconj _ _ _ hyA hyB⟩

end MathlibExt.NumberTheory.BoundedTernary
