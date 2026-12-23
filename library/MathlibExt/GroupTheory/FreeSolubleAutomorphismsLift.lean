/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeSolubleGroup
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Automorphisms of free soluble groups need not lift (Kourovka Notebook Problem 5.49(b))

Problem 5.49(b) of the Kourovka Notebook, posed by V. N. Remeslennikov, asks whether every
automorphism of the free soluble group `F_m / F_m^(n)` is induced by an automorphism of
`F_m / F_m^(n+1)`. We show that this fails for `m = 3` and `n = 2`.

The free soluble group of rank `m` and derived length `n` is `F_m / F_m^(n)` for the free group
`F_m = FreeGroup (Fin m)`: `FreeSolubleGroup m n` of the Kourovka 1.89 entry, reused here. An
automorphism `ψ` of `F_m / F_m^(n+1)` induces an automorphism of `F_m / F_m^(n)` (the image of
`F_m^(n)` is fully invariant); the induced map sends `u F^(n)` to `v F^(n)` whenever `ψ` sends
`u F^(n+1)` to `v F^(n+1)`.

Let `F` be free on `x`, `y`, `z`. The automorphism of `F / F''` without a lift fixes `y` and `z` and
sends `x` to `x (x [y, z] x⁻¹)`. If it were induced by an automorphism of `F / F'''`, then by the
chain rule the matrix of Fox derivatives of representatives of the images of `x`, `y`, `z` would be
invertible over the integral group ring of `F / F''`. For each of the three generators, this group
ring acts by `2 × 2` matrices over the Laurent polynomials `ℤ[ℤ³]` so that this generator is a
monomial and the other two anticommute. The determinant of the Jacobian matrix is then a unit, that
is, a monomial up to sign. Computed modulo `8`, it shows that a certain trace in `𝔽₂[ℤ³]` is
constant, so that its derivative in the direction of the chosen generator vanishes. The second-order
Fox derivatives of the elements of `F''` show, however, that the three derivatives add up to `1`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.49 (V. N.
Remeslennikov) (not read; unverified). UnsolvedMath record UM-00700330 (`KOU-5.49`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeSolubleAutomorphismsKourovka5Problem49Wanted

open MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted
  (FreeSolubleGroup)
open scoped Matrix commutatorElement

/-- Kourovka 5.49(b) (V. N. Remeslennikov): every automorphism of `F_m / F_m^(n)` is induced by an
automorphism `ψ` of `F_m / F_m^(n+1)`: whenever `ψ` maps `u F^(n+1)` to `v F^(n+1)`, the given
automorphism maps `u F^(n)` to `v F^(n)`. -/
def freeSolubleAutomorphismsLift : Prop :=
  ∀ (m n : ℕ) (φ : MulAut (FreeSolubleGroup m n)), ∃ ψ : MulAut (FreeSolubleGroup m (n + 1)),
    ∀ u v : FreeGroup (Fin m), ψ (QuotientGroup.mk u) = QuotientGroup.mk v →
      φ (QuotientGroup.mk u) = QuotientGroup.mk v

/-! ### Fox derivatives -/

private abbrev Free := FreeGroup (Fin 3)
private abbrev GRing := MonoidAlgebra ℤ Free

/-- Words as elements of the integral group ring. -/
private noncomputable def el : Free →* GRing := MonoidAlgebra.of ℤ Free

private lemma el_induction {p : GRing → Prop} (n : GRing) (zero : p 0)
    (add : ∀ m n, p m → p n → p (m + n)) (zsmul : ∀ (c : ℤ) (w : Free), p (c • el w)) : p n := by
  induction n using MonoidAlgebra.induction_linear with
  | zero => exact zero
  | add m n hm hn => exact add m n hm hn
  | single w c => simpa [el] using zsmul c w

/-- The affine action of words on the group ring whose translation parts are Fox derivatives. -/
private noncomputable def foxPerm (j : Fin 3) : Free →* Equiv.Perm GRing :=
  FreeGroup.lift fun i =>
    ((Units.map el) (toUnits (FreeGroup.of i))).mulLeft.trans
      (Equiv.addRight (if i = j then 1 else 0))

/-- The Fox derivative with respect to the `j`-th generator. -/
private noncomputable def fox (j : Fin 3) (w : Free) : GRing := foxPerm j w 0

private lemma foxPerm_of (j i : Fin 3) (m : GRing) :
    foxPerm j (FreeGroup.of i) m = el (FreeGroup.of i) * m + if i = j then 1 else 0 := by
  simp [foxPerm]

private lemma foxPerm_apply (j : Fin 3) (w : Free) (m : GRing) :
    foxPerm j w m = el w * m + fox j w := by
  induction w using FreeGroup.induction_on generalizing m with
  | one => simp [fox]
  | of i => simp [fox, foxPerm_of]
  | inv_of i _ =>
    have h (m : GRing) : foxPerm j (FreeGroup.of i)⁻¹ m =
        el (FreeGroup.of i)⁻¹ * (m - if i = j then 1 else 0) := by
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq, foxPerm_of, ← mul_assoc, ← map_mul, mul_inv_cancel,
        map_one, one_mul, sub_add_cancel]
    rw [fox, h, h]
    noncomm_ring
  | mul u v hu hv =>
    rw [fox, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hv, hu, hv, hu, map_mul]
    noncomm_ring

@[simp] private lemma fox_one (j : Fin 3) : fox j 1 = 0 := by simp [fox]

private lemma fox_mul (j : Fin 3) (u v : Free) : fox j (u * v) = fox j u + el u * fox j v := by
  rw [fox, map_mul, Equiv.Perm.mul_apply, foxPerm_apply j u, add_comm]
  rfl

private lemma fox_of (j i : Fin 3) : fox j (FreeGroup.of i) = if i = j then 1 else 0 := by
  rw [fox, foxPerm_of, mul_zero, zero_add]

private lemma fox_inv (j : Fin 3) (u : Free) : fox j u⁻¹ = -(el u⁻¹ * fox j u) := by
  have h := fox_mul j u⁻¹ u
  rw [inv_mul_cancel, fox_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The chain rule. -/
private lemma fox_map (f : Free →* Free) (j : Fin 3) (w : Free) :
    fox j (f w) = ∑ k, MonoidAlgebra.mapDomainRingHom ℤ f (fox k w) *
      fox j (f (FreeGroup.of k)) := by
  have hel (w : Free) : MonoidAlgebra.mapDomainRingHom ℤ f (el w) = el (f w) := by simp [el]
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp [fox_of]
  | inv_of i h =>
    simp only [map_inv, fox_inv, h, map_neg, map_mul, neg_mul, Finset.sum_neg_distrib,
      Finset.mul_sum, mul_assoc, hel]
  | mul u v hu hv =>
    simp only [map_mul, fox_mul, hu, hv, map_add, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc, hel]

/-! ### Three representations by monomial matrices -/

private abbrev Lat := Fin 3 → ℤ
private abbrev Laur := AddMonoidAlgebra ℤ Lat
private abbrev Laur₂ := AddMonoidAlgebra (ZMod 2) Lat
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℤ

/-- The exponent vector of a word. -/
private def expo : Free →* Multiplicative Lat :=
  FreeGroup.lift fun i => .ofAdd (Pi.single i 1)

/-- The parity of the exponent of the `k`-th generator. -/
private def par (k : Fin 3) (w : Free) : ZMod 2 := ((expo w).toAdd k : ZMod 2)

private lemma par_mul (k : Fin 3) (u v : Free) : par k (u * v) = par k u + par k v := by
  simp [par]

private lemma par_inv (k : Fin 3) (u : Free) : par k u⁻¹ = par k u := by simp [par]

private lemma par_of (k i : Fin 3) : par k (FreeGroup.of i) = if i = k then 1 else 0 := by
  simp [par, expo, Pi.single_apply, eq_comm]

private lemma par_eq_zero {u : Free} (h : expo u = 1) (k : Fin 3) : par k u = 0 := by simp [par, h]

private def hMat : Mat₂ := !![1, 0; -2, -1]
private def vMat : Mat₂ := !![1, 1; 0, -1]

/-- The matrix of the `i`-th generator in the sign representation attached to `k`. -/
private def signGen (k i : Fin 3) : Mat₂ˣ :=
  if i = k then 1 else
    if i = k + 1 then ⟨hMat, hMat, by decide, by decide⟩ else ⟨vMat, vMat, by decide, by decide⟩

/-- Integral matrices of finite order in which the `k`-th generator is trivial and the other two
anticommute. Modulo two they are unipotent and upper triangular. -/
private def signRep (k : Fin 3) : Free →* Mat₂ˣ := FreeGroup.lift (signGen k)

/-- The products `hMat ^ a * vMat ^ b` for exponents modulo two. -/
private def stdMat (a b : ZMod 2) : Mat₂ :=
  (if a = 0 then 1 else hMat) * (if b = 0 then 1 else vMat)

/-- Up to sign, `signRep k` depends only on the parities of two exponents. -/
private lemma signRep_eq (k : Fin 3) (w : Free) :
    ∃ s : ℤˣ, (signRep k w : Mat₂) = s • stdMat (par (k + 1) w) (par (k + 2) w) := by
  have hmul : ∀ a b c d : ZMod 2, ∃ s : ℤˣ,
      stdMat a b * stdMat c d = s • stdMat (a + c) (b + d) := by decide
  have hinv : ∀ a b : ZMod 2, ∃ s : ℤˣ, stdMat a b * (s • stdMat a b) = 1 := by decide
  have hof : ∀ k i : Fin 3, ∃ s : ℤˣ, (signGen k i : Mat₂) =
      s • stdMat (if i = k + 1 then 1 else 0) (if i = k + 2 then 1 else 0) := by decide
  induction w using FreeGroup.induction_on with
  | one => exact ⟨1, by simp [stdMat, par]⟩
  | of i => simpa [signRep, par_of] using hof k i
  | inv_of i h =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨t, ht⟩ := hinv (par (k + 1) (FreeGroup.of i)) (par (k + 2) (FreeGroup.of i))
    refine ⟨s * t, ?_⟩
    rw [map_inv, par_inv, par_inv]
    refine Units.inv_eq_of_mul_eq_one_right (u := signRep k (FreeGroup.of i)) ?_
    rw [hs, smul_mul_assoc, mul_smul, mul_smul_comm, smul_smul, Int.units_mul_self, one_smul, ht]
  | mul u v hu hv =>
    obtain ⟨s, hs⟩ := hu
    obtain ⟨t, ht⟩ := hv
    obtain ⟨r, hr⟩ := hmul (par (k + 1) u) (par (k + 2) u) (par (k + 1) v) (par (k + 2) v)
    refine ⟨s * t * r, ?_⟩
    rw [map_mul, Units.val_mul, hs, ht, par_mul, par_mul, smul_mul_smul_comm, hr, smul_smul]

/-- The representation of the group ring over the Laurent polynomials attached to `k`: a word acts
by the monomial of its exponent vector times its matrix under `signRep k`. -/
private noncomputable def rep (k : Fin 3) : GRing →+* Matrix (Fin 2) (Fin 2) Laur :=
  (MonoidAlgebra.lift ℤ _ _
    ({ toFun := fun w => .of fun i j => .single (expo w).toAdd ((signRep k w : Mat₂) i j)
       map_one' := by
        ext i j : 2
        fin_cases i <;> fin_cases j <;> simp [AddMonoidAlgebra.one_def]
       map_mul' := fun u v => by
        ext i j : 2
        simp [Matrix.mul_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_add] } :
      Free →* Matrix (Fin 2) (Fin 2) Laur)).toRingHom

private lemma rep_el (k : Fin 3) (w : Free) (i j : Fin 2) :
    rep k (el w) i j = .single (expo w).toAdd ((signRep k w : Mat₂) i j) := by
  simp [rep, el]

/-- The abelianized group ring modulo two. -/
private noncomputable def red : GRing →+* Laur₂ :=
  (MonoidAlgebra.lift ℤ _ _ ((AddMonoidAlgebra.of (ZMod 2) Lat).comp expo)).toRingHom

private lemma red_el (w : Free) : red (el w) = .single (expo w).toAdd 1 := by simp [red, el]

/-- Reduction of the coefficients modulo two. -/
private noncomputable def modTwo : Laur →+* Laur₂ :=
  AddMonoidAlgebra.mapRingHom Lat (Int.castRingHom (ZMod 2))

/-- Modulo two, `rep k` is upper triangular with the abelianization on the diagonal. -/
private lemma modTwo_rep (k : Fin 3) (n : GRing) :
    modTwo (rep k n 0 0) = red n ∧ modTwo (rep k n 1 1) = red n ∧ modTwo (rep k n 1 0) = 0 := by
  have hstd : ∀ (s : ℤˣ) (a b : ZMod 2),
      ((s • stdMat a b) 0 0 : ZMod 2) = 1 ∧ ((s • stdMat a b) 1 1 : ZMod 2) = 1 ∧
        ((s • stdMat a b) 1 0 : ZMod 2) = 0 := by decide
  induction n using el_induction with
  | zero => simp
  | add m n hm hn => simp [hm, hn]
  | zsmul c w =>
    obtain ⟨s, hs⟩ := signRep_eq k w
    obtain ⟨h₀, h₁, h₂⟩ := hstd s (par (k + 1) w) (par (k + 2) w)
    rw [← hs] at h₀ h₁ h₂
    simp only [map_zsmul, Matrix.smul_apply, rep_el, red_el, modTwo,
      AddMonoidAlgebra.mapRingHom_single, eq_intCast, h₀, h₁, h₂]
    simp

/-- At exponent vectors in `2ℤ³` the two diagonal entries agree. -/
private lemma coeff_rep_add_self (k : Fin 3) (n : GRing) (a : Lat) :
    (rep k n 0 0).coeff (a + a) = (rep k n 1 1).coeff (a + a) := by
  have hstd : ∀ s : ℤˣ, (s • stdMat 0 0) 0 0 = (s • stdMat 0 0) 1 1 := by decide
  induction n using el_induction with
  | zero => simp
  | add m n hm hn => simp [hm, hn]
  | zsmul c w =>
    simp only [map_zsmul, Matrix.smul_apply, rep_el]
    by_cases h : (expo w).toAdd = a + a
    · have hp (j : Fin 3) : par j w = 0 := by
        rw [par, h, Pi.add_apply, Int.cast_add, CharTwo.add_self_eq_zero]
      obtain ⟨s, hs⟩ := signRep_eq k w
      rw [hs, hp, hp, hstd]
    · simp [h]

/-- A matrix over the group ring in the representation attached to `k`, in block form. -/
private noncomputable def blockRep (k : Fin 3) (M : Matrix (Fin 3) (Fin 3) GRing) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) Laur :=
  .fromBlocks (.of fun i j => rep k (M i j) 0 0) (.of fun i j => rep k (M i j) 0 1)
    (.of fun i j => rep k (M i j) 1 0) (.of fun i j => rep k (M i j) 1 1)

private lemma blockRep_congr {k : Fin 3} {M N : Matrix (Fin 3) (Fin 3) GRing}
    (h : ∀ i j, rep k (M i j) = rep k (N i j)) : blockRep k M = blockRep k N := by
  simp only [blockRep, h]

private lemma blockRep_mul (k : Fin 3) (M N : Matrix (Fin 3) (Fin 3) GRing) :
    blockRep k (M * N) = blockRep k M * blockRep k N := by
  rw [blockRep, blockRep, blockRep, Matrix.fromBlocks_multiply]
  congr 1 <;> ext i j : 2 <;>
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, map_mul,
      Matrix.sum_apply, Fin.sum_univ_two, Finset.sum_add_distrib]

private lemma blockRep_one (k : Fin 3) : blockRep k 1 = 1 := by
  rw [blockRep, ← Matrix.fromBlocks_one]
  congr 1 <;> ext i j : 2 <;> by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- A matrix with an inverse in the representation attached to `k` has invertible determinant. -/
private lemma isUnit_det_blockRep {k : Fin 3} {M N : Matrix (Fin 3) (Fin 3) GRing}
    (h : blockRep k (M * N) = 1) : IsUnit (blockRep k M).det ∧ IsUnit (blockRep k N).det := by
  have h1 : (blockRep k M).det * (blockRep k N).det = 1 := by
    rw [← Matrix.det_mul, ← blockRep_mul, h, Matrix.det_one]
  exact ⟨.of_mul_eq_one _ h1, .of_mul_eq_one_right _ h1⟩

/-! ### The determinant modulo eight -/

private lemma four_ne_zero_laur : (4 : Laur) ≠ 0 := by
  intro h
  have h' : (4 : ℤ) • (1 : Laur) = 0 := by simpa using h
  simpa [AddMonoidAlgebra.one_def] using congrArg (fun q : Laur => q.coeff 0) h'

private lemma two_eq_zero : (2 : Laur₂) = 0 := by
  rw [← one_add_one_eq_two, ← two_smul (ZMod 2) (1 : Laur₂)]
  exact zero_smul _ _

/-- A Laurent polynomial that vanishes modulo two is divisible by two. -/
private lemma exists_eq_two_mul {l : Laur} (h : modTwo l = 0) : ∃ m : Laur, l = 2 * m := by
  refine ⟨.ofCoeff (l.coeff.mapRange (· / 2) (by simp)), ?_⟩
  ext a
  have ha : ((l.coeff a : ℤ) : ZMod 2) = 0 := by
    simpa [modTwo] using congrArg (fun q : Laur₂ => q.coeff a) h
  have h2 : (2 : ℤ) ∣ l.coeff a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ha
  rw [two_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.mapRange_apply]
  lia

/-- A unit of the Laurent polynomial ring is a monomial up to sign, so it is one if it is
congruent to one modulo four. -/
private lemma eq_one_of_isUnit {d g : Laur} (hd : IsUnit d) (h : d = 1 + 4 * g) : d = 1 := by
  obtain ⟨e, he⟩ := hd.exists_right_inv
  have hone (a : Lat) : (1 : Laur).coeff a = if a = 0 then 1 else 0 := by
    simp [AddMonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]
  have hd0 : d.coeff 0 = 1 + 4 * g.coeff 0 := by
    rw [h, show (4 : Laur) * g = (4 : ℤ) • g by simp, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hone, ite_eq_left rfl, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul]
  have h0 : 0 ∈ d.coeff.support := by
    rw [Finsupp.mem_support_iff, hd0]
    lia
  have hsum {a b : Lat} (ha : a ∈ d.coeff.support) (hb : b ∈ e.coeff.support)
      (hu : UniqueAdd d.coeff.support e.coeff.support a b) :
      a + b = 0 ∧ d.coeff a * e.coeff b = 1 := by
    have hab := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu
    rw [he, hone] at hab
    split_ifs at hab with h₀
    · exact ⟨h₀, hab.symm⟩
    · exact absurd hab.symm
        (mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb))
  have he0 : e.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, ne_eq, AddMonoidAlgebra.coeff_eq_zero]
    rintro rfl
    simp at he
  have hcard : d.coeff.support.card * e.coeff.support.card = 1 := by
    refine le_antisymm (not_lt.mp fun hlt => ?_)
      (Nat.mul_pos (Finset.card_pos.mpr ⟨0, h0⟩) he0.card_pos)
    obtain ⟨p, hp, q, hq, hpq, hup, huq⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card hlt
    rw [Finset.mem_product] at hp hq
    obtain ⟨h₁, h₂⟩ := hup hq.1 hq.2 ((hsum hq.1 hq.2 huq).1.trans (hsum hp.1 hp.2 hup).1.symm)
    exact hpq (Prod.ext h₁.symm h₂.symm)
  obtain ⟨hd1, he1⟩ := mul_eq_one.mp hcard
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hd1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp he1
  have hS (c : Lat) (hc : c ∈ d.coeff.support) : c = 0 := by
    rw [ha, Finset.mem_singleton] at h0 hc
    rw [hc, h0]
  have hu : UniqueAdd d.coeff.support e.coeff.support 0 b := fun x y hx hy _ =>
    ⟨hS x hx, Finset.mem_singleton.mp (hb ▸ hy)⟩
  have hunit := Int.isUnit_iff.mp
    (.of_mul_eq_one _ (hsum h0 (hb ▸ Finset.mem_singleton_self b) hu).2)
  ext c
  rw [hone]
  split_ifs with hc
  · rw [hc]
    lia
  · exact Finsupp.notMem_support_iff.mp fun h => hc (hS c h)

/-- A block determinant modulo eight. Moving the factor `4` from the lower left to the upper right
block makes the matrix block triangular modulo eight. -/
private lemma exists_det_fromBlocks (A B C E : Matrix (Fin 3) (Fin 3) Laur) :
    ∃ w, (Matrix.fromBlocks (1 + (2 : Laur) • A) ((2 : Laur) • B) ((4 : Laur) • C)
      (1 + (2 : Laur) • (A + (2 : Laur) • E))).det =
        1 + 4 * (A.trace + E.trace + (A * (A + (2 : Laur) • E)).trace + 2 * w) := by
  set D := A + (2 : Laur) • E with hD
  let T : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) Laur := .fromBlocks 1 0 0 ((4 : Laur) • 1)
  have hT : T.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_smul, Matrix.det_one,
      mul_one]
    exact pow_ne_zero _ four_ne_zero_laur
  have hmove : (Matrix.fromBlocks (1 + (2 : Laur) • A) ((2 : Laur) • B) ((4 : Laur) • C)
      (1 + (2 : Laur) • D)).det =
        (Matrix.fromBlocks (1 + (2 : Laur) • A) ((8 : Laur) • B) C (1 + (2 : Laur) • D)).det := by
    refine mul_right_cancel₀ hT ?_
    rw [← Matrix.det_mul, mul_comm, ← Matrix.det_mul]
    congr 1
    simp only [T, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [smul_smul]
    norm_num
  have hprod : (1 + (2 : Laur) • A) * (1 + (2 : Laur) • D) =
      1 + (4 : Laur) • (A + E + A * D) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, show (4 : Laur) = 2 * 2 by norm_num]
    nth_rewrite 1 [hD]
    module
  let q := Ideal.Quotient.mk (Ideal.span {(8 : Laur)})
  have hB : ((8 : Laur) • B).map q = 0 := by
    ext i j : 2
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.zero_apply]
    rw [show q 8 = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      zero_mul]
  have hq : q (Matrix.fromBlocks (1 + (2 : Laur) • A) ((8 : Laur) • B) C
      (1 + (2 : Laur) • D)).det = q (1 + (4 : Laur) • (A + E + A * D)).det := by
    rw [← hprod, Matrix.det_mul, map_mul, RingHom.map_det, RingHom.map_det, RingHom.map_det,
      RingHom.mapMatrix_apply, Matrix.fromBlocks_map, hB, Matrix.det_fromBlocks_zero₁₂]
    rfl
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hq)
  obtain ⟨S, hS⟩ : ∃ S, (1 + (4 : Laur) • (A + E + A * D)).det =
      1 + (A + E + A * D).trace * 4 + S * 4 ^ 2 := ⟨_, Matrix.det_one_add_smul _ _⟩
  rw [← hmove, hS, Matrix.trace_add, Matrix.trace_add] at hw
  exact ⟨w + 2 * S, by linear_combination -hw⟩

/-- Squaring modulo two doubles the exponent vectors. -/
private lemma coeff_sq_add_self (t : Laur₂) (a : Lat) : (t ^ 2).coeff (a + a) = t.coeff a := by
  induction t using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [show (x + y) ^ 2 = x ^ 2 + y ^ 2 by linear_combination x * y * two_eq_zero]
    simp [hx, hy]
  | single b c =>
    have hc : ∀ c : ZMod 2, c * c = c := by decide
    have hba : b + b = a + a ↔ b = a := by
      rw [← two_nsmul, ← two_nsmul, nsmul_right_inj two_ne_zero]
    rw [sq, AddMonoidAlgebra.single_mul_single, hc]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hba]

/-- A Laurent polynomial whose coefficients are invariant under doubling is constant. -/
private lemma coeff_eq_zero_of_double (t : Laur₂) (h : ∀ a, t.coeff (a + a) = t.coeff a) {a : Lat}
    (ha : a ≠ 0) : t.coeff a = 0 := by
  by_contra hne
  have hs (n : ℕ) : t.coeff (2 ^ n • a) = t.coeff a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_two, add_smul, h, ih]
  refine Set.infinite_of_injective_forall_mem (s := (t.coeff.support : Set Lat))
    (f := fun n : ℕ => 2 ^ n • a) (fun m n hmn => ?_) (fun n => ?_) (Finset.finite_toSet _)
  · exact Nat.pow_right_injective le_rfl (IsAddTorsionFree.nsmul_left_injective ha hmn)
  · rw [Finset.mem_coe, Finsupp.mem_support_iff, hs]
    exact hne

/-- If `1 + 2 N` has invertible determinant in the representation attached to `k`, then the trace of
`N` in the abelianized group ring modulo two is constant. -/
private lemma coeff_red_trace (k : Fin 3) (N : Matrix (Fin 3) (Fin 3) GRing)
    (h : IsUnit (blockRep k (1 + 2 • N)).det) {a : Lat} (ha : a ≠ 0) :
    (red N.trace).coeff a = 0 := by
  let A : Matrix (Fin 3) (Fin 3) Laur := .of fun i j => rep k (N i j) 0 0
  let B : Matrix (Fin 3) (Fin 3) Laur := .of fun i j => rep k (N i j) 0 1
  choose C hC using fun i j => exists_eq_two_mul (modTwo_rep k (N i j)).2.2
  choose E hE using fun i j => exists_eq_two_mul (l := rep k (N i j) 1 1 - rep k (N i j) 0 0)
    (by rw [map_sub, (modTwo_rep k (N i j)).2.1, (modTwo_rep k (N i j)).1, sub_self])
  have hD : A + (2 : Laur) • .of E = .of fun i j => rep k (N i j) 1 1 := by
    refine Matrix.ext fun i j => ?_
    simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linear_combination -hE i j
  have hblock : blockRep k (1 + 2 • N) = .fromBlocks (1 + (2 : Laur) • A) ((2 : Laur) • B)
      ((4 : Laur) • .of C) (1 + (2 : Laur) • (A + (2 : Laur) • .of E)) := by
    have hent (i j : Fin 3) (x y : Fin 2) :
        rep k ((1 + 2 • N : Matrix (Fin 3) (Fin 3) GRing) i j) x y =
          (if i = j ∧ x = y then 1 else 0) + 2 * rep k (N i j) x y := by
      have h2 : rep k (2 • N i j) x y = 2 * rep k (N i j) x y := by
        rw [map_nsmul, Matrix.smul_apply, two_nsmul, two_mul]
      rw [Matrix.add_apply, map_add, Matrix.add_apply, Matrix.smul_apply, h2]
      by_cases hij : i = j <;> by_cases hxy : x = y <;> simp [hij, hxy, Matrix.one_apply]
    rw [blockRep, hD]
    congr 1 <;> ext i j : 2 <;> simp only [Matrix.of_apply, hent]
    · simp [A, Matrix.one_apply]
    · simp [B]
    · simp [hC, ← mul_assoc]
      norm_num
    · simp [Matrix.one_apply]
  -- The determinant is one, so `t + tr E + t ^ 2` vanishes modulo two for `t = red (tr N)`.
  obtain ⟨w, hw⟩ := exists_det_fromBlocks A B (.of C) (.of E)
  rw [← hblock] at hw
  have h0 : A.trace + (Matrix.of E).trace + (A * (A + (2 : Laur) • .of E)).trace + 2 * w = 0 := by
    refine mul_left_cancel₀ four_ne_zero_laur ?_
    linear_combination hw.symm.trans (eq_one_of_isUnit h hw)
  have hA : modTwo A.trace = red N.trace := by
    simp only [Matrix.trace, Matrix.diag, map_sum, A, Matrix.of_apply, (modTwo_rep k _).1]
  have hAD : modTwo (A * (A + (2 : Laur) • .of E)).trace = red N.trace ^ 2 := by
    rw [hD]
    simp only [Matrix.trace, Matrix.diag, A, Matrix.of_apply, Matrix.mul_apply, map_mul,
      map_add, (modTwo_rep k _).1, (modTwo_rep k _).2.1, Fin.sum_univ_three]
    linear_combination (red (N 0 1) * red (N 1 0) + red (N 0 2) * red (N 2 0) +
      red (N 1 2) * red (N 2 1) - red (N 0 0) * red (N 1 1) - red (N 0 0) * red (N 2 2) -
      red (N 1 1) * red (N 2 2)) * two_eq_zero
  -- The coefficients of `tr E` at `2 b` vanish, so `t` and `t ^ 2` have the same coefficient there.
  have hE₂ (b : Lat) : (modTwo (Matrix.of E).trace).coeff (b + b) = 0 := by
    have h₁ : (A + (2 : Laur) • .of E).trace.coeff (b + b) = A.trace.coeff (b + b) := by
      rw [hD]
      simp only [Matrix.trace, Matrix.diag, A, Matrix.of_apply, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply, coeff_rep_add_self]
    rw [Matrix.trace_add, Matrix.trace_smul, two_smul, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply] at h₁
    have h₂ : (Matrix.of E).trace.coeff (b + b) = 0 := by lia
    simp [modTwo, h₂]
  refine coeff_eq_zero_of_double _ (fun b => CharTwo.add_eq_zero.mp ?_) ha
  have hb := congrArg (fun q : Laur => (modTwo q).coeff (b + b)) h0
  simpa only [map_add, map_mul, map_ofNat, two_eq_zero, zero_mul, add_zero, map_zero, hA, hAD, hE₂,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply, Finsupp.zero_apply,
    coeff_sq_add_self] using hb

/-! ### Second-order Fox derivatives -/

/-- The augmentation and the derivative in the direction of the `k`-th generator, modulo two. -/
private noncomputable def jet (k : Fin 3) : GRing →+* DualNumber (ZMod 2) :=
  (AddMonoidAlgebra.lift (ZMod 2) _ _
    ({ toFun := fun a => 1 + TrivSqZeroExt.inr (a.toAdd k : ZMod 2)
       map_one' := by simp
       map_mul' := fun a b => by ext <;> simp [add_comm] } :
      Multiplicative Lat →* DualNumber (ZMod 2))).toRingHom.comp red

private lemma jet_el (k : Fin 3) (w : Free) :
    jet k (el w) = 1 + TrivSqZeroExt.inr (par k w) := by simp [jet, red_el, par]

private lemma fst_jet_el (k : Fin 3) (u : Free) : (jet k (el u)).fst = 1 := by simp [jet_el]

private lemma snd_jet_el (k : Fin 3) (u : Free) : (jet k (el u)).snd = par k u := by simp [jet_el]

/-- The derivative of a constant vanishes. -/
private lemma snd_jet_eq_zero (k : Fin 3) (n : GRing)
    (h : ∀ {a : Lat}, a ≠ 0 → (red n).coeff a = 0) : (jet k n).snd = 0 := by
  have hn : red n = .single 0 ((red n).coeff 0) := by
    ext a
    by_cases ha : a = 0
    · simp [ha]
    · simp [h ha, Ne.symm ha]
  rw [jet, RingHom.comp_apply, hn]
  simp

/-- The augmentation of the `j`-th Fox derivative of a word is the exponent of the `j`-th
generator. -/
private lemma fst_jet_fox (k j : Fin 3) (u : Free) : (jet k (fox j u)).fst = par j u := by
  induction u using FreeGroup.induction_on with
  | one => simp [par]
  | of i => by_cases h : i = j <;> simp [fox_of, par_of, h]
  | inv_of i h => simp [fox_inv, h, par_inv, fst_jet_el]
  | mul u v hu hv => simp [fox_mul, hu, hv, par_mul, fst_jet_el]

/-- The second-order Fox derivatives modulo two. -/
private noncomputable def fox₂ (k j : Fin 3) (u : Free) : ZMod 2 := (jet k (fox j u)).snd

@[simp] private lemma fox₂_one (k j : Fin 3) : fox₂ k j 1 = 0 := by simp [fox₂]

private lemma fox₂_mul (k j : Fin 3) (u v : Free) :
    fox₂ k j (u * v) = fox₂ k j u + par k u * par j v + fox₂ k j v := by
  simp only [fox₂, fox_mul, map_add, map_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
    fst_jet_el, snd_jet_el, fst_jet_fox, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

private lemma fox₂_inv (k j : Fin 3) (u : Free) :
    fox₂ k j u⁻¹ = fox₂ k j u + par k u * par j u := by
  have h := fox₂_mul k j u⁻¹ u
  rw [inv_mul_cancel, fox₂_one, par_inv, add_assoc, eq_comm, CharTwo.add_eq_zero, add_comm] at h
  exact h

private lemma fox₂_commutator (k j : Fin 3) (u v : Free) :
    fox₂ k j ⁅u, v⁆ = par k u * par j v + par k v * par j u := by
  simp only [commutatorElement_def, fox₂_mul, fox₂_inv, par_mul, par_inv]
  generalize fox₂ k j u = s, fox₂ k j v = t, par k u = a, par j u = b, par k v = c, par j v = d
  revert s t a b c d
  decide

/-- The sign matrix of a residue modulo two. -/
private def sgn (e : ZMod 2) : Mat₂ := if e = 0 then 1 else -1

private lemma signRep_commutator (k : Fin 3) (u v : Free) :
    (signRep k ⁅u, v⁆ : Mat₂) = sgn (fox₂ (k + 1) (k + 2) ⁅u, v⁆) := by
  have hcomm : ∀ a b c d : ZMod 2,
      stdMat a b * stdMat c d = sgn (a * d + c * b) * (stdMat c d * stdMat a b) := by decide
  obtain ⟨s, hs⟩ := signRep_eq k u
  obtain ⟨t, ht⟩ := signRep_eq k v
  have h : (signRep k u * signRep k v : Mat₂) =
      sgn (fox₂ (k + 1) (k + 2) ⁅u, v⁆) * (signRep k v * signRep k u) := by
    rw [fox₂_commutator, hs, ht, smul_mul_smul_comm, smul_mul_smul_comm, hcomm, mul_smul_comm,
      mul_comm s t]
  rw [← Units.val_mul, ← Units.val_mul] at h
  rw [map_commutatorElement, commutatorElement_def, mul_assoc, ← mul_inv_rev, Units.val_mul, h,
    mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- On the derived subgroup, the second-order derivatives form a symmetric matrix with zero
diagonal, whose other entries give the signs by which the three representations act. -/
private lemma derived_one {u : Free} (hu : u ∈ Subgroup.derivedSeries Free 1) :
    expo u = 1 ∧ (∀ k j, fox₂ k j u = fox₂ j k u) ∧ (∀ k, fox₂ k k u = 0) ∧
      ∀ k, (signRep k u : Mat₂) = sgn (fox₂ (k + 1) (k + 2) u) := by
  have hsgn : ∀ a b : ZMod 2, sgn a * sgn b = sgn (a + b) := by decide
  rw [Subgroup.derivedSeries_succ, Subgroup.commutator_def] at hu
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨g, -, h, -, rfl⟩ := hu
    refine ⟨?_, fun k j => ?_, fun k => ?_, fun k => signRep_commutator k g h⟩
    · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact mul_comm _ _
    · rw [fox₂_commutator, fox₂_commutator]
      ring
    · rw [fox₂_commutator, mul_comm, CharTwo.add_self_eq_zero]
  | one => simp [sgn]
  | mul u v _ _ hu hv =>
    simp [fox₂_mul, hu.1, hv.1, par_eq_zero hu.1, ← hsgn, hu.2.2.1, hv.2.2.1, hu.2.2.2, hv.2.2.2,
      hu.2.1, hv.2.1]
  | inv u _ hu =>
    refine ⟨by simp [hu.1], fun k j => ?_, fun k => ?_, fun k => ?_⟩
    · rw [fox₂_inv, fox₂_inv, hu.2.1, mul_comm]
    · rw [fox₂_inv, hu.2.2.1, par_eq_zero hu.1, zero_mul, add_zero]
    · rw [fox₂_inv, par_eq_zero hu.1, zero_mul, add_zero, map_inv]
      refine Units.inv_eq_of_mul_eq_one_right (u := signRep k u) ?_
      rw [hu.2.2.2, hsgn, CharTwo.add_self_eq_zero]
      rfl

/-- The derived subgroup acts by signs in each representation. -/
private lemma rep_derived_one (k : Fin 3) {u : Free} (hu : u ∈ Subgroup.derivedSeries Free 1) :
    rep k (el u) = if fox₂ (k + 1) (k + 2) u = 0 then 1 else -1 := by
  refine Matrix.ext fun i j => ?_
  rw [rep_el, (derived_one hu).1, (derived_one hu).2.2.2, sgn]
  split_ifs <;> by_cases hij : i = j <;>
    simp [hij, Matrix.one_apply, AddMonoidAlgebra.one_def]

/-- The second derived subgroup acts trivially in each representation. -/
private lemma rep_derived_two (k : Fin 3) {r : Free} (hr : r ∈ Subgroup.derivedSeries Free 2) :
    rep k (el r) = 1 := by
  have h2 : Subgroup.derivedSeries Free 2 ≤ (signRep k).ker := by
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
    intro u hu v hv
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    ext1
    rw [Units.val_mul, Units.val_mul, (derived_one hu).2.2.2, (derived_one hv).2.2.2]
    generalize fox₂ (k + 1) (k + 2) u = a, fox₂ (k + 1) (k + 2) v = b
    revert a b
    decide
  refine Matrix.ext fun i j => ?_
  rw [rep_el, (derived_one (Subgroup.derivedSeries_antitone Free one_le_two hr)).1,
    MonoidHom.mem_ker.mp (h2 hr)]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply, AddMonoidAlgebra.one_def]

/-- Fox derivatives of elements of `F'''` vanish over the group ring of `F / F''`. -/
private lemma rep_fox_derived_three (k j : Fin 3) {r : Free}
    (hr : r ∈ Subgroup.derivedSeries Free 3) : rep k (fox j r) = 0 := by
  have h1 {u : Free} (hu : u ∈ Subgroup.derivedSeries Free 2) := rep_derived_two k hu
  have hle : Subgroup.derivedSeries Free 3 ≤ Subgroup.derivedSeries Free 2 :=
    Subgroup.derivedSeries_antitone Free (Nat.le_succ 2)
  rw [Subgroup.derivedSeries_succ, Subgroup.commutator_def] at hr hle
  induction hr using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hr
    simp only [commutatorElement_def, fox_mul, fox_inv, map_mul, map_add, map_neg, h1 hu, h1 hv,
      h1 (inv_mem hu), h1 (inv_mem hv)]
    noncomm_ring
  | one => simp
  | mul u v hu _ hu0 hv0 => rw [fox_mul, map_add, map_mul, hu0, hv0, mul_zero, add_zero]
  | inv u hu hu0 => rw [fox_inv, map_neg, map_mul, hu0, mul_zero, neg_zero]

/-- The Fox derivatives of an element of `F''` are divisible by two in each representation, and the
derivatives of the quotients in the three directions add up to zero. -/
private lemma derived_two {r : Free} (hr : r ∈ Subgroup.derivedSeries Free 2) :
    ∃ b : Fin 3 → Fin 3 → GRing, (∀ k j, rep k (fox j r) = 2 * rep k (b k j)) ∧
      (∀ k j l, (jet l (b k j)).fst = 0) ∧ ∀ j, ∑ k, (jet k (b k j)).snd = 0 := by
  have h1 (k : Fin 3) {u : Free} (hu : u ∈ Subgroup.derivedSeries Free 2) := rep_derived_two k hu
  rw [Subgroup.derivedSeries_succ, Subgroup.commutator_def] at hr h1
  induction hr using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hr
    have hfst {w : Free} (hw : w ∈ Subgroup.derivedSeries Free 1) (l j : Fin 3) :
        (jet l (fox j w)).fst = 0 := by
      rw [fst_jet_fox, par_eq_zero (derived_one hw).1]
    refine ⟨fun k j => (if fox₂ (k + 1) (k + 2) v = 0 then 0 else fox j u) -
      (if fox₂ (k + 1) (k + 2) u = 0 then 0 else fox j v), fun k j => ?_, fun k j l => ?_,
      fun j => ?_⟩
    · have hinv {w : Free} (hw : w ∈ Subgroup.derivedSeries Free 1) :
          rep k (el w⁻¹) = if fox₂ (k + 1) (k + 2) w = 0 then 1 else -1 := by
        rw [rep_derived_one k (inv_mem hw), fox₂_inv, par_eq_zero (derived_one hw).1, zero_mul,
          add_zero]
      simp only [commutatorElement_def, fox_mul, fox_inv, map_mul, map_add, map_neg, map_sub,
        rep_derived_one k hu, rep_derived_one k hv, hinv hu, hinv hv]
      split_ifs <;>
        simp only [map_zero, one_mul, mul_one, neg_mul, mul_neg, neg_neg] <;>
        noncomm_ring
    · dsimp only
      split_ifs <;> simp [hfst hu, hfst hv]
    · have hs (k : Fin 3) : (jet k ((if fox₂ (k + 1) (k + 2) v = 0 then 0 else fox j u) -
          (if fox₂ (k + 1) (k + 2) u = 0 then 0 else fox j v))).snd =
          fox₂ (k + 1) (k + 2) v * fox₂ k j u - fox₂ (k + 1) (k + 2) u * fox₂ k j v := by
        have hite : ∀ e x : ZMod 2, (if e = 0 then 0 else x) = e * x := by decide
        rw [map_sub, TrivSqZeroExt.snd_sub, apply_ite (jet k), apply_ite (jet k), map_zero,
          apply_ite TrivSqZeroExt.snd, apply_ite TrivSqZeroExt.snd, TrivSqZeroExt.snd_zero, hite,
          hite]
        rfl
      have hU := (derived_one hu).2.1
      have hV := (derived_one hv).2.1
      simp only [hs, Fin.sum_univ_three]
      fin_cases j <;>
        simp [(derived_one hu).2.2.1, (derived_one hv).2.2.1, hU 1 0, hU 2 0, hU 2 1, hV 1 0,
          hV 2 0, hV 2 1] <;>
        ring
  | one => exact ⟨0, by simp⟩
  | mul u v hu hv hbu hbv =>
    obtain ⟨b, hb⟩ := hbu
    obtain ⟨c, hc⟩ := hbv
    refine ⟨b + c, fun k j => ?_, fun k j l => ?_, fun j => ?_⟩
    · rw [fox_mul, map_add, map_mul, h1 k hu, hb.1, hc.1, Pi.add_apply, Pi.add_apply, map_add,
        one_mul, mul_add]
    · simp [hb.2.1, hc.2.1]
    · simp [Finset.sum_add_distrib, hb.2.2, hc.2.2]
  | inv u hu hbu =>
    obtain ⟨b, hb⟩ := hbu
    refine ⟨-b, fun k j => ?_, fun k j l => ?_, fun j => ?_⟩
    · rw [fox_inv, map_neg, map_mul, h1 k (inv_mem hu), hb.1, Pi.neg_apply, Pi.neg_apply, map_neg,
        one_mul, mul_neg]
    · simp [hb.2.1]
    · simp [hb.2.2]

/-! ### An automorphism without a lift -/

/-- The substitution `x ↦ x (x d x⁻¹)` fixing `y` and `z`. -/
private def twist (d : Free) : Free →* Free :=
  FreeGroup.lift fun i => if i = 0 then FreeGroup.of 0 * (FreeGroup.of 0 * d * (FreeGroup.of 0)⁻¹)
    else FreeGroup.of i

/-- The commutator `[y, z]`. -/
private def yz : Free := ⁅FreeGroup.of (1 : Fin 3), FreeGroup.of 2⁆

private lemma yz_mem : yz ∈ Subgroup.derivedSeries Free 1 := by
  rw [Subgroup.derivedSeries_succ]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma twist_zero (d : Free) : twist d (FreeGroup.of 0) =
    FreeGroup.of 0 * (FreeGroup.of 0 * d * (FreeGroup.of 0)⁻¹) := by simp [twist]

private lemma twist_of_ne (d : Free) {i : Fin 3} (hi : i ≠ 0) :
    twist d (FreeGroup.of i) = FreeGroup.of i := by simp [twist, hi]

private lemma twist_yz (d : Free) : twist d yz = yz := by
  rw [yz, map_commutatorElement, twist_of_ne d one_ne_zero, twist_of_ne d (by decide)]

/-- Modulo `F''`, the substitutions by `d` and `d⁻¹` are inverse to each other. -/
private lemma twist_twist {d : Free} (hd : d ∈ Subgroup.derivedSeries Free 1)
    (hfix : twist d⁻¹ d = d) (i : Fin 3) :
    (twist d⁻¹ (twist d (FreeGroup.of i)))⁻¹ * FreeGroup.of i ∈ Subgroup.derivedSeries Free 2 := by
  by_cases hi : i = 0
  · subst hi
    have hx := (inferInstance : (Subgroup.derivedSeries Free 1).Normal).conj_mem _ (inv_mem hd)
      (FreeGroup.of 0)
    have h := Subgroup.commutator_mem_commutator hx (inv_mem hd)
    rw [← Subgroup.derivedSeries_succ] at h
    convert (inferInstance : (Subgroup.derivedSeries Free 2).Normal).conj_mem _ h
      (FreeGroup.of 0) using 1
    simp [twist_zero, hfix, commutatorElement_def, mul_assoc]
  · simp [twist_of_ne _ hi]

/-- The endomorphism of the free metabelian group induced by a substitution. -/
private def descend (f : Free →* Free) : FreeSolubleGroup 3 2 →* FreeSolubleGroup 3 2 :=
  QuotientGroup.map _ _ f
    (Subgroup.map_le_iff_le_comap.mp (Subgroup.map_derivedSeries_le_derivedSeries f 2))

private lemma descend_comp {f g : Free →* Free}
    (h : ∀ i, (g (f (FreeGroup.of i)))⁻¹ * FreeGroup.of i ∈ Subgroup.derivedSeries Free 2) :
    (descend g).comp (descend f) = MonoidHom.id _ :=
  QuotientGroup.monoidHom_ext _ (FreeGroup.ext_hom _ _ fun i => QuotientGroup.eq.mpr (h i))

/-- The automorphism of the free metabelian group of rank three induced by `twist yz`. -/
private def twistAut : MulAut (FreeSolubleGroup 3 2) :=
  MonoidHom.toMulEquiv (descend (twist yz)) (descend (twist yz⁻¹))
    (descend_comp (twist_twist yz_mem (twist_yz _)))
    (descend_comp (by
      simpa using twist_twist (inv_mem yz_mem) (by rw [inv_inv, map_inv, twist_yz])))

/-- The first diagonal entry of the Jacobian matrix of `twist yz`. The commutator `[y, z]` acts by
`-1` in the first representation and by `1` in the other two. -/
private lemma rep_fox_twist (k : Fin 3) : rep k (fox 0 (twist yz (FreeGroup.of 0))) =
    1 + 2 * rep k (if k = 0 then el (FreeGroup.of 0) else 0) := by
  have hx : rep k (el (FreeGroup.of 0)) * rep k (el (FreeGroup.of 0)⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  have hc : rep k (el yz) = if k = 0 then -1 else 1 := by
    rw [rep_derived_one k yz_mem, yz, fox₂_commutator]
    simp only [par_of]
    fin_cases k <;> simp
  have hf : fox 0 yz = 0 := by simp [yz, commutatorElement_def, fox_mul, fox_inv, fox_of]
  simp only [twist_zero, fox_mul, fox_inv, fox_of, hf, ite_true, map_add, map_mul, map_neg,
    map_zero, map_one, hc]
  split_ifs
  · simp only [mul_neg, mul_one, neg_mul, neg_neg, mul_zero, add_zero, hx]
    noncomm_ring
  · simp only [mul_neg, mul_one, mul_zero, add_zero, hx, map_zero]
    noncomm_ring

/-- By the chain rule, the Jacobian matrix of a substitution with a right inverse modulo `F'''` is
invertible in each representation. -/
private lemma isUnit_det_jacobian (k : Fin 3) {f g : Free →* Free}
    (hg : ∀ i, (FreeGroup.of i)⁻¹ * f (g (FreeGroup.of i)) ∈ Subgroup.derivedSeries Free 3) :
    IsUnit (blockRep k (.of fun i j => fox j (f (FreeGroup.of i)))).det := by
  let K : Matrix (Fin 3) (Fin 3) GRing :=
    .of fun i j => MonoidAlgebra.mapDomainRingHom ℤ f (fox j (g (FreeGroup.of i)))
  refine (isUnit_det_blockRep (M := K) ?_).2
  rw [← blockRep_one k]
  refine blockRep_congr fun i j => ?_
  have hfg : f (g (FreeGroup.of i)) =
      FreeGroup.of i * ((FreeGroup.of i)⁻¹ * f (g (FreeGroup.of i))) := by group
  calc _ = rep k (fox j (f (g (FreeGroup.of i)))) := by
        rw [fox_map]
        rfl
    _ = _ := by
        rw [hfg, fox_mul, map_add, map_mul, rep_fox_derived_three k j (hg i), mul_zero, add_zero,
          fox_of, Matrix.one_apply]

/-- No substitution congruent to `twist yz` modulo `F''` has a right inverse modulo `F'''`. -/
private lemma no_inverse {f g : Free →* Free}
    (hf : ∀ i, (twist yz (FreeGroup.of i))⁻¹ * f (FreeGroup.of i) ∈
      Subgroup.derivedSeries Free 2)
    (hg : ∀ i, (FreeGroup.of i)⁻¹ * f (g (FreeGroup.of i)) ∈ Subgroup.derivedSeries Free 3) :
    False := by
  -- Up to a unipotent factor `V`, the Jacobian matrix of `f` is congruent to `1 + 2 V N`.
  choose b hb using fun i => derived_two (hf i)
  let u : Fin 3 → GRing := fun j => fox j (twist yz (FreeGroup.of 0))
  let U : Matrix (Fin 3) (Fin 3) GRing := !![1, u 1, u 2; 0, 1, 0; 0, 0, 1]
  let V : Matrix (Fin 3) (Fin 3) GRing := !![1, -u 1, -u 2; 0, 1, 0; 0, 0, 1]
  let N (k : Fin 3) : Matrix (Fin 3) (Fin 3) GRing := .of fun i j =>
    (if i = 0 ∧ j = 0 ∧ k = 0 then el (FreeGroup.of 0) else 0) +
      el (twist yz (FreeGroup.of i)) * b i k j
  have hN (k i j : Fin 3) : N k i j = (if i = 0 ∧ j = 0 ∧ k = 0 then el (FreeGroup.of 0) else 0) +
      el (twist yz (FreeGroup.of i)) * b i k j := rfl
  have hVU : V * U = 1 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_three]
  have hJN (k : Fin 3) : blockRep k (.of fun i j => fox j (f (FreeGroup.of i))) =
      blockRep k (U + 2 • N k) := by
    refine blockRep_congr fun i j => ?_
    have hfi : f (FreeGroup.of i) = twist yz (FreeGroup.of i) *
        ((twist yz (FreeGroup.of i))⁻¹ * f (FreeGroup.of i)) := by group
    have htw : rep k (fox j (twist yz (FreeGroup.of i))) = rep k (U i j) +
        2 * rep k (if i = 0 ∧ j = 0 ∧ k = 0 then el (FreeGroup.of 0) else 0) := by
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          simpa [U] using rep_fox_twist k
        · fin_cases j <;> simp_all [U, u]
      · rw [twist_of_ne _ hi, fox_of]
        fin_cases i <;> fin_cases j <;> simp_all [U]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, hfi, fox_mul, map_add, map_mul,
      (hb i).1, htw, map_add, map_nsmul, hN, map_add, map_mul, nsmul_eq_mul, Nat.cast_ofNat]
    noncomm_ring
  -- So the derivative of the trace of `V N` in the direction of the `k`-th generator vanishes.
  have htr (k : Fin 3) : (jet k (V * N k).trace).snd = 0 := by
    refine snd_jet_eq_zero k _ (coeff_red_trace k (V * N k) ?_)
    have h1 : 1 + 2 • (V * N k) = V * (U + 2 • N k) := by
      rw [Matrix.mul_add, hVU, Matrix.mul_smul]
    rw [h1, blockRep_mul, ← hJN, Matrix.det_mul]
    exact (isUnit_det_blockRep (by rw [hVU, blockRep_one])).1.mul (isUnit_det_jacobian k hg)
  -- But the three derivatives add up to one.
  have hfst (l i k j : Fin 3) :
      (jet l (el (twist yz (FreeGroup.of i)) * b i k j)).fst = 0 := by
    rw [map_mul, TrivSqZeroExt.fst_mul, (hb i).2.1, mul_zero]
  have hsnd (i k j : Fin 3) : (jet k (el (twist yz (FreeGroup.of i)) * b i k j)).snd =
      (jet k (b i k j)).snd := by
    rw [map_mul, TrivSqZeroExt.snd_mul, (hb i).2.1, fst_jet_el]
    simp
  have hu {k j : Fin 3} (hj : j ≠ 0) :
      (jet k (u j * (el (twist yz (FreeGroup.of j)) * b j k 0))).snd = 0 := by
    have h0 : (jet k (u j)).fst = 0 := by
      rw [fst_jet_fox, twist_zero, yz]
      simp only [commutatorElement_def, par_mul, par_inv, par_of]
      revert j
      decide
    rw [map_mul, TrivSqZeroExt.snd_mul, h0, hfst]
    simp
  have hsum (k : Fin 3) :
      (if k = 0 then 1 else 0) + ∑ i, (jet k (b i k i)).snd = (0 : ZMod 2) := by
    have h1 : (V * N k).trace =
        N k 0 0 + N k 1 1 + N k 2 2 - u 1 * N k 1 0 - u 2 * N k 2 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, V]
      simp
      abel
    have h2 : (jet k (if k = 0 then el (FreeGroup.of (0 : Fin 3)) else 0)).snd =
        if k = 0 then 1 else 0 := by
      split_ifs with hk <;> simp [snd_jet_el, par_of, hk]
    have h3 {i : Fin 3} (hi : i ≠ 0) (j : Fin 3) :
        N k i j = el (twist yz (FreeGroup.of i)) * b i k j := by simp [hN, hi]
    refine Eq.trans ?_ (htr k)
    rw [h1, hN, h3 one_ne_zero, h3 one_ne_zero, h3 (by decide), h3 (by decide)]
    simp only [true_and, map_sub, map_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add,
      hu one_ne_zero, hu (by decide : (2 : Fin 3) ≠ 0), h2, hsnd, Fin.sum_univ_three]
    ring
  have h0 : (∑ k : Fin 3, ((if k = 0 then 1 else 0) + ∑ i, (jet k (b i k i)).snd) : ZMod 2) = 0 :=
    Finset.sum_eq_zero fun k _ => hsum k
  rw [Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_eq_zero (f := fun i => ∑ k, (jet k (b i k i)).snd) fun i _ => (hb i).2.2 i] at h0
  simp at h0

/--
Some automorphism of a free soluble group `F_m / F_m^(n)` is induced by no automorphism of
`F_m / F_m^(n+1)`; the proof gives one for `m = 3` and `n = 2`. This answers Kourovka Problem
5.49(b) negatively. The Kourovka Archive credits the negative answer to Shpilrain (not read;
unverified).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.49 (V. N.
Remeslennikov) (not read; unverified); resolution: V. Shpilrain, Automorphisms of F/R' groups,
Internat. J. Algebra Comput. 1 (1991), 177-184, https://doi.org/10.1142/S0218196791000109. Part (a)
of the same problem was resolved by S. Bachmuth and H. Y. Mochizuki: The nonfinite generation of
Aut(G), G free metabelian of rank 3, Trans. Amer. Math. Soc. 270 (1982), 693-700,
https://doi.org/10.1090/S0002-9947-1982-0645339-3, and Aut(F) → Aut(F/F'') is surjective for free
group F of rank ≥ 4, Trans. Amer. Math. Soc. 292 (1985), 81-101.
-/
public theorem freeSolubleAutomorphismsLift_refuted : ¬ freeSolubleAutomorphismsLift := by
  intro h
  obtain ⟨ψ, hψ⟩ := h 3 2 twistAut
  choose Y hY using fun i => QuotientGroup.mk_surjective (ψ (QuotientGroup.mk (FreeGroup.of i)))
  choose Z hZ using fun i =>
    QuotientGroup.mk_surjective (ψ.symm (QuotientGroup.mk (FreeGroup.of i)))
  have hlift (w : Free) : ψ (QuotientGroup.mk w) = QuotientGroup.mk (FreeGroup.lift Y w) := by
    have : ψ.toMonoidHom.comp (QuotientGroup.mk' _) =
        (QuotientGroup.mk' _).comp (FreeGroup.lift Y) :=
      FreeGroup.ext_hom _ _ fun i => by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
        exact (hY i).symm
    exact DFunLike.congr_fun this w
  refine no_inverse (f := FreeGroup.lift Y) (g := FreeGroup.lift Z) (fun i => ?_) (fun i => ?_)
  · rw [FreeGroup.lift_apply_of]
    exact QuotientGroup.eq.mp (hψ _ _ (hY i).symm)
  · refine QuotientGroup.eq.mp ?_
    rw [FreeGroup.lift_apply_of, ← hlift, hZ, MulEquiv.apply_symm_apply]

end MathlibExt.GroupTheory.FreeSolubleAutomorphismsKourovka5Problem49Wanted
