/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.WittVector.Complete
public import MathlibExt.RingTheory.WittVector.FrobeniusTeichmuller
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.RingTheory.Kaehler.Polynomial
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.Derivations
public import Mathlib.RingTheory.Unramified.Basic

/-!
# Witt vectors of a reduced ring as a complete ring with a Frobenius lift

For prime `p` and a reduced `F_p`-algebra `R`, the Witt vectors of `R` form a `FrobRing`
(`wittFrob`). For a `FrobRing` `A`, sending an element to its Witt coordinates is a ring map
`A → W(A)` (`witt`). The functions `∑ i ≤ n, x_i ^ (p ^ (n - i) - 1) • d x_i` on the Witt vectors of
an `F_p`-algebra are additive (`wittD_add`).
-/

@[expose] public noncomputable section

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing Finset MathlibExt.CrystallineComparison.Internal.RankOneRoot

variable {p : ℕ} [hp : Fact p.Prime]

section WittFrob

variable (R : Type) [CommRing R] [Algebra (ZMod p) R]

private theorem natCast_eq_zero' : (p : R) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_self, map_zero]

private theorem subsingleton_or_charP : Subsingleton R ∨ CharP R p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Or.inl h
  · exact Or.inr ((CharP.charP_iff_prime_eq_zero hp.out).mpr (natCast_eq_zero' R))

variable {R}

private theorem frobenius_coeff (x : WittVector p R) (n : ℕ) :
    (WittVector.frobenius x).coeff n = x.coeff n ^ p := by
  rcases subsingleton_or_charP (p := p) R with h | h
  · exact Subsingleton.elim _ _
  · exact WittVector.coeff_frobenius_charP p x n

private theorem p_pow_mul_coeff_lt (x : WittVector p R) {m n : ℕ} (h : m < n) :
    ((p : WittVector p R) ^ n * x).coeff m = 0 := by
  rcases subsingleton_or_charP (p := p) R with h' | h'
  · exact Subsingleton.elim _ _
  · rw [mul_comm]
    exact WittVector.mul_pow_charP_coeff_zero x h

/-- For prime `p` and Witt vectors over an `F_p`-algebra, coefficient `m + n` of `p ^ n * x` is
coefficient `m` of `x` raised to `p ^ n`. -/
theorem p_pow_mul_coeff_add (x : WittVector p R) (m n : ℕ) :
    ((p : WittVector p R) ^ n * x).coeff (m + n) = x.coeff m ^ p ^ n := by
  rcases subsingleton_or_charP (p := p) R with h' | h'
  · exact Subsingleton.elim _ _
  · rw [mul_comm]
    exact WittVector.mul_pow_charP_coeff_succ x

/-- For prime `p`, a Witt vector over an `F_p`-algebra is divisible by `p ^ n` exactly when the
first `n` coefficients vanish and every later coefficient is a `p ^ n`-th power. -/
theorem p_pow_dvd_iff (x : WittVector p R) (n : ℕ) : (p : WittVector p R) ^ n ∣ x ↔
    (∀ i < n, x.coeff i = 0) ∧ ∀ i, ∃ r, x.coeff (i + n) = r ^ p ^ n := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨fun i hi => p_pow_mul_coeff_lt y hi, fun i => ⟨_, p_pow_mul_coeff_add y i n⟩⟩
  · rintro ⟨h1, h2⟩
    choose r hr using h2
    refine ⟨WittVector.mk p r, WittVector.ext fun i => ?_⟩
    by_cases h : i < n
    · rw [h1 i h, p_pow_mul_coeff_lt _ h]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩
      rw [hr, p_pow_mul_coeff_add, WittVector.coeff_mk]

omit [Algebra (ZMod p) R] in
/-- For prime `p` and Witt vectors over a commutative ring, equal truncations of length `n` give
equal coefficients at each index `i < n`. -/
theorem coeff_eq_of_truncate {x y : WittVector p R} {n i : ℕ} (hi : i < n)
    (h : WittVector.truncate n x = WittVector.truncate n y) : x.coeff i = y.coeff i :=
  (WittVector.coeff_truncate x ⟨i, hi⟩).symm.trans
    ((congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h).trans (WittVector.coeff_truncate y ⟨i, hi⟩))

/-- Witt vectors over an `F_p`-algebra which are congruent modulo `p ^ n` have the same first `n`
coefficients. -/
theorem coeff_eq_of_dvd_sub {x y : WittVector p R} {n : ℕ}
    (h : (p : WittVector p R) ^ n ∣ x - y) {i : ℕ} (hi : i < n) : x.coeff i = y.coeff i := by
  exact WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.mpr ((p_pow_dvd_iff _ _).mp h).1 i hi

/-- The structure map of the Witt vectors over the `p`-adic integers. -/
def wittAlg : ℤ_[p] →+* WittVector p R :=
  (WittVector.map (algebraMap (ZMod p) R)).comp (WittVector.equiv p).symm.toRingHom

/-- For prime `p` and an `F_p`-algebra, Witt Frobenius fixes the image of the `p`-adic integers
under `wittAlg`. -/
theorem frobenius_wittAlg (r : ℤ_[p]) :
    WittVector.frobenius (wittAlg (R := R) r) = wittAlg r := by
  refine WittVector.ext fun n => ?_
  rw [frobenius_coeff]
  change (WittVector.map (algebraMap (ZMod p) R) _).coeff n ^ p =
    (WittVector.map (algebraMap (ZMod p) R) _).coeff n
  rw [WittVector.map_coeff, ← map_pow, ZMod.pow_card]

omit [Algebra (ZMod p) R] in
/-- A Witt vector with vanishing first coefficient is a Verschiebung. -/
private theorem exists_verschiebung (x : WittVector p R) (h : x.coeff 0 = 0) :
    ∃ y, WittVector.verschiebung y = x :=
  ⟨WittVector.mk p fun n => x.coeff (n + 1), WittVector.ext fun n => by
    cases n with
    | zero => rw [WittVector.verschiebung_coeff_zero, h]
    | succ n => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]⟩

omit [Algebra (ZMod p) R] in
private theorem coeff_zero_sub (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff : WittVector p R →+* R) x y

omit [Algebra (ZMod p) R] in
private theorem dvd_verschiebung_pow (y : WittVector p R) :
    (p : WittVector p R) ∣ WittVector.verschiebung y ^ p := by
  have h1 : (p : WittVector p R) ∣ WittVector.verschiebung y ^ 2 := by
    refine ⟨WittVector.verschiebung (y * y), ?_⟩
    rw [pow_two, ← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung,
      ← mul_assoc, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_comm (p : WittVector p R)]
  exact h1.trans (pow_dvd_pow _ hp.out.two_le)

omit [Algebra (ZMod p) R] in
/-- For prime `p` and Witt vectors over a commutative ring, Frobenius and the `p`-th power map agree
modulo `p`. -/
theorem dvd_frobenius_sub_pow (x : WittVector p R) :
    (p : WittVector p R) ∣ WittVector.frobenius x - x ^ p := by
  obtain ⟨y, hy⟩ := exists_verschiebung (x - WittVector.teichmuller p (x.coeff 0))
    (by rw [coeff_zero_sub, WittVector.teichmuller_coeff_zero, sub_self])
  have hx : x = WittVector.teichmuller p (x.coeff 0) + WittVector.verschiebung y := by
    rw [hy]; ring
  have h1 : WittVector.frobenius x =
      WittVector.teichmuller p (x.coeff 0) ^ p + p * y := by
    conv_lhs => rw [hx]
    rw [map_add, WittVector.frobenius_teichmuller_eq, map_pow, WittVector.frobenius_verschiebung,
      mul_comm y]
  have h2 := dvd_add_pow_sub (p := p) (WittVector.teichmuller p (x.coeff 0))
    (WittVector.verschiebung y)
  rw [← hx] at h2
  have h3 : WittVector.frobenius x - x ^ p = p * y - (x ^ p -
      (WittVector.teichmuller p (x.coeff 0) ^ p + WittVector.verschiebung y ^ p)) -
        WittVector.verschiebung y ^ p := by
    rw [h1]; ring
  rw [h3]
  exact dvd_sub (dvd_sub (dvd_mul_right _ _) h2) (dvd_verschiebung_pow y)

variable (R)

/-- **The Witt vectors of a reduced `F_p`-algebra** as a complete ring with a Frobenius lift. -/
def wittFrob (hR : ∀ x : R, x ^ p = 0 → x = 0) : FrobRing p :=
  letI : Algebra ℤ_[p] (WittVector p R) := wittAlg.toAlgebra
  { carrier := WittVector p R
    φ := { (WittVector.frobenius : WittVector p R →+* WittVector p R) with
      commutes' := frobenius_wittAlg }
    φ_sub_pow := dvd_frobenius_sub_pow
    torsionFree := fun x hx => WittVector.ext fun n => by
      have h := p_pow_mul_coeff_add x n 1
      rw [pow_one, pow_one, hx, WittVector.zero_coeff] at h
      rw [hR _ h.symm, WittVector.zero_coeff]
    complete := by
      refine isAdicComplete_of (fun x hx => WittVector.ext fun n => ?_) fun f hf => ?_
      · rw [((p_pow_dvd_iff x (n + 1)).mp (hx (n + 1))).1 n (Nat.lt_succ_self n),
          WittVector.zero_coeff]
      · have hle {m n : ℕ} (hmn : m ≤ n) : (p : WittVector p R) ^ m ∣ f m - f n := by
          induction n, hmn using Nat.le_induction with
          | base => rw [sub_self]; exact dvd_zero _
          | succ n hn ih =>
            have h2 : f m - f (n + 1) = (f m - f n) + (f n - f (n + 1)) := by ring
            rw [h2]
            exact dvd_add ih ((pow_dvd_pow _ hn).trans (hf n))
        let x : WittVector p R := WittVector.mk p fun i => (f (i + 1)).coeff i
        have hx (i k : ℕ) (hik : i < k) : (f k).coeff i = x.coeff i := by
          rw [WittVector.coeff_mk]
          exact (coeff_eq_of_dvd_sub (hle (show i + 1 ≤ k from hik)) (Nat.lt_succ_self i)).symm
        have hsub (n k i : ℕ) (hik : i < k) : (f n - x).coeff i = (f n - f k).coeff i := by
          have h1 : WittVector.truncate k (f n - x) = WittVector.truncate k (f n - f k) := by
            rw [map_sub, map_sub]
            congr 1
            refine TruncatedWittVector.ext fun j => ?_
            rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hx j k j.2]
          exact coeff_eq_of_truncate hik h1
        refine ⟨x, fun n => (p_pow_dvd_iff _ _).mpr ⟨fun i hi => ?_, fun i => ?_⟩⟩
        · rw [hsub n n i hi, sub_self, WittVector.zero_coeff]
        · rw [hsub n (i + n + 1) (i + n) (Nat.lt_succ_self _)]
          exact ((p_pow_dvd_iff _ _).mp (hle (show n ≤ i + n + 1 by omega))).2 i }

end WittFrob

namespace FrobRing

variable (A : FrobRing p)

/-- Witt vectors over a `FrobRing p` are determined by their ghost components. -/
private theorem ghost_ext {x y : WittVector p A}
    (h : ∀ n, WittVector.ghostComponent n x = WittVector.ghostComponent n y) : x = y := by
  have hsum (x : WittVector p A) (n : ℕ) : WittVector.ghostComponent n x =
      (p : A) ^ n * x.coeff n + ∑ i ∈ range n, (p : A) ^ i * x.coeff i ^ p ^ (n - i) := by
    rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum, sum_range_succ,
      add_comm]
    simp
  refine WittVector.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := h n
    rw [hsum, hsum, sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)], add_left_inj] at h1
    exact (isLeftRegular_of_non_zero_divisor (p : A) A.torsionFree).pow n h1

private theorem ghost_coord (x : A) (n : ℕ) :
    WittVector.ghostComponent n (WittVector.mk p (coord p A.φ x)) = A.φ^[n] x := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum,
    ← coord_spec p A.φ A.φ_sub_pow x n]
  refine sum_congr rfl fun i _ => ?_
  simp

/-- **Witt coordinates.** The ring map to the Witt vectors sending an element to its Witt
coordinates. -/
private def witt : A →+* WittVector p A where
  toFun x := WittVector.mk p (coord p A.φ x)
  map_one' := ghost_ext A fun n => by
    rw [ghost_coord, map_one]
    exact Function.iterate_fixed (map_one A.φ) n
  map_zero' := ghost_ext A fun n => by
    rw [ghost_coord, map_zero]
    exact Function.iterate_fixed (map_zero A.φ) n
  map_add' x y := ghost_ext A fun n => by
    rw [map_add, ghost_coord, ghost_coord, ghost_coord]
    exact iterate_map_add A.φ n x y
  map_mul' x y := ghost_ext A fun n => by
    rw [map_mul, ghost_coord, ghost_coord, ghost_coord]
    exact iterate_map_mul A.φ n x y

private theorem witt_coeff_zero (x : A) : (A.witt x).coeff 0 = x := by
  have h := ghost_coord A x 0
  rw [WittVector.ghostComponent_apply, wittPolynomial_zero, MvPolynomial.aeval_X] at h
  exact h

private theorem witt_φ (x : A) : A.witt (A.φ x) = WittVector.frobenius (A.witt x) :=
  ghost_ext A fun n => by
    rw [WittVector.ghostComponent_frobenius]
    change WittVector.ghostComponent n (WittVector.mk p (coord p A.φ (A.φ x))) =
      WittVector.ghostComponent (n + 1) (WittVector.mk p (coord p A.φ x))
    rw [ghost_coord, ghost_coord, Function.iterate_succ_apply]

private theorem witt_rank_one {b : A} (hb : A.φ b = b ^ p) :
    A.witt b = WittVector.teichmuller p b :=
  ghost_ext A fun n => by
    rw [WittVector.ghostComponent_teichmuller]
    change WittVector.ghostComponent n (WittVector.mk p (coord p A.φ b)) = _
    rw [ghost_coord]
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, hb, ← pow_mul, ← pow_succ']

end FrobRing

/-! ### Divided derivatives of ghost components -/

section WittD

/-- The divided derivative of the `n`-th ghost component. -/
private def wittD (K R : Type) [CommRing K] [CommRing R] [Algebra K R] (n : ℕ)
    (x : WittVector p R) : Ω[R⁄K] :=
  ∑ i ∈ range (n + 1), x.coeff i ^ (p ^ (n - i) - 1) • KaehlerDifferential.D K R (x.coeff i)

private theorem p_pow_smul_wittD (K R : Type) [CommRing K] [CommRing R] [Algebra K R] (n : ℕ)
    (x : WittVector p R) : (p : R) ^ n • wittD K R n x =
      KaehlerDifferential.D K R (WittVector.ghostComponent n x) := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum, wittD,
    smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1 : (MvPolynomial.aeval x.coeff (MvPolynomial.C ((p : ℤ) ^ i) *
      MvPolynomial.X i ^ p ^ (n - i)) : R) = (p ^ i : ℕ) • x.coeff i ^ p ^ (n - i) := by
    rw [nsmul_eq_mul]; simp
  rw [h1, map_nsmul, Derivation.leibniz_pow, ← mul_smul, ← Nat.cast_smul_eq_nsmul R,
    ← Nat.cast_smul_eq_nsmul R, ← mul_smul, ← mul_smul]
  congr 1
  push_cast
  rw [← pow_add, Nat.add_sub_of_le hi']

/-- Naturality of the divided derivatives. -/
private theorem map_wittD {K R K' R' : Type} [CommRing K] [CommRing R] [Algebra K R] [CommRing K']
    [CommRing R'] [Algebra K' R'] [Algebra K K'] [Algebra R R'] [Algebra K R']
    [IsScalarTower K K' R'] [IsScalarTower K R R'] (n : ℕ) (x : WittVector p R) :
    KaehlerDifferential.map K K' R R' (wittD K R n x) =
      wittD K' R' n (WittVector.map (algebraMap R R') x) := by
  rw [wittD, wittD, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, KaehlerDifferential.map_D, WittVector.map_coeff, ← map_pow, algebraMap_smul]

/-- The divided derivatives of ghost components are additive. -/
private theorem wittD_add {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (n : ℕ)
    (x y : WittVector p R) : wittD K R n (x + y) = wittD K R n x + wittD K R n y := by
  let U := MvPolynomial (ℕ ⊕ ℕ) ℤ
  let f : U →+* R := (MvPolynomial.aeval (Sum.elim x.coeff y.coeff) : U →ₐ[ℤ] R).toRingHom
  let _ : Algebra U R := f.toAlgebra
  have : IsScalarTower ℤ U R := IsScalarTower.of_algebraMap_eq fun r => by
    rw [eq_intCast, eq_intCast, map_intCast]
  let u : WittVector p U := WittVector.mk p fun i => MvPolynomial.X (Sum.inl i)
  let v : WittVector p U := WittVector.mk p fun i => MvPolynomial.X (Sum.inr i)
  have hu : WittVector.map (algebraMap U R) u = x := WittVector.ext fun i => by
    rw [WittVector.map_coeff, WittVector.coeff_mk]
    exact MvPolynomial.aeval_X _ _
  have hv : WittVector.map (algebraMap U R) v = y := WittVector.ext fun i => by
    rw [WittVector.map_coeff, WittVector.coeff_mk]
    exact MvPolynomial.aeval_X _ _
  have huv : wittD ℤ U n (u + v) = wittD ℤ U n u + wittD ℤ U n v := by
    have h1 : (p : U) ^ n • wittD ℤ U n (u + v) =
        (p : U) ^ n • (wittD ℤ U n u + wittD ℤ U n v) := by
      rw [smul_add, p_pow_smul_wittD, p_pow_smul_wittD, p_pow_smul_wittD, map_add, map_add]
    have h2 : (p : U) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    let B := KaehlerDifferential.mvPolynomialBasis ℤ (ℕ ⊕ ℕ)
    refine B.ext_elem fun i => ?_
    have h3 := congrArg (fun w => B.repr w i) h1
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
    exact mul_left_cancel₀ h2 h3
  have h4 := congrArg (KaehlerDifferential.map ℤ K U R) huv
  rwa [map_add, map_wittD, map_wittD, map_wittD, map_add, hu, hv] at h4

private theorem wittD_sub {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (n : ℕ)
    (x y : WittVector p R) : wittD K R n (x - y) = wittD K R n x - wittD K R n y := by
  rw [eq_sub_iff_add_eq, ← wittD_add, sub_add_cancel]

private theorem wittD_verschiebung {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (n : ℕ)
    (x : WittVector p R) : wittD K R (n + 1) (WittVector.verschiebung x) = wittD K R n x := by
  rw [wittD, sum_range_succ', WittVector.verschiebung_coeff_zero, map_zero, smul_zero, add_zero,
    wittD]
  refine sum_congr rfl fun i _ => ?_
  rw [WittVector.verschiebung_coeff_succ, Nat.add_sub_add_right]

private theorem wittD_teichmuller {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (n : ℕ)
    (r : R) :
    wittD K R n (WittVector.teichmuller p r) = r ^ (p ^ n - 1) • KaehlerDifferential.D K R r := by
  rw [wittD, sum_range_succ', WittVector.teichmuller_coeff_zero, Nat.sub_zero,
    sum_eq_zero fun i _ => ?_, zero_add]
  rw [WittVector.teichmuller_coeff_pos p r _ (Nat.succ_pos i), map_zero, smul_zero]

end WittD

end MathlibExt.CrystallineComparison.Internal

end

/-!
## The projection of the ring of a universal framed point

Let `q` be a universal framed point of `(R, z)` with values in `A`, where `R` is a reduced
`F_p`-algebra. There is a map `wlift` from `A` to the Witt vectors of `R` and a ring map `proj : A →
R` with `proj (b s) = z s`. For a finite family admitting a ring map `e : R →+* Bar p A` with `e r ^
p = q.g r`, `defect_key` expresses each divided ghost derivative as `partD` plus a weighted sum of
the defects of the Witt coordinates.
-/

@[expose] public noncomputable section

open Finset MathlibExt.CrystallineComparison.Internal.RankOneRoot

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing

variable {p : ℕ} [hp : Fact p.Prime]

namespace FrobRing

/-- Every ring map between two `FrobRing p` objects respects the structure maps from the `p`-adic
integers. -/
theorem ringHom_algebraMap {A B : FrobRing p} (f : A →+* B) (r : ℤ_[p]) :
    f (algebraMap ℤ_[p] A r) = algebraMap ℤ_[p] B r := by
  refine B.eq_of_dvd_sub fun n => ?_
  have h1 : (p : ℤ_[p]) ^ n ∣ r - (r.appr n : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton]
    exact PadicInt.appr_spec n r
  obtain ⟨c, hc⟩ := h1
  have h2 : r = (r.appr n : ℤ_[p]) + (p : ℤ_[p]) ^ n * c := by rw [← hc]; ring
  refine ⟨f (algebraMap ℤ_[p] A c) - algebraMap ℤ_[p] B c, ?_⟩
  conv_lhs => rw [h2]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring

/-- A ring map compatible with the Frobenius lifts. -/
def Hom.ofRingHom {A B : FrobRing p} (f : A →+* B) (h : ∀ x, B.φ (f x) = f (A.φ x)) :
    Hom A B where
  toAlg := { f with commutes' := ringHom_algebraMap f }
  comm := h

end FrobRing

section Teichmuller

variable {R : Type} [CommRing R] [Algebra (ZMod p) R] (hR : ∀ x : R, x ^ p = 0 → x = 0)

private theorem wittFrob_φ (x : wittFrob R hR) :
    (wittFrob R hR).φ x = WittVector.frobenius (show WittVector p R from x) := rfl

/-- Over a reduced `F_p`-algebra, the Frobenius of a Witt vector with zero first coordinate is
divisible by `p`. -/
theorem dvd_φ_of_coeff0 (x : wittFrob R hR)
    (hx : (WittVector.constantCoeff : wittFrob R hR →+* R) x = 0) :
    (p : wittFrob R hR) ∣ (wittFrob R hR).φ x := by
  obtain ⟨y, hy⟩ := exists_verschiebung (show WittVector p R from x) hx
  refine ⟨y, ?_⟩
  rw [wittFrob_φ]
  change WittVector.frobenius (show WittVector p R from x) = _
  rw [← hy, WittVector.frobenius_verschiebung, mul_comm]
  rfl

variable {S : Type} (z : S → R)

/-- The framed point of the Witt vectors given by Teichmüller representatives. -/
def tau : Pt z (wittFrob R hR) where
  g := RingHom.liftOfSurjective (WittVector.constantCoeff : wittFrob R hR →+* R)
    (WittVector.constantCoeff_surjective p)
    ⟨(wittFrob R hR).red.comp (wittFrob R hR).φ.toRingHom, fun x hx => by
      rw [RingHom.mem_ker]
      change (wittFrob R hR).red ((wittFrob R hR).φ x) = 0
      rw [Ideal.Quotient.eq_zero_iff_dvd]
      exact dvd_φ_of_coeff0 hR x hx⟩
  b s := (WittVector.teichmuller p (z s) : WittVector p R)
  φ_b s := by
    change WittVector.frobenius (WittVector.teichmuller p (z s)) =
      WittVector.teichmuller p (z s) ^ p
    rw [WittVector.frobenius_teichmuller_eq, map_pow]
  g_z s := by
    have h : z s = (WittVector.constantCoeff : wittFrob R hR →+* R)
        (WittVector.teichmuller p (z s) : WittVector p R) :=
      (WittVector.teichmuller_coeff_zero p (z s)).symm
    conv_lhs => rw [h]
    refine (RingHom.liftOfRightInverse_comp_apply
      (WittVector.constantCoeff : wittFrob R hR →+* R) _ _ _ _).trans ?_
    exact (wittFrob R hR).red_φ _

/-- For a reduced `F_p`-algebra, applying the ring map of the Teichmüller point to the first Witt
coefficient gives the reduction of the Frobenius image. -/
theorem tau_g (x : wittFrob R hR) :
    (tau hR z).g ((WittVector.constantCoeff : wittFrob R hR →+* R) x) =
      (wittFrob R hR).red ((wittFrob R hR).φ x) :=
  RingHom.liftOfRightInverse_comp_apply (WittVector.constantCoeff : wittFrob R hR →+* R) _ _ _ x

end Teichmuller

namespace Pt.IsUniversal

variable {R : Type} [CommRing R] [Algebra (ZMod p) R] (hR : ∀ x : R, x ^ p = 0 → x = 0)
  {S : Type} {z : S → R} {A : FrobRing p} {q : Pt z A} (hq : q.IsUniversal)

/-- The map to the Witt vectors. -/
def wlift : Hom A (wittFrob R hR) := hq.lift (tau hR z)

/-- **The projection** from the ring of a universal framed point to `R`. -/
def proj : A →+* R :=
  (WittVector.constantCoeff : wittFrob R hR →+* R).comp (hq.wlift hR).toAlg.toRingHom

/-- For a universal framed point over a reduced `F_p`-algebra, the projection is the first
coefficient of the Witt lift. -/
theorem proj_apply (x : A) : hq.proj hR x =
    (WittVector.constantCoeff : wittFrob R hR →+* R) (hq.wlift hR x) := rfl

/-- For a universal framed point over a reduced `F_p`-algebra, the Witt lift sends each root to the
Teichmüller representative of the corresponding coordinate. -/
theorem wlift_b (s : S) :
    hq.wlift hR (q.b s) = (WittVector.teichmuller p (z s) : WittVector p R) :=
  hq.lift_b (tau hR z) s

private theorem proj_b (s : S) : hq.proj hR (q.b s) = z s := by
  rw [proj_apply, wlift_b]
  exact WittVector.teichmuller_coeff_zero p (z s)

private theorem proj_φ (x : A) : hq.proj hR (A.φ x) = hq.proj hR x ^ p := by
  rw [proj_apply, ← Hom.φ_apply, wittFrob_φ]
  exact frobenius_coeff _ 0

private theorem proj_φ_iterate (n : ℕ) (x : A) : hq.proj hR (A.φ^[n] x) = hq.proj hR x ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', proj_φ, ih, ← pow_mul, ← pow_succ]

/-- The projection of a universal framed point over a reduced `F_p`-algebra kills multiples of
`p`. -/
theorem proj_natCast_mul (x : A) : hq.proj hR (p * x) = 0 := by
  rw [map_mul, map_natCast, natCast_eq_zero' R, zero_mul]

private theorem proj_of_red {x : A} {r : R} (h : A.red x = q.g r) : hq.proj hR x = r ^ p := by
  obtain ⟨w, rfl⟩ := WittVector.constantCoeff_surjective p r
  have h1 : (wittFrob R hR).red (hq.wlift hR x) =
      (wittFrob R hR).red ((wittFrob R hR).φ w) := by
    rw [← Hom.bar_mk, h, wlift, hq.lift_g]
    exact tau_g hR z w
  obtain ⟨v, hv⟩ := (bar_eq _ _).mp h1
  have h2 : hq.wlift hR x = (wittFrob R hR).φ w + (p : wittFrob R hR) * v := by rw [← hv]; ring
  rw [proj_apply, h2]
  erw [map_add, map_mul, map_natCast, natCast_eq_zero' R, zero_mul, add_zero]
  exact frobenius_coeff _ 0

include hR in
/-- The `p`-th power map of a reduced `F_p`-algebra is injective. -/
private theorem pow_injective {x y : R} (h : x ^ p = y ^ p) : x = y := by
  refine sub_eq_zero.mp (hR _ ?_)
  obtain ⟨c, hc⟩ := dvd_add_pow_sub (p := p) (x - y) y
  rw [natCast_eq_zero' R, zero_mul, sub_add_cancel, sub_eq_zero, h] at hc
  exact left_eq_add.mp (hc.trans (add_comm _ _))

/-- For a universal framed point `q` over a reduced `F_p`-algebra `R`, given a ring map
`e : R →+* Bar p A` with `e r ^ p = q.g r` for every `r`, every lift of `e r` to `A` projects to
`r`. -/
theorem proj_of_root (e : R →+* Bar p A) (he : ∀ r, e r ^ p = q.g r) {x : A} {r : R}
    (hx : A.red x = e r) : hq.proj hR x = r := by
  refine pow_injective hR ?_
  rw [← map_pow]
  refine hq.proj_of_red hR ?_
  rw [map_pow, hx, he]

/-- For a reduced `F_p`-algebra `R` and a ring map `e : R →+* Bar p A` with `e r ^ p = q.g r`, the
Witt coordinates of `wlift x` are the projections of the Witt coordinates of `x`. -/
private theorem wlift_eq (e : R →+* Bar p A) (he : ∀ r, e r ^ p = q.g r) (x : A) :
    hq.wlift hR x = (WittVector.map (hq.proj hR) (A.witt x) : WittVector p R) := by
  let f : A →+* wittFrob R hR := (WittVector.map (hq.proj hR)).comp A.witt
  have hf (x : A) : f x = (WittVector.map (hq.proj hR) (A.witt x) : WittVector p R) := rfl
  have hfφ (x : A) : (wittFrob R hR).φ (f x) = f (A.φ x) := by
    change WittVector.frobenius (WittVector.map (hq.proj hR) (A.witt x)) =
      WittVector.map (hq.proj hR) (A.witt (A.φ x))
    rw [witt_φ]
    exact ((WittVector.frobenius_isPoly p).map (hq.proj hR) (A.witt x)).symm
  have h : hq.wlift hR = Hom.ofRingHom f hfφ := by
    refine hq.hom_ext (fun r => ?_) fun s => ?_
    · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e r)
      have h1 : q.g r = A.red (A.φ x) := by rw [red_φ, ← he]; exact congrArg (· ^ p) hx.symm
      rw [h1, Hom.bar_mk, Hom.bar_mk, bar_eq, ← Hom.φ_apply, ← Hom.φ_apply, ← map_sub]
      refine dvd_φ_of_coeff0 hR _ ?_
      erw [map_sub, sub_eq_zero]
      change hq.proj hR x = (WittVector.map (hq.proj hR) (A.witt x)).coeff 0
      rw [WittVector.map_coeff, witt_coeff_zero]
    · rw [wlift_b]
      change _ = (WittVector.map (hq.proj hR) (A.witt (q.b s)) : WittVector p R)
      rw [witt_rank_one A (q.φ_b s), WittVector.map_teichmuller, proj_b]
  exact DFunLike.congr_fun h x

/-! ### Compatibility with derivations -/

variable [Fintype S] [DecidableEq S]

/-- The part of the differential of the projection given by the derivations. -/
def part (x : A) : Ω[R⁄ZMod p] :=
  ∑ s, hq.proj hR (hq.D x s) • KaehlerDifferential.D (ZMod p) R (z s)

/-- The defect of the compatibility of the projection with derivations. -/
def Defect (x : A) : Ω[R⁄ZMod p] :=
  KaehlerDifferential.D (ZMod p) R (hq.proj hR x) - hq.part hR x

private theorem defect_add (x y : A) : hq.Defect hR (x + y) = hq.Defect hR x + hq.Defect hR y := by
  simp only [Defect, part, map_add, D_add, add_smul, sum_add_distrib]
  abel

private theorem defect_mul (x y : A) : hq.Defect hR (x * y) =
    hq.proj hR x • hq.Defect hR y + hq.proj hR y • hq.Defect hR x := by
  simp only [Defect, part, map_mul, map_add, D_mul, add_smul, sum_add_distrib, mul_smul,
    Derivation.leibniz, smul_sub, smul_sum]
  abel

private theorem defect_b (s : S) : hq.Defect hR (q.b s) = 0 := by
  rw [Defect, part, proj_b, sum_eq_single_of_mem s (mem_univ s) fun t _ ht => by
    rw [D_b, Pi.single_eq_of_ne ht, map_zero, zero_smul], D_b, Pi.single_eq_same, map_one, one_smul,
    sub_self]

private theorem defect_natCast_mul (x : A) : hq.Defect hR (p * x) = 0 := by
  rw [Defect, part, proj_natCast_mul, map_zero, sum_eq_zero fun s _ => ?_, sub_zero]
  rw [D_natCast_mul, proj_natCast_mul, zero_smul]

private theorem defect_eq_of_dvd {x y : A} (h : (p : A) ∣ x - y) :
    hq.Defect hR x = hq.Defect hR y := by
  obtain ⟨w, hw⟩ := h
  have h1 : x = y + p * w := by rw [← hw]; ring
  rw [h1, defect_add, defect_natCast_mul, add_zero]

omit [Fintype S] [Algebra (ZMod p) R] in
private theorem D_φ_iterate (n : ℕ) (x : A) (s : S) : hq.D (A.φ^[n] x) s =
    (p : A) ^ n * (q.b s ^ (p ^ n - 1) * A.φ^[n] (hq.D x s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', D_φ, ih, map_mul, map_mul, map_pow, map_pow, map_natCast,
      q.φ_b, Function.iterate_succ_apply', ← pow_mul]
    have h1 : p ^ (n + 1) - 1 = (p - 1) + p * (p ^ n - 1) := by
      have h2 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
      have h3 : 1 ≤ p := hp.out.one_le
      rw [pow_succ', Nat.mul_sub_one]
      have h4 : p ≤ p * p ^ n := Nat.le_mul_of_pos_right p (pow_pos hp.out.pos n)
      omega
    rw [h1, pow_add, pow_succ']
    ring

omit [Fintype S] [Algebra (ZMod p) R] in
/-- The derivatives of the Witt coordinates. -/
private theorem sum_D_coord (n : ℕ) (x : A) (s : S) :
    ∑ i ∈ range (n + 1), (A.witt x).coeff i ^ (p ^ (n - i) - 1) * hq.D ((A.witt x).coeff i) s =
      q.b s ^ (p ^ n - 1) * A.φ^[n] (hq.D x s) := by
  apply (isLeftRegular_of_non_zero_divisor (p : A) A.torsionFree).pow n
  dsimp only
  rw [← D_φ_iterate, ← ghost_coord A x n, WittVector.ghostComponent_apply,
    wittPolynomial_eq_sum_C_mul_X_pow, map_sum, mul_sum]
  let δ : A →+ A := AddMonoidHom.mk' (fun x => hq.D x s) fun x y => hq.D_add x y s
  have hδpow (x : A) (m : ℕ) : hq.D (x ^ m) s = (m : A) * (x ^ (m - 1) * hq.D x s) := by
    induction m with
    | zero =>
      have h1 := hq.D_algebraMap 1 s
      rw [map_one] at h1
      simp [h1]
    | succ m ih =>
      rw [pow_succ, D_mul, ih]
      cases m with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
  change _ = δ _
  rw [map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1 : (MvPolynomial.aeval (A.witt x).coeff (MvPolynomial.C ((p : ℤ) ^ i) *
      MvPolynomial.X i ^ p ^ (n - i)) : A) = (p ^ i : ℕ) * (A.witt x).coeff i ^ p ^ (n - i) := by
    simp
  change _ = hq.D (MvPolynomial.aeval (A.witt x).coeff _) s
  rw [h1, D_natCast_mul, hδpow, ← Nat.add_sub_of_le hi', pow_add, Nat.add_sub_cancel_left]
  push_cast
  ring

/-- The expected value of the divided derivatives of ghost components. -/
private def partD (n : ℕ) (x : A) : Ω[R⁄ZMod p] :=
  ∑ s, (z s ^ (p ^ n - 1) * hq.proj hR (hq.D x s) ^ p ^ n) • KaehlerDifferential.D (ZMod p) R (z s)

/-- **The key identity.** For a finite family over a reduced `F_p`-algebra and `e` with
`e r ^ p = q.g r`, the divided ghost derivative is `partD` plus a weighted sum of defects. -/
private theorem defect_key (e : R →+* Bar p A) (he : ∀ r, e r ^ p = q.g r) (n : ℕ) (x : A) :
    wittD (ZMod p) R n (hq.wlift hR x : WittVector p R) = hq.partD hR n x +
      ∑ i ∈ range (n + 1), hq.proj hR ((A.witt x).coeff i) ^ (p ^ (n - i) - 1) •
        hq.Defect hR ((A.witt x).coeff i) := by
  have h1 : hq.partD hR n x = ∑ i ∈ range (n + 1),
      hq.proj hR ((A.witt x).coeff i) ^ (p ^ (n - i) - 1) • hq.part hR ((A.witt x).coeff i) := by
    simp only [part, smul_sum]
    rw [sum_comm, partD]
    refine sum_congr rfl fun s _ => ?_
    have h2 := congrArg (hq.proj hR) (hq.sum_D_coord n x s)
    rw [map_mul, map_pow, proj_b, proj_φ_iterate] at h2
    rw [← h2, map_sum, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, mul_smul]
  rw [h1, ← sum_add_distrib, hq.wlift_eq hR e he x, wittD]
  refine sum_congr rfl fun i _ => ?_
  rw [WittVector.map_coeff, ← smul_add, Defect, add_sub_cancel]

/-- For a finite family over a reduced `F_p`-algebra and a ring map `e` with `e r ^ p = q.g r`, if
`Defect` vanishes on all of `A`, the divided ghost derivatives have the expected values `partD`. -/
private theorem wittD_of_defect (e : R →+* Bar p A) (he : ∀ r, e r ^ p = q.g r)
    (h : ∀ x, hq.Defect hR x = 0) (n : ℕ) (x : A) :
    wittD (ZMod p) R n (hq.wlift hR x : WittVector p R) = hq.partD hR n x := by
  rw [hq.defect_key hR e he, sum_eq_zero fun i _ => by rw [h, smul_zero], add_zero]

/-- For a finite family over a reduced `F_p`-algebra and a ring map `e` with `e r ^ p = q.g r`, if
all divided ghost derivatives of `wlift x` have the expected values `partD`, the defects of all
Witt coordinates of `x` vanish. -/
private theorem defect_of_wittD (e : R →+* Bar p A) (he : ∀ r, e r ^ p = q.g r) (x : A)
    (h : ∀ n, wittD (ZMod p) R n (hq.wlift hR x : WittVector p R) = hq.partD hR n x) (n : ℕ) :
    hq.Defect hR ((A.witt x).coeff n) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := hq.defect_key hR e he n x
    rw [h n, sum_range_succ, sum_eq_zero fun i hi => by rw [ih i (mem_range.mp hi), smul_zero],
      zero_add, Nat.sub_self, pow_zero, Nat.sub_self, pow_zero, one_smul] at h1
    exact left_eq_add.mp h1

end Pt.IsUniversal

end MathlibExt.CrystallineComparison.Internal

end

/-!
## The projection is compatible with derivations

For finite étale coordinates over a reduced `F_p`-algebra `R` and a universal point with `q.g r = e
r ^ p` for an equivalence `e : R ≃+* Bar p A`, the projection is compatible with derivations
(`defect_etale`). For a finite family with a root map `e`, compatibility persists for a compatible
extended universal point over `A.adjoin (A.φ w)` whose new root is `adjoinRoot A (A.φ w)`, provided
`A.red w = e (z' none)` (`defect_adjoin`).
-/

@[expose] public noncomputable section

open Finset MathlibExt.CrystallineComparison.Internal.RankOneRoot

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing

variable {p : ℕ} [hp : Fact p.Prime]

namespace Pt.IsUniversal

variable {R : Type} [CommRing R] [Algebra (ZMod p) R] (hR : ∀ x : R, x ^ p = 0 → x = 0)

section Etale

/-- **Étale coordinates.** Compatibility holds for finite étale coordinates in a reduced
`F_p`-algebra when `q.g` is the `p`-th power of the reduction equivalence `e`. -/
theorem defect_etale {T : Type} [Fintype T] [DecidableEq T]
    [Algebra (MvPolynomial T (ZMod p)) R] [IsScalarTower (ZMod p) (MvPolynomial T (ZMod p)) R]
    [Algebra.Etale (MvPolynomial T (ZMod p)) R] {z : T → R}
    (hz : ∀ t, algebraMap (MvPolynomial T (ZMod p)) R (MvPolynomial.X t) = z t)
    {A : FrobRing p} {q : Pt z A} (hq : q.IsUniversal) (e : R ≃+* Bar p A)
    (he : ∀ r, q.g r = e r ^ p) (x : A) : hq.Defect hR x = 0 := by
  let k := MvPolynomial T (ZMod p)
  have he' (r : R) : e.toRingHom r ^ p = q.g r := (he r).symm
  choose σ hσ using fun r : R => Ideal.Quotient.mk_surjective (e r)
  have hπ (r : R) : hq.proj hR (σ r) = r := hq.proj_of_root hR e.toRingHom he' (hσ r)
  have hdef {x y : A} (h : A.red x = A.red y) : hq.Defect hR x = hq.Defect hR y :=
    hq.defect_eq_of_dvd hR ((bar_eq _ _).mp h)
  let δ₀ : Derivation ℤ R Ω[R⁄ZMod p] :=
    Derivation.mk' (AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun r => hq.Defect hR (σ r))
      fun r s => by
        rw [← hq.defect_add hR]
        refine hdef ?_
        rw [map_add]
        exact (hσ _).trans ((map_add e r s).trans (congrArg₂ _ (hσ r) (hσ s)).symm)))
      fun r s => by
        change hq.Defect hR (σ (r * s)) = r • hq.Defect hR (σ s) + s • hq.Defect hR (σ r)
        conv_rhs => rw [← hπ r, ← hπ s, hπ r, hπ s]
        have h1 := hq.defect_mul hR (σ r) (σ s)
        rw [hπ, hπ] at h1
        rw [← h1]
        refine hdef ?_
        rw [map_mul]
        exact (hσ _).trans ((map_mul e r s).trans (congrArg₂ _ (hσ r) (hσ s)).symm)
  have hδz (t : T) : δ₀ (z t) = 0 := by
    change hq.Defect hR (σ (z t)) = 0
    have h1 : A.red (σ (z t)) = A.red (q.b t) := by
      have h2 : e (z t) = A.red (q.b t) := by
        obtain ⟨r, hr⟩ := e.surjective (A.red (q.b t))
        have h3 : z t ^ p = r ^ p := by
          apply e.injective
          rw [map_pow, map_pow, ← he, q.g_z, hr]
        rw [pow_injective hR h3, hr]
      exact (hσ _).trans h2
    rw [hdef h1, hq.defect_b hR]
  have hδk (a : k) : δ₀ (algebraMap k R a) = 0 := by
    induction a using MvPolynomial.induction_on with
    | C c =>
      have h1 : algebraMap k R (MvPolynomial.C c) = ((c.val : ℕ) : R) := by
        have h2 : (MvPolynomial.C c : k) = algebraMap (ZMod p) k c := rfl
        rw [h2, ← IsScalarTower.algebraMap_apply (ZMod p) k R,
          ← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_zmod_val]
      rw [h1]
      exact δ₀.map_natCast _
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a t ha => rw [map_mul, Derivation.leibniz, ha, hz, hδz, smul_zero, smul_zero, add_zero]
  let δl : R →ₗ[k] Ω[R⁄ZMod p] :=
    { toFun := δ₀
      map_add' := map_add δ₀
      map_smul' := fun a r => by
        rw [Algebra.smul_def, Derivation.leibniz, hδk, smul_zero, add_zero, algebraMap_smul]
        rfl }
  let δ : Derivation k R Ω[R⁄ZMod p] := Derivation.mk' δl δ₀.leibniz
  have hsub : Subsingleton Ω[R⁄k] := inferInstance
  have hδ0 (r : R) : δ r = 0 := by
    have h1 := δ.liftKaehlerDifferential_comp_D r
    rw [← h1, Subsingleton.elim (KaehlerDifferential.D k R r) 0, map_zero]
  obtain ⟨r, hr⟩ := e.surjective (A.red x)
  have h1 : A.red x = A.red (σ r) := hr.symm.trans (hσ r).symm
  rw [hdef h1]
  exact hδ0 r

end Etale

section Adjoin

variable {S : Type} [Fintype S] [DecidableEq S] {z : S → R} {z' : Option S → R} {A : FrobRing p}
  {q : Pt z A} (hq : q.IsUniversal) (hz' : ∀ s, z' (some s) = z s) (w : A)
  {q' : Pt z' (A.adjoin (A.φ w))} (hq' : q'.IsUniversal)
  (hg : ∀ r, q'.g r = (Hom.bar (A := A) (B := A.adjoin (A.φ w))
    ⟨adjoinOf A (A.φ w), adjoinOf_φ A (A.φ w)⟩) (q.g r))
  (hb : ∀ s, q'.b (some s) = adjoinOf A (A.φ w) (q.b s))
  (hbn : q'.b none = adjoinRoot A (A.φ w))

include hz' hg hb

omit [Fintype S] [DecidableEq S] in
private theorem wlift_adjoinOf (a : A) : hq'.wlift hR (adjoinOf A (A.φ w) a) = hq.wlift hR a := by
  have h : (hq'.wlift hR).comp ⟨adjoinOf A (A.φ w), adjoinOf_φ A (A.φ w)⟩ = hq.wlift hR := by
    refine hq.hom_ext (fun r => ?_) fun s => ?_
    · rw [Hom.bar_comp]
      have h1 : Hom.bar ⟨adjoinOf A (A.φ w), adjoinOf_φ A (A.φ w)⟩ (q.g r) = q'.g r := (hg r).symm
      rw [h1, wlift, wlift, hq'.lift_g, hq.lift_g]
      rfl
    · rw [Hom.comp_apply]
      have h1 : (⟨adjoinOf A (A.φ w), adjoinOf_φ A (A.φ w)⟩ : Hom A _) (q.b s) = q'.b (some s) :=
        (hb s).symm
      rw [h1, wlift_b, wlift_b, hz']
  exact DFunLike.congr_fun h a

omit [Fintype S] [DecidableEq S] in
/-- For compatible universal points on a family in a reduced `F_p`-algebra and its one-coordinate
extension over `A.adjoin (A.φ w)`, the new projection restricts to the original one. -/
theorem proj_adjoinOf (a : A) : hq'.proj hR (adjoinOf A (A.φ w) a) = hq.proj hR a := by
  rw [proj_apply, proj_apply, hq.wlift_adjoinOf hR hz' w hq' hg hb]

private theorem defect_adjoinOf (a : A) :
    hq'.Defect hR (adjoinOf A (A.φ w) a) = hq.Defect hR a := by
  rw [Defect, Defect, hq.proj_adjoinOf hR hz' w hq' hg hb, part, part, Fintype.sum_option,
    hq.D_adjoinOf_none (A.φ w) hq' hg hb, map_zero, zero_smul, zero_add]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [hq.D_adjoinOf_some (A.φ w) hq' hg hb, hq.proj_adjoinOf hR hz' w hq' hg hb, hz']

private theorem partD_adjoinOf (n : ℕ) (a : A) :
    hq'.partD hR n (adjoinOf A (A.φ w) a) = hq.partD hR n a := by
  rw [partD, partD, Fintype.sum_option, hq.D_adjoinOf_none (A.φ w) hq' hg hb, map_zero,
    zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero, zero_smul, zero_add]
  refine sum_congr rfl fun s _ => ?_
  rw [hq.D_adjoinOf_some (A.φ w) hq' hg hb, hq.proj_adjoinOf hR hz' w hq' hg hb, hz']

include hbn

/-- **Adjoining a root.** For a universal point of a finite family over a reduced `F_p`-algebra with
vanishing defect, let `e` be a root map for `q.g` and `w` a lift of `e (z' none)`. The defect also
vanishes for a compatible extended universal point over `A.adjoin (A.φ w)` with new root
`adjoinRoot A (A.φ w)`. -/
theorem defect_adjoin (e : R →+* Bar p A) (he : ∀ r, e r ^ p = q.g r)
    (hw : A.red w = e (z' none)) (h : ∀ x, hq.Defect hR x = 0) (x : A.adjoin (A.φ w)) :
    hq'.Defect hR x = 0 := by
  let A' := A.adjoin (A.φ w)
  let ι : A →ₐ[ℤ_[p]] A' := adjoinOf A (A.φ w)
  let e' : R →+* Bar p A' := (Hom.bar (A := A) (B := A')
    ⟨ι, adjoinOf_φ A (A.φ w)⟩).comp e
  have he' (r : R) : e' r ^ p = q'.g r := by
    rw [hg, ← he, map_pow]
    rfl
  have hιφ (a : A) : A'.φ (ι a) = ι (A.φ a) := adjoinOf_φ A (A.φ w) a
  let u : A' := ι w - q'.b none
  let v : A' := preOf A (A.φ w) (var (cls A (A.φ w)) (MvPolynomial.X 1))
  let ν : Poly p →+* A' := (preOf A (A.φ w)).toRingHom.comp (var (cls A (A.φ w)))
  have hν0 : ν (MvPolynomial.X 0) = q'.b none := hbn.symm
  have hνw (n : ℕ) : ν (wittPolynomial p ℤ_[p] (n + 1)) = A'.φ^[n] (ι (A.φ w)) := by
    have h1 : ν (wittPolynomial p ℤ_[p] (n + 1)) =
        ι (cls A (A.φ w) (wittPolynomial p ℤ_[p] n)) := by
      rw [← psi_witt]
      change preOf A (A.φ w) (var _ (psi p _)) = _
      rw [var_psi]
      rfl
    have h2 : cls A (A.φ w) (wittPolynomial p ℤ_[p] n) = A.φ^[n] (A.φ w) :=
      coordHom_witt p A.φ A.φ_sub_pow _ n
    rw [h1, h2]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hιφ]
      have h3 : ν (wittPolynomial p ℤ_[p] (n + 1)) =
          ι (cls A (A.φ w) (wittPolynomial p ℤ_[p] n)) := by
        rw [← psi_witt]
        change preOf A (A.φ w) (var _ (psi p _)) = _
        rw [var_psi]
        rfl
      exact congrArg A'.φ (ih h3 (coordHom_witt p A.φ A.φ_sub_pow _ n))
  have hφb (n : ℕ) : A'.φ^[n] (q'.b none) = q'.b none ^ p ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, q'.φ_b, ← pow_mul, ← pow_succ']
  have hφsub (n : ℕ) (a b : A') : A'.φ^[n] (a - b) = A'.φ^[n] a - A'.φ^[n] b :=
    iterate_map_sub A'.φ n a b
  have hφp (n : ℕ) (a : A') : A'.φ^[n] ((p : A') * a) = p * A'.φ^[n] a := by
    rw [iterate_map_mul]
    congr 1
    exact Function.iterate_fixed (map_natCast A'.φ p) n
  -- the ghost components of the variables of positive index
  have hνrename (n : ℕ) :
      (p : A') * ν (MvPolynomial.rename Nat.succ (wittPolynomial p ℤ_[p] n)) =
        A'.φ^[n] (A'.φ u) := by
    have h1 := hνw n
    rw [witt_rename, map_add, map_pow, map_mul, hν0] at h1
    have h2 : ν (MvPolynomial.C (p : ℤ_[p])) = (p : A') := by
      have h3 : (MvPolynomial.C (p : ℤ_[p]) : Poly p) = (p : Poly p) := map_natCast MvPolynomial.C p
      rw [h3, map_natCast]
    rw [h2] at h1
    rw [map_sub, hφsub, q'.φ_b, hιφ, ← h1]
    have h3 : A'.φ^[n] (q'.b none ^ p) = q'.b none ^ p ^ (n + 1) := by
      rw [iterate_map_pow, hφb, ← pow_mul, ← pow_succ]
    rw [h3]
    ring
  have hpv : (p : A') * v = A'.φ u := by
    have h1 := hνrename 0
    rw [wittPolynomial_zero, MvPolynomial.rename_X] at h1
    exact h1
  have hcoord (n : ℕ) : (A'.witt v).coeff n = ν (MvPolynomial.X (n + 1)) := by
    have h1 : A'.witt v = WittVector.mk p fun n => ν (MvPolynomial.X (n + 1)) := by
      refine ghost_ext A' fun n => ?_
      change WittVector.ghostComponent n (WittVector.mk p (coord p A'.φ v)) = _
      rw [ghost_coord]
      apply (isLeftRegular_of_non_zero_divisor (p : A') A'.torsionFree)
      dsimp only
      rw [← hφp, hpv, ← hνrename]
      congr 1
      rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow,
        wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, map_mul, map_pow (MvPolynomial.rename Nat.succ), MvPolynomial.rename_X,
        MvPolynomial.rename_C, map_pow ν, map_pow (MvPolynomial.aeval _), MvPolynomial.aeval_X]
      congr 1
      have h3 : (MvPolynomial.C ((p : ℤ_[p]) ^ i) : Poly p) = (p : Poly p) ^ i := by
        rw [map_pow]
        exact congrArg (· ^ i) (map_natCast MvPolynomial.C p)
      rw [h3, map_pow, map_natCast]
      simp
    rw [h1, WittVector.coeff_mk]
  -- the element `u` has the expected divided derivatives
  have hu0 : hq'.proj hR u = 0 := by
    have h1 : hq'.proj hR (ι w) = z' none := by
      rw [hq.proj_adjoinOf hR hz' w hq' hg hb]
      exact hq.proj_of_root hR e he hw
    rw [map_sub, h1, hq'.proj_b hR, sub_self]
  let W : A' →+* WittVector p R := (hq'.wlift hR).toAlg.toRingHom
  have hu (n : ℕ) : wittD (ZMod p) R n (W u) = hq'.partD hR n u := by
    have h1 : W u = W (ι w) - WittVector.teichmuller p (z' none) := by
      rw [map_sub]
      congr 1
      exact hq'.wlift_b hR none
    have h2 : wittD (ZMod p) R n (W (ι w)) = hq'.partD hR n (ι w) := by
      rw [hq.partD_adjoinOf hR hz' w hq' hg hb, ← hq.wittD_of_defect hR e he h]
      exact congrArg (wittD (ZMod p) R n) (hq.wlift_adjoinOf hR hz' w hq' hg hb w)
    rw [h1, wittD_sub, wittD_teichmuller, h2]
    have h3 : z' none ^ (p ^ n - 1) • KaehlerDifferential.D (ZMod p) R (z' none) =
        hq'.partD hR n (q'.b none) := by
      rw [partD, sum_eq_single_of_mem none (mem_univ _) fun s _ hs => by
        rw [D_b, Pi.single_eq_of_ne hs, map_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero,
          zero_smul], D_b, Pi.single_eq_same, map_one, one_pow, mul_one]
    rw [h3, partD, partD, partD, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    have h4 : hq'.D u s = hq'.D (ι w) s - hq'.D (q'.b none) s := by
      rw [eq_sub_iff_add_eq, ← D_add, sub_add_cancel]
    rw [h4, map_sub, ← sub_smul, ← mul_sub]
    congr 2
    rcases subsingleton_or_charP (p := p) R with h5 | h5
    · exact Subsingleton.elim _ _
    · exact (sub_pow_char_pow (hq'.proj hR (hq'.D (ι w) s))
        (hq'.proj hR (hq'.D (q'.b none) s)) n).symm
  -- hence so does `v`
  have hvV : W u = WittVector.verschiebung (W v) := by
    have h1 : (p : WittVector p R) * W v = WittVector.frobenius (W u) := by
      have h2 : WittVector.frobenius (W u) = W (A'.φ u) := (hq'.wlift hR).comm u
      rw [h2, ← hpv, map_mul, map_natCast]
    refine WittVector.ext fun n => ?_
    cases n with
    | zero =>
      rw [WittVector.verschiebung_coeff_zero]
      exact hu0
    | succ n =>
      rw [WittVector.verschiebung_coeff_succ]
      have h3 := congrArg (fun w : WittVector p R => w.coeff (n + 1)) h1
      have h4 := p_pow_mul_coeff_add (W v) n 1
      rw [pow_one, pow_one] at h4
      exact pow_injective hR ((h4.symm.trans (h3.trans (frobenius_coeff _ _))).symm)
  have hv (n : ℕ) : wittD (ZMod p) R n (W v) = hq'.partD hR n v := by
    rw [← wittD_verschiebung, ← hvV, hu, partD, partD]
    refine sum_congr rfl fun s _ => ?_
    have h1 : hq'.D v s = q'.b s ^ (p - 1) * A'.φ (hq'.D u s) := by
      apply (isLeftRegular_of_non_zero_divisor (p : A') A'.torsionFree)
      dsimp only
      rw [← D_natCast_mul, hpv, D_φ]
    rw [h1, map_mul, map_pow, proj_b, proj_φ, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_succ']
    congr 3
    have h2 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
    have h3 : 1 ≤ p := hp.out.one_le
    rw [Nat.sub_mul, one_mul, pow_succ']
    have h4 : p ^ n ≤ p * p ^ n := Nat.le_mul_of_pos_left _ hp.out.pos
    omega
  -- the defect vanishes on generators
  have hX (n : ℕ) : hq'.Defect hR (ν (MvPolynomial.X n)) = 0 := by
    cases n with
    | zero => rw [hν0, hq'.defect_b hR]
    | succ n => rw [← hcoord]; exact hq'.defect_of_wittD hR e' he' v hv n
  have hι0 (a : A) : hq'.Defect hR (ι a) = 0 := by
    rw [hq.defect_adjoinOf hR hz' w hq' hg hb, h]
  have hνt (t : Poly p) : hq'.Defect hR (ν t) = 0 := by
    induction t using MvPolynomial.induction_on with
    | C r =>
      have h1 : ν (MvPolynomial.C r) = ι (algebraMap ℤ_[p] A r) := by
        change preOf A (A.φ w) (var _ (MvPolynomial.C r)) = _
        rw [var_C _ (cls_C A _)]
        exact ((preOf A (A.φ w)).commutes r).trans (ι.commutes r).symm
      rw [h1, hι0]
    | add s t hs ht => rw [map_add, hq'.defect_add hR, hs, ht, add_zero]
    | mul_X t n ht => rw [map_mul, hq'.defect_mul hR, ht, hX, smul_zero, smul_zero, add_zero]
  have hpre (a : Pre A (A.φ w)) : hq'.Defect hR (preOf A (A.φ w) a) = 0 := by
    refine Ext.induction _ a (fun a t => ?_) fun a b ha hb => ?_
    · rw [map_mul, hq'.defect_mul hR]
      have h1 : hq'.Defect hR (preOf A (A.φ w) (var _ t)) = 0 := hνt t
      have h2 : hq'.Defect hR (preOf A (A.φ w) (algebraMap A (Pre A (A.φ w)) a)) = 0 := hι0 a
      rw [h1, h2, smul_zero, smul_zero, add_zero]
    · rw [map_add, hq'.defect_add hR, ha, hb, add_zero]
  obtain ⟨a, ha⟩ := exists_preOf A (A.φ w) x
  rw [hq'.defect_eq_of_dvd hR ha, hpre]

end Adjoin

end Pt.IsUniversal

end MathlibExt.CrystallineComparison.Internal

end
