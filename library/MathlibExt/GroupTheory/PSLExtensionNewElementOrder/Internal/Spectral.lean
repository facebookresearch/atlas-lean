/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Continue
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Forms
public import MathlibExt.NumberTheory.BangZsigmondy
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Eigenbases and primitive primes

Separate the eigenvalues using linear functionals normalized at a common vector. For a weight
silent at the characteristic `p` with exponents below the finite field size, the translated norm
identities for each element satisfying `Missing p` hold in the resulting eigenbasis
(`diagonal_silent`). For `q > 2` and `d ≥ 3`, `primitive` obtains a primitive prime divisor of
`q ^ d - 1` from `MetaMathlibExt.bangZsigmondy_exists_primitivePrimeDivisor`.
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Spectral

open Matrix Module Flags

variable {n d p k r : ℕ} {F E : Type} [Field F] [Field E]

/-- Eigenfunctionals with distinct eigenvalues, all normalized to one at a common vector, give an
explicit diagonalisation over an extension. -/
lemma diagonalize_explicit [Algebra F E] {V : Type} [AddCommGroup V] [Module F V]
    (b : Basis (Fin n) F V) (T : End F V) (v : V)
    (L : Fin n → V →ₗ[F] E) (w : Fin n → E) (hi : Function.Injective w)
    (hv : ∀ i, L i v = 1) (h : ∀ i u, L i (T u) = w i * L i u) :
    ∃ B : Matrix (Fin n) (Fin n) E, ∀ m : ℕ,
      Matrix.of (fun i j => L i (b j)) * (algebraMap F E).mapMatrix
        (LinearMap.toMatrix b b T) ^ m * B =
        diagonal w ^ m := by
  classical
  let φ := algebraMap F E
  let A := Matrix.of (fun (i j : Fin n) => L i (b j))
  let U := Matrix.of (fun (i j : Fin n) => φ (b.repr ((T ^ j.val) v) i))
  let M := φ.mapMatrix (LinearMap.toMatrix b b T)
  have hL (i) (x : V) : ∑ j, L i (b j) * φ (b.repr x j) = L i x := by
    have he := congrArg (L i) (b.sum_repr x)
    rw [_root_.map_sum] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro j _; rw [_root_.map_smul, Algebra.smul_def, mul_comm]
  have pow (i) (x : V) (m : ℕ) : L i ((T ^ m) x) = w i ^ m * L i x := by
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_apply_eq_comp,h,ih,pow_succ',mul_assoc]
  have hA (m : ℕ) : A * M^m = diagonal w ^ m * A := by
    ext i j
    unfold M
    rw [← _root_.map_pow, LinearMap.toMatrix_pow, Matrix.mul_apply, diagonal_pow,
      diagonal_mul, Pi.pow_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) ((hL i ((T^m) (b j))).trans (pow i (b j) m))
    intro l _
    change A i l * φ ((LinearMap.toMatrix b b (T ^ m)) l j) = _
    rw [LinearMap.toMatrix_apply]; rfl
  have hu : A * U = vandermonde w := by
    ext i j
    rw [Matrix.mul_apply,vandermonde_apply]
    exact (hL i _).trans (by rw [pow,hv,mul_one])
  have hinv := Matrix.mul_nonsing_inv (vandermonde w)
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hi))
  refine ⟨U * (vandermonde w)⁻¹, ?_⟩
  intro m
  change A * M ^ m * _ = _
  rw [hA,mul_assoc,← mul_assoc A,hu,hinv,mul_one]

/-- Diagonalisation from separating eigenfunctionals with a common normalisation. -/
lemma diagonalize [Algebra F E] {V : Type} [AddCommGroup V] [Module F V]
    (b : Basis (Fin n) F V) (T : End F V) (v : V)
    (L : Fin n → V →ₗ[F] E) (w : Fin n → E) (hi : Function.Injective w)
    (hv : ∀ i, L i v = 1) (h : ∀ i u, L i (T u) = w i * L i u) :
    ∃ A B : Matrix (Fin n) (Fin n) E, ∀ m : ℕ,
      A * (algebraMap F E).mapMatrix (LinearMap.toMatrix b b T) ^ m * B = diagonal w ^ m :=
  ⟨_,diagonalize_explicit b T v L w hi hv h⟩

/-- For a silent weight at the characteristic with exponents below the finite field size and an
element satisfying `Missing p`, the norm sums vanish over any extension with the given
diagonalisation of all powers. -/
lemma diagonal_silent [Finite F] [Fact p.Prime] [CharP F p] [Algebra F E]
    (hq : Nat.card F = p ^ k) {e : Fin n → ℕ} (he : ∀ i, e i < Nat.card F)
    (hs : Silent p F e) (x : SL(n, F)) (hm : Missing p (QuotientGroup.mk'
      (Subgroup.center SL(n, F)) x))
    (w : Fin n → E) (P Q : Matrix (Fin n) (Fin n) E)
    (hd : ∀ m : ℕ, P * (algebraMap F E).mapMatrix x.val ^ m * Q = diagonal w ^ m)
    (A B : Matrix (Fin n) (Fin n) E) :
    ∑ m ∈ Finset.range (orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) x)),
      weight e (A * diagonal w ^ m * B) = 0 := by
  let K := AlgebraicClosure E
  let ι := algebraMap E K
  let φ := ι.comp (algebraMap F E)
  let : CharP E p := charP_of_injective_algebraMap' F p
  let : CharP K p := charP_of_injective_algebraMap' E p
  apply ι.injective
  rw [_root_.map_sum,_root_.map_zero]
  have h := Jet.extend_silent hq φ he hs x hm (ι.mapMatrix (A*P)) (ι.mapMatrix (Q*B))
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  rw [← hd, ← Jet.weight_ext]
  simp only [_root_.map_mul, _root_.map_pow,mul_assoc]
  rfl

/-- Existence of primitive prime divisors for bases above two and exponents at least three. -/
lemma primitive {q d : ℕ} (hq : 2 < q) (hd : 3 ≤ d) :
    ∃ r : ℕ, r.Prime ∧ r ∣ q ^ d - 1 ∧ ∀ i, 0 < i → i < d → ¬ r ∣ q ^ i - 1 := by
  obtain ⟨r,hr,_,_,hrd,hm⟩ := MetaMathlibExt.bangZsigmondy_exists_primitivePrimeDivisor
    (a := q) (b := 1) (n := d) (by decide) (by omega) (Nat.coprime_one_right _) (by omega)
    (by unfold MetaMathlibExt.IsBangZsigmondyExceptional; omega)
  have hc (i : ℕ) : ((q : ℤ)^i - (↑(1:ℕ):ℤ)^i) = ((q^i-1 : ℕ) : ℤ) := by
    have hq' : 0 < q := by omega
    rw [Nat.cast_sub (show 1 ≤ q^i from pow_pos hq' i), Nat.cast_pow, Nat.cast_one, one_pow]
  dsimp only at hm hrd
  refine ⟨r,hr,?_,?_⟩
  · rw [hc] at hrd; exact_mod_cast hrd
  intro i hi hlt h
  apply hm i hi hlt
  rw [hc]; exact_mod_cast h

/-- For `q > 1` with prime divisor `p`, a primitive prime of degree greater than one is coprime to
`q` and does not divide `q - 1`. -/
lemma primitive_info {q : ℕ} (hq : 1 < q) (hd : 1 < d) (hr : r.Prime) (hp : p.Prime)
    (hpq : p ∣ q) (h : r ∣ q ^ d - 1) (hm : ∀ i, 0 < i → i < d → ¬ r ∣ q ^ i - 1) :
    ¬ r ∣ q - 1 ∧ r ≠ p ∧ ¬ p ∣ q - 1 ∧ q.Coprime r := by
  have hc : q.Coprime r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro hz
    have hq' := dvd_pow hz (show d ≠ 0 by omega)
    have h1 := Nat.dvd_sub hq' h
    have hu : 0 < q^d := pow_pos (by omega) _
    rw [show q^d - (q^d-1) = 1 by omega] at h1
    exact hr.not_dvd_one h1
  refine ⟨by simpa using hm 1 (by omega) hd, ?_, ?_, hc⟩
  · rintro rfl; exact hr.coprime_iff_not_dvd.mp hc.symm hpq
  intro h₁
  have hu := Nat.dvd_sub hpq h₁
  rw [show q - (q-1) = 1 by omega] at hu
  exact hp.not_dvd_one hu

/-- For a unit `z` of order `r` coprime to `q`, the powers `z ^ (q ^ i)` for `i < d` are distinct if
`r ∤ q ^ j - 1` for `0 < j < d`. -/
lemma powers_injective {q : ℕ} (z : Eˣ) (hz : orderOf z = r) (hc : q.Coprime r)
    (hm : ∀ i, 0 < i → i < d → ¬ r ∣ q ^ i - 1) :
    Set.InjOn (fun i : ℕ => z.val ^ (q ^ i)) (Set.Iio d) := by
  have hsep (i j : ℕ) (hij : i < j) (hj : j < d) (he : z.val ^ (q^i) = z.val ^ (q^j)) : False := by
    have he' : z ^ (q^i) = z ^ (q^j) := Units.ext (by simpa only [Units.val_pow_eq_pow_val])
    have ho : orderOf (z ^ (q ^ i)) = r :=
      (Nat.Coprime.orderOf_pow (by rw [hz]; exact hc.symm.pow_right _)).trans hz
    have hne : q ≠ 0 := by
      intro hq
      have : r = 1 := by simpa [hq] using hc
      exact hm (j-i) (by omega) (by omega) (this.symm ▸ one_dvd _)
    have hx : (z ^ (q^i)) ^ (q^(j-i)-1) = 1 := by
      apply mul_right_cancel (b := z ^ (q^i))
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (show 0 < q^(j-i) from
        pow_pos (Nat.pos_of_ne_zero hne) _),
        ← pow_mul, ← pow_add, Nat.add_sub_of_le hij.le, ← he']
    exact hm _ (by omega : 0 < j-i) (by omega) (ho ▸ orderOf_dvd_of_pow_eq_one hx)
  intro i hi j hj h
  rcases lt_trichotomy i j with hl | hl | hl
  · exact (hsep i j hl hj h).elim
  · exact hl
  exact (hsep j i hl hi h.symm).elim

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Spectral
