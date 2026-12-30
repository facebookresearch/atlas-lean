/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.PointCounts
public import MathlibExt.LinearAlgebra.Matrix.Charpoly.Newton
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.NumberTheory.AddCharacter.Trace
public import Mathlib.Algebra.MvPolynomial.Monad

public noncomputable section

/-!
# Virtual trace formulas for point counts over finite fields

Internal helpers for `MathlibExt.AlgebraicGeometry.ZetaFunction.Rationality`.

A virtual trace formula writes a sequence as a `p`-adic limit of differences of traces of powers
of finite matrices whose columns are divisible by growing powers of `p`, all but boundedly many at
each precision. Such a formula for a geometric rescaling of the point counts of a scheme forces the
Hankel determinants of its inverse zeta coefficients to vanish eventually. For a separated scheme
of finite type the formula reduces to affine polynomial systems, then to polynomial character sums
on tori, and these come from carry transfer matrices once a splitting function in one variable is
given.
-/

section Hankel

open Matrix Finset Filter

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Hankel

/- An exponentially bounded integer sequence has Hankel determinants bounded by a fixed
base to the square of the matrix size. -/
private theorem det_bound {b : ℕ → ℤ} {B : ℕ} (hB : 1 ≤ B) (hb : ∀ n, (b n).natAbs ≤ B ^ n)
    (k : ℕ) : (hankelFin k b).det.natAbs ≤ (2 * B ^ 2) ^ (k * k) := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), (B ^ (2 * k)) ^ k := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul, Int.natAbs_prod]
      calc
        _ ≤ ∏ _ : Fin k, B ^ (2 * k) := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [hankelFin_apply]
          exact (hb _).trans (Nat.pow_le_pow_right hB (by omega))
        _ = _ := by simp
    _ ≤ (2 ^ k) ^ k * (B ^ (2 * k)) ^ k := by
      rw [Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow k).trans
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = _ := by rw [mul_pow, pow_mul 2 k k, pow_mul B 2 k, pow_mul (B ^ 2) k k]

private def triangular (k : ℕ) (q : ℕ → ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if i.val ≤ j.val then q (j.val - i.val) else 0

private lemma det_triangular (k : ℕ) {q : ℕ → ℤ} (hq : q 0 = 1) :
    (triangular k q).det = 1 := by
  have hu : (triangular k q).IsUpperTriangular := by
    intro i j hij
    exact ite_eq_right (not_le.mpr (show j.val < i.val from hij))
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [triangular, hq]

private lemma entry (b q : ℕ → ℤ) {k : ℕ} (i j : Fin k) :
    (hankelFin k b * triangular k q) i j =
      ∑ t ∈ range (j.val + 1), q t * b (i.val + j.val - t) := by
  rw [Matrix.mul_apply]
  simp only [triangular, Matrix.of_apply, hankelFin_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => j.val - a.val) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_range.mpr (by omega)
  · intro a ha c hc h
    simp only [mem_filter] at ha hc
    exact Fin.ext (by omega)
  · intro t ht
    refine ⟨⟨j.val - t, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, Nat.sub_le ..⟩, ?_⟩
    simp only [mem_range] at ht
    dsimp
    omega
  · intro a ha
    have := (Finset.mem_filter.mp ha).2
    rw [show i.val + j.val - (j.val - a.val) = i.val + a.val by omega, mul_comm]

/- At cutoff `k`, convolution with the denominator `q` (degree at most `k/2`, constant
coefficient `1`) vanishes modulo `M` from degree `k/2` through degree `2*k-1`. -/
private def Approximation (b : ℕ → ℤ) (k : ℕ) (M : ℤ) : Prop :=
  ∃ q : ℕ → ℤ, q 0 = 1 ∧ (∀ t, k / 2 < t → q t = 0) ∧
    ∀ n, k / 2 ≤ n → n < 2 * k → M ∣ ∑ t ∈ range (n + 1), q t * b (n - t)

/- The modulus in a rational approximation divides at least half the columns of a unitriangular
transform of the principal Hankel matrix. -/
private theorem det_dvd {b : ℕ → ℤ} {k : ℕ} (hk : 0 < k) {M : ℤ}
    (h : Approximation b k M) : M ^ (k - k / 2) ∣ (hankelFin k b).det := by
  obtain ⟨q, hq, htrunc, hdiv⟩ := h
  let r : Fin k := ⟨k / 2, by omega⟩
  have hc (i j : Fin k) (hj : r ≤ j) : M ∣ (hankelFin k b * triangular k q) i j := by
    change k / 2 ≤ j.val at hj
    rw [entry]
    rw [Finset.sum_subset (s₂ := range (i.val + j.val + 1)) (Finset.range_mono (by omega))
      (fun t _ hnot => by rw [htrunc t (by rw [mem_range] at hnot; omega), zero_mul])]
    exact hdiv _ (by omega) (by omega)
  rw [← mul_one (hankelFin k b).det, ← det_triangular k hq, ← Matrix.det_mul, Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have he : M ^ (k - k / 2) = ∏ i : Fin k, if r ≤ i then M else 1 := by
    rw [← Finset.prod_filter, show Finset.univ.filter (fun i => r ≤ i) = Ici r by ext; simp,
      prod_const, Fin.card_Ici]
  rw [he]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  split_ifs with hi
  · exact hc _ _ hi
  · exact one_dvd _

/- Exponential archimedean growth and sufficiently accurate modular rational approximations
imply eventual vanishing of the principal Hankel determinants. -/
private theorem eventually_zero {b : ℕ → ℤ} (hb : ∃ B : ℕ, 1 ≤ B ∧ ∀ n, (b n).natAbs ≤ B ^ n)
    (ha : ∀ A : ℕ, ∀ᶠ k in atTop, ∃ M : ℕ, A ^ (2 * k) ≤ M ∧ Approximation b k M) :
    ∀ᶠ k in atTop, (hankelFin k b).det = 0 := by
  obtain ⟨B, hB, hb⟩ := hb
  let A := 2 * B ^ 2 + 1
  filter_upwards [ha A, eventually_gt_atTop 0] with k h hk
  obtain ⟨M, hm, hh⟩ := h
  by_contra hn
  have hd := Int.natAbs_dvd_natAbs.mpr (det_dvd hk hh)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
  have hsmall := (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd).trans (det_bound hB hb k)
  apply (Nat.pow_lt_pow_left (show 2 * B ^ 2 < A from Nat.lt_succ_self _)
    (Nat.mul_pos hk hk).ne').not_ge
  calc
    A ^ (k * k) ≤ A ^ (2 * k * (k - k / 2)) := by
      apply Nat.pow_le_pow_right (show A > 0 from Nat.succ_pos _)
      rw [mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left k (by omega)
    _ ≤ M ^ (k - k / 2) := by rw [pow_mul]; exact Nat.pow_le_pow_left hm _
    _ ≤ _ := hsmall

open PowerSeries

variable {p : ℕ} [Fact p.Prime]

/- A power series over the `p`-adic integers with infinite radius of convergence, expressed
by eventual divisibility of its coefficients by every linear slope of powers of `p`. -/
private def Fast (Q : PowerSeries ℤ_[p]) : Prop :=
  ∀ c : ℕ, ∀ᶠ n in atTop, (p : ℤ_[p]) ^ (c * n) ∣ coeff n Q

private lemma mod_eq_zero {Q : PowerSeries ℤ_[p]} (h : Fast Q) (A : ℕ) :
    ∀ᶠ k in atTop, ∀ n : ℕ, k / 2 ≤ n →
      PadicInt.toZModPow (A * (2 * k)) (coeff n Q) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (A * 6))
  filter_upwards [eventually_ge_atTop (2 * N + 2)] with k hk
  intro n hn
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  refine dvd_trans (pow_dvd_pow _ ?_) (hN n (by omega))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left A (by omega)

/- A quotient of two entire series over `ℤ_[p]` with denominator of constant coefficient
one has modular approximations at every exponential rate. -/
private theorem approximations {b : ℕ → ℤ} (Q : PowerSeries ℤ_[p]) (hq : coeff 0 Q = 1)
    (hQ : Fast Q) (hP : Fast (Q * mk fun n => (b n : ℤ_[p]))) :
    ∀ A : ℕ, ∀ᶠ k in atTop, ∃ M : ℕ, A ^ (2 * k) ≤ M ∧ Approximation b k M := by
  intro A
  filter_upwards [mod_eq_zero hQ A, mod_eq_zero hP A] with k hQk hPk
  let m := A * (2 * k)
  let ρ := PadicInt.toZModPow (p := p) m
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : NeZero (p ^ m) := ⟨(Nat.pow_pos (by omega : 0 < p)).ne'⟩
  let q : ℕ → ℤ := fun n => if n = 0 then 1 else (ρ (coeff n Q)).val
  have hq' (n : ℕ) : (q n : ZMod (p ^ m)) = ρ (coeff n Q) := by
    by_cases hn : n = 0
    · simp [q, hn, hq]
    · simp [q, hn]
  refine ⟨p ^ m, ?_, q, by simp [q], ?_, ?_⟩
  · unfold m
    rw [pow_mul p A (2 * k)]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)) _
  · intro t ht
    have he : ρ (coeff t Q) = 0 := hQk t ht.le
    simp [q, show t ≠ 0 by omega, he]
  · intro n hn _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h : ρ (coeff n (Q * mk fun j => (b j : ℤ_[p]))) = 0 := hPk n hn
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i l => coeff i Q * coeff l (mk fun j => (b j : ℤ_[p]))) n] at h
    simpa only [Int.cast_sum, Int.cast_mul, hq', map_sum, map_mul, map_intCast, coeff_mk] using h

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Hankel

end Hankel

section Fredholm

open Matrix Filter Topology PowerSeries

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Fredholm

variable {p : ℕ} {R : Type} [CommRing R]

/- A finite matrix over `R`, with prime parameter `p` for the column estimates. -/
private structure Block (p : ℕ) (R : Type) [CommRing R] where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  mat : Matrix I I R

attribute [instance] Block.finite Block.dec

/- For each power of `p`, only a bounded number of columns contain an entry not divisible
by this power. The bound must hold for the whole sequence of matrices. -/
private def Uniform (A : ℕ → Block p R) : Prop :=
  ∀ r : ℕ, ∃ b : ℕ, ∀ n, ∃ S : Finset (A n).I, S.card ≤ b ∧
    ∀ i j, j ∉ S → (p : R) ^ r ∣ (A n).mat i j

private lemma det_minor {I : Type*} [DecidableEq I] (A : Matrix I I R)
    (c : ℕ) (S : Finset I) (h : ∀ i j, j ∉ S → (p : R) ^ (2 * c) ∣ A i j)
    (s : Finset I) (hs : 2 * S.card ≤ s.card) :
    (p : R) ^ (c * s.card) ∣ (A.submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det := by
  let T := Finset.univ.filter (fun j : s => j.val ∉ S)
  have hT : s.card ≤ 2 * T.card := by
    have hbad : (Finset.univ.filter (fun j : s => j.val ∈ S)).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn (fun j => j.val)
      · exact fun j hj => (Finset.mem_filter.mp hj).2
      · exact Subtype.val_injective.injOn
    have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : s => j.val ∈ S)
    rw [Finset.card_univ, Fintype.card_coe] at he
    unfold T
    omega
  rw [Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  have hle : c * s.card ≤ 2 * c * T.card := by
    rw [mul_comm 2 c, mul_assoc]
    exact Nat.mul_le_mul_left c hT
  refine (pow_dvd_pow _ hle).trans ?_
  rw [pow_mul, ← Finset.prod_const, show T = Finset.univ.filter (fun j : s => j.val ∉ S) from rfl,
    Finset.prod_filter]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  split_ifs with hi
  · exact one_dvd _
  · exact h _ _ hi

/- Uniform column divisibility implies a bound of every fixed linear slope on the orders of
the characteristic coefficients, uniformly in the size of the matrix. -/
private theorem coeff_divisible {A : ℕ → Block p R} (h : Uniform A) (c : ℕ) :
    ∀ᶠ k in atTop, ∀ n, (p : R) ^ (c * k) ∣ (A n).mat.charpolyRev.coeff k := by
  obtain ⟨b, hb⟩ := h (2 * c)
  filter_upwards [eventually_ge_atTop (2 * b)] with k hk n
  obtain ⟨S, hs, hd⟩ := hb n
  have he : (A n).mat.charpolyRev =
      Matrix.det (1 + (Polynomial.X : Polynomial R) • (-(A n).mat).map Polynomial.C) := by
    simp only [Matrix.charpolyRev, sub_eq_add_neg]
    rw [Matrix.map_neg Polynomial.C (map_neg Polynomial.C), smul_neg]
  rw [he, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  refine Finset.dvd_sum fun s hmem => ?_
  rw [← (Finset.mem_powersetCard.mp hmem).2]
  exact det_minor _ c S (fun i j hj => by simpa using hd i j hj) s (by
    have := (Finset.mem_powersetCard.mp hmem).2
    omega)

/- The coefficients are divisible by powers of `p` of every linear slope. -/
private def Rapid (p : ℕ) (Q : PowerSeries R) : Prop :=
  ∀ c : ℕ, ∀ᶠ n in atTop, (p : R) ^ (c * n) ∣ coeff n Q

section Compact

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]

private lemma fast_limit {A : ℕ → Block p R} (h : Uniform A) (a : ℕ → R)
    (ha : ∀ i, Tendsto (fun n => (A n).mat.charpolyRev.coeff i) atTop (𝓝 (a i))) :
    Rapid p (mk a) := by
  intro c
  filter_upwards [coeff_divisible h c] with k hk
  rw [coeff_mk]
  have hc : IsClosed (Set.range (fun x : R => (p : R) ^ (c * k) * x)) :=
    (isCompact_range (continuous_const.mul continuous_id)).isClosed
  obtain ⟨x, hx⟩ := hc.mem_of_tendsto (ha k) (Eventually.of_forall fun n => by
    obtain ⟨y, hy⟩ := hk n
    exact ⟨y, hy.symm⟩)
  exact ⟨x, hx.symm⟩

private def Newton (P : PowerSeries R) (s : ℕ → R) : Prop :=
  coeff 0 P = 1 ∧ -derivative P = P * mk s

omit [CompactSpace R] in
private lemma newton_limit (A : ℕ → Block p R) (a t : ℕ → R)
    (ha : ∀ i, Tendsto (fun n => (A n).mat.charpolyRev.coeff i) atTop (𝓝 (a i)))
    (ht : ∀ i, Tendsto (fun n => ((A n).mat ^ (i + 1)).trace) atTop (𝓝 (t i))) :
    Newton (mk a) t := by
  constructor
  · rw [coeff_mk]
    exact tendsto_nhds_unique (ha 0) (by simp [Polynomial.coeff_zero_eq_eval_zero])
  · ext k : 1
    rw [map_neg, coeff_derivative, coeff_mk, coeff_mul]
    simp only [coeff_mk]
    have hl := ((ha (k + 1)).mul_const (k + 1 : R)).neg
    have hr : Tendsto (fun n => ∑ u ∈ Finset.antidiagonal k,
        (A n).mat.charpolyRev.coeff u.1 * ((A n).mat ^ (u.2 + 1)).trace)
        atTop (𝓝 (∑ u ∈ Finset.antidiagonal k, a u.1 * t u.2)) :=
      tendsto_finsetSum _ fun u _ => (ha u.1).mul (ht u.2)
    apply tendsto_nhds_unique hl
    exact hr.congr' (Eventually.of_forall fun n => by
      simp only [Matrix.coeff_charpolyRev_succ_mul_eq_neg_sum, neg_neg])

end Compact

private lemma Newton.unique [IsDomain R] [CharZero R] {P Q : PowerSeries R} {s : ℕ → R}
    (hP : Newton P s) (hQ : Newton Q s) : P = Q := by
  ext k : 1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => exact hP.1.trans hQ.1.symm
    | succ k =>
      have h : coeff k (P * mk s) = coeff k (Q * mk s) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun u hu => ?_
        have := Finset.mem_antidiagonal.mp hu
        rw [ih u.1 (by omega)]
      rw [← hP.2, ← hQ.2, map_neg, map_neg, neg_inj,
        coeff_derivative, coeff_derivative] at h
      exact mul_right_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero k) : (k : R) + 1 ≠ 0) h

private lemma Newton.mul {P Q : PowerSeries R} {s t : ℕ → R}
    (hP : Newton P s) (hQ : Newton Q t) : Newton (P * Q) (s + t) := by
  constructor
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, hP.1, hQ.1, one_mul]
  · have he : mk (s + t) = mk s + mk t := by ext; simp
    rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination Q * hP.2 + P * hQ.2

private lemma uniform_subseq {A : ℕ → Block p R} (h : Uniform A) (σ : ℕ → ℕ) :
    Uniform (A ∘ σ) := by
  intro r
  obtain ⟨b, hb⟩ := h r
  exact ⟨b, fun n => hb (σ n)⟩

/- Two sequences of finite matrices with uniform column divisibility and convergent differences
of traces of powers yield a quotient of entire series for the normalized solution of Newton's
recurrence with those trace differences. -/
private theorem quotient [IsDomain R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [CompactSpace R] [FirstCountableTopology R]
    {A B : ℕ → Block p R} (hA : Uniform A) (hB : Uniform B)
    (s : ℕ → R) (ht : ∀ i : ℕ, Tendsto
      (fun n => ((A n).mat ^ (i + 1)).trace - ((B n).mat ^ (i + 1)).trace) atTop (𝓝 (s i)))
    (Z : PowerSeries R) (hz : coeff 0 Z = 1) (he : -derivative Z = Z * mk s) :
    ∃ Q : PowerSeries R, coeff 0 Q = 1 ∧ Rapid p Q ∧ Rapid p (Q * Z) := by
  let data (M : Block p R) := (fun k : ℕ => M.mat.charpolyRev.coeff k,
    fun k : ℕ => (M.mat ^ (k + 1)).trace)
  obtain ⟨⟨⟨a, t⟩, ⟨b, u⟩⟩, σ, hσ, h⟩ :=
    CompactSpace.tendsto_subseq fun n => (data (A n), data (B n))
  have ha := tendsto_pi_nhds.mp h.fst_nhds.fst_nhds
  have hb := tendsto_pi_nhds.mp h.snd_nhds.fst_nhds
  have ht' := tendsto_pi_nhds.mp h.fst_nhds.snd_nhds
  have hu := tendsto_pi_nhds.mp h.snd_nhds.snd_nhds
  have h1 := newton_limit (A ∘ σ) a t ha ht'
  have h2 := newton_limit (B ∘ σ) b u hb hu
  have h3 : Newton Z s := ⟨hz, he⟩
  have htu : u + s = t := by
    funext i
    have heq : t i - u i = s i :=
      tendsto_nhds_unique ((ht' i).sub (hu i)) ((ht i).comp hσ.tendsto_atTop)
    exact (add_comm (u i) (s i)).trans (sub_eq_iff_eq_add.mp heq).symm
  have h4 := h2.mul h3
  rw [htu] at h4
  refine ⟨mk b, h2.1, fast_limit (uniform_subseq hB σ) b hb, ?_⟩
  rw [h4.unique h1]
  exact fast_limit (uniform_subseq hA σ) a ha

private def combine (a b : Block p R) : Block p R where
  I := a.I ⊕ b.I
  mat := Matrix.fromBlocks a.mat 0 0 b.mat

private lemma combine_trace (a b : Block p R) (m : ℕ) :
    ((combine a b).mat ^ m).trace = (a.mat ^ m).trace + (b.mat ^ m).trace := by
  change (Matrix.fromBlocks a.mat 0 0 b.mat ^ m).trace = _
  rw [Matrix.fromBlocks_diagonal_pow]
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma combine_uniform {A B : ℕ → Block p R} (ha : Uniform A) (hb : Uniform B) :
    Uniform (fun n => combine (A n) (B n)) := by
  intro r
  obtain ⟨a, ha⟩ := ha r
  obtain ⟨b, hb⟩ := hb r
  refine ⟨a + b, fun n => ?_⟩
  obtain ⟨S, hS, hs⟩ := ha n
  obtain ⟨T, hT, ht⟩ := hb n
  refine ⟨S.disjSum T, (Finset.card_disjSum S T).le.trans (Nat.add_le_add hS hT), ?_⟩
  change ∀ i j : (A n).I ⊕ (B n).I, j ∉ S.disjSum T →
    (p : R) ^ r ∣ Matrix.fromBlocks (A n).mat 0 0 (B n).mat i j
  rintro (i|i) (j|j) hj
  · exact hs i j (mt Finset.inl_mem_disjSum.mpr hj)
  · exact dvd_zero _
  · exact dvd_zero _
  · exact ht i j (mt Finset.inr_mem_disjSum.mpr hj)

private def scale (a : Block p R) (c : R) : Block p R where
  I := a.I
  mat := c • a.mat

private lemma scale_trace (a : Block p R) (c : R) (m : ℕ) :
    ((scale a c).mat ^ m).trace = c ^ m * (a.mat ^ m).trace := by
  change ((c • a.mat) ^ m).trace = _
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul]

private lemma scale_uniform {A : ℕ → Block p R} (ha : Uniform A) (c : R) :
    Uniform (fun n => scale (A n) c) := by
  intro r
  obtain ⟨a, ha⟩ := ha r
  refine ⟨a, fun n => ?_⟩
  obtain ⟨S, hS, hs⟩ := ha n
  exact ⟨S, hS, fun i j hj => dvd_mul_of_dvd_right (hs i j hj) c⟩

/-- `s m = lim (tr (Aₙ ^ m) - tr (Bₙ ^ m))` for `m > 0`, columns `Uniform`ly divisible by `p`. -/
def Virtual (p : ℕ) [TopologicalSpace R] (s : ℕ → R) : Prop :=
  ∃ A B : ℕ → Block p R, Uniform A ∧ Uniform B ∧ ∀ m : ℕ, 0 < m → Tendsto
    (fun n => ((A n).mat ^ m).trace - ((B n).mat ^ m).trace) atTop (𝓝 (s m))

section Operations
variable [TopologicalSpace R] [IsTopologicalRing R] {s t : ℕ → R}

private lemma Virtual.add (hs : Virtual p s) (ht : Virtual p t) : Virtual p (s + t) := by
  obtain ⟨A, B, ha, hb, hs⟩ := hs
  obtain ⟨C, D, hc, hd, ht⟩ := ht
  refine ⟨_, _, combine_uniform ha hc, combine_uniform hb hd, fun m hm => ?_⟩
  refine ((hs m hm).add (ht m hm)).congr' (Eventually.of_forall fun n => ?_)
  simp only [combine_trace]
  ring

private lemma Virtual.sub (hs : Virtual p s) (ht : Virtual p t) : Virtual p (s - t) := by
  obtain ⟨A, B, ha, hb, ht'⟩ := ht
  have hn : Virtual p (-t) := by
    refine ⟨B, A, hb, ha, fun m hm => ?_⟩
    simpa [neg_sub] using (ht' m hm).neg
  simpa only [sub_eq_add_neg] using hs.add hn

private lemma Virtual.mul_pow (hs : Virtual p s) (c : R) : Virtual p (fun m => c ^ m * s m) := by
  obtain ⟨A, B, ha, hb, hs⟩ := hs
  refine ⟨_, _, scale_uniform ha c, scale_uniform hb c, fun m hm => ?_⟩
  simpa only [scale_trace, mul_sub] using (hs m hm).const_mul (c ^ m)

private lemma Virtual.mul_torus (hs : Virtual p s) (q : R) (r : ℕ) :
    Virtual p (fun m => (q ^ m - 1) ^ r * s m) := by
  induction r with
  | zero => simpa using hs
  | succ r ih =>
    convert (ih.mul_pow q).sub ih using 1
    funext m
    rw [Pi.sub_apply]
    ring

end Operations

private lemma ld_scaled (b : ℕ → ℤ) (s : ℕ → ℕ) (c : ℕ)
    (he : let Z : PowerSeries R := mk fun n => (b n : R)
          coeff 0 Z = 1 ∧ -derivative Z = Z * mk (fun i => (s (i + 1) : R))) :
    let Z : PowerSeries R := mk fun n => (((c : ℤ) ^ n * b n : ℤ) : R)
    coeff 0 Z = 1 ∧ -derivative Z = Z * mk (fun i => (c : R) ^ (i + 1) * s (i + 1)) := by
  constructor
  · simpa only [coeff_mk, pow_zero, one_mul] using he.1
  · ext n : 1
    have h := congrArg (coeff n) he.2
    simp only [map_neg, coeff_derivative, coeff_mk, coeff_mul] at h
    simp only [map_neg, coeff_derivative, coeff_mk, coeff_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
    rw [mul_assoc, ← mul_neg, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hpow : (c : R) ^ (n + 1) = (c : R) ^ u.1 * (c : R) ^ (u.2 + 1) := by
      rw [← pow_add, ← add_assoc, Finset.mem_antidiagonal.mp hu]
    rw [hpow]
    ring

private lemma unscale {b : ℕ → ℤ} {c : ℕ} (hc : 0 < c) (k : ℕ)
    (h : (hankelFin k (fun n => (c : ℤ) ^ n * b n)).det = 0) : (hankelFin k b).det = 0 := by
  let v : Fin k → ℤ := fun i => (c : ℤ) ^ i.val
  have he : hankelFin k (fun n => (c : ℤ) ^ n * b n) =
      Matrix.of (fun i j => v i * (Matrix.of (fun l m => v m * hankelFin k b l m)) i j) := by
    ext i j
    simp [hankelFin_apply, v, pow_add, mul_assoc]
  have hv : ∏ i, v i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (Int.natCast_ne_zero.mpr hc.ne')
  rw [he, Matrix.det_mul_column, Matrix.det_mul_row, mul_eq_zero, mul_eq_zero] at h
  exact (h.resolve_left hv).resolve_left hv

variable [Fact p.Prime] [Algebra ℤ_[p] R]

private def project (L : R →ₗ[ℤ_[p]] ℤ_[p]) (Q : PowerSeries R) : PowerSeries ℤ_[p] :=
  mk fun n => L (coeff n Q)

private lemma project_fast (L : R →ₗ[ℤ_[p]] ℤ_[p]) {Q : PowerSeries R} (h : Rapid p Q) :
    Hankel.Fast (project L Q) := by
  intro c
  filter_upwards [h c] with n hn
  obtain ⟨z, hz⟩ := hn
  rw [project, coeff_mk, hz]
  refine ⟨L z, ?_⟩
  have he : (p : R) ^ (c * n) * z = ((p : ℤ_[p]) ^ (c * n)) • z := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [he, map_smul, smul_eq_mul]

private lemma project_mul (L : R →ₗ[ℤ_[p]] ℤ_[p]) (Q : PowerSeries R) (a : ℕ → ℤ) :
    project L (Q * mk fun n => (a n : R)) = project L Q * mk fun n => (a n : ℤ_[p]) := by
  ext k : 1
  simp only [project, coeff_mk, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_comm, mul_comm _ (a u.2 : ℤ_[p]), ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

/-- Bounded normalised `b` with Newton sums `s`, `cᵐ sₘ` virtual: eventually `det H_k b = 0`. -/
theorem scaled [IsDomain R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [CompactSpace R] [FirstCountableTopology R]
    (L : R →ₗ[ℤ_[p]] ℤ_[p]) (hL : L 1 = 1)
    {b : ℕ → ℤ} (hb : ∃ D : ℕ, 1 ≤ D ∧ ∀ n, (b n).natAbs ≤ D ^ n)
    (s : ℕ → ℕ) (he : let Z : PowerSeries R := mk fun n => (b n : R)
      coeff 0 Z = 1 ∧ -derivative Z = Z * mk (fun i => (s (i + 1) : R)))
    {c : ℕ} (hc : 0 < c) (ht : Virtual p (fun m => (c : R) ^ m * (s m : R))) :
    ∀ᶠ k in atTop, (hankelFin k b).det = 0 := by
  obtain ⟨A, B, hA, hB, ht⟩ := ht
  obtain ⟨D, hD, hDb⟩ := hb
  let a := fun n => (c : ℤ) ^ n * b n
  have hg : ∃ L : ℕ, 1 ≤ L ∧ ∀ n, (a n).natAbs ≤ L ^ n := by
    refine ⟨c * D, Nat.mul_pos hc hD, fun n => ?_⟩
    rw [show a n = _ from rfl, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_pow]
    exact Nat.mul_le_mul_left _ (hDb n)
  obtain ⟨hz, hd⟩ := ld_scaled b s c he
  obtain ⟨Q, hq, hQ, hP⟩ := quotient hA hB _ (fun i => ht (i + 1) (Nat.succ_pos _)) _ hz hd
  have h0 : coeff 0 (project L Q) = 1 := by rw [project, coeff_mk, hq, hL]
  have hprod := project_fast L hP
  rw [project_mul] at hprod
  exact (Hankel.eventually_zero hg
    (Hankel.approximations _ h0 (project_fast L hQ) hprod)).mono fun k => unscale hc k

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Fredholm

end Fredholm

section Affine

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal

universe u
variable {F : Type u} [Field F] [Finite F] {p : ℕ}
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The sequence `c ^ m * s m` is a virtual trace for some positive integer `c`. -/
@[expose] def Scaled (p : ℕ) (s : ℕ → R) : Prop :=
  ∃ c : ℕ, 0 < c ∧ Fredholm.Virtual p (fun m => (c : R) ^ m * s m)

namespace Scaled

variable {s t : ℕ → R}

omit [IsTopologicalRing R] in
private lemma congr (hs : Scaled p s) (h : ∀ m, 0 < m → s m = t m) : Scaled p t := by
  obtain ⟨c, hc, A, B, ha, hb, ht⟩ := hs
  refine ⟨c, hc, A, B, ha, hb, fun m hm => ?_⟩
  simpa only [h m hm] using ht m hm

private lemma common (hs : Scaled p s) (ht : Scaled p t) :
    ∃ c : ℕ, 0 < c ∧ Fredholm.Virtual p (fun m => (c : R) ^ m * s m) ∧
      Fredholm.Virtual p (fun m => (c : R) ^ m * t m) := by
  obtain ⟨a, ha, hA⟩ := hs
  obtain ⟨b, hb, hB⟩ := ht
  refine ⟨a * b, Nat.mul_pos ha hb, ?_, ?_⟩
  · simpa only [Nat.cast_mul, mul_pow, mul_assoc, mul_left_comm] using hA.mul_pow b
  · simpa only [Nat.cast_mul, mul_pow, mul_assoc] using hB.mul_pow a

private lemma add (hs : Scaled p s) (ht : Scaled p t) : Scaled p (s + t) := by
  obtain ⟨c, hc, h₁, h₂⟩ := common hs ht
  exact ⟨c, hc, by simpa only [Pi.add_def, mul_add] using h₁.add h₂⟩

private lemma sub (hs : Scaled p s) (ht : Scaled p t) : Scaled p (s - t) := by
  obtain ⟨c, hc, h₁, h₂⟩ := common hs ht
  exact ⟨c, hc, by simpa only [Pi.sub_def, mul_sub] using h₁.sub h₂⟩

end Scaled

/-- The common zeros in `E` of a finite family of polynomials over `F`. -/
def Solutions {n : ℕ} (S : Finset (MvPolynomial (Fin n) F)) (E : Type u) [Field E] [Algebra F E] :=
  {v : Fin n → E // ∀ f ∈ S, MvPolynomial.aeval v f = 0}

omit [Finite F] in
private theorem solution_count (A : Type u) [CommRing A] [Algebra F A] [Algebra.FiniteType F A] :
    ∃ n, ∃ S : Finset (MvPolynomial (Fin n) F), ∀ E : Type u, ∀ [Field E] [Algebra F E],
      Nat.card (A →ₐ[F] E) = Nat.card (Solutions S E) := by
  classical
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType F A)
  obtain ⟨S, hS⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker f.toRingHom)
  change Ideal.span (S : Set (MvPolynomial (Fin n) F)) = RingHom.ker f.toRingHom at hS
  refine ⟨n, S, fun E _ _ => ?_⟩
  let v (a : A →ₐ[F] E) := fun i => a (f (MvPolynomial.X i))
  have hv (a : A →ₐ[F] E) : MvPolynomial.aeval (v a) = a.comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  let j : (A →ₐ[F] E) → Solutions S E := fun a => ⟨v a, by
    intro g hg
    have hg' : g ∈ RingHom.ker f.toRingHom := by rw [← hS]; exact Ideal.subset_span hg
    have he : f g = 0 := hg'
    rw [hv, AlgHom.comp_apply, he, map_zero]⟩
  refine Nat.card_congr (Equiv.ofBijective j ⟨?_, ?_⟩)
  · intro a b he
    have h : a.comp f = b.comp f := by rw [← hv, ← hv, show v a = v b from congrArg Subtype.val he]
    ext x
    obtain ⟨g, rfl⟩ := hf x
    exact DFunLike.congr_fun h g
  · rintro ⟨x, hx⟩
    let g := MvPolynomial.aeval (R := F) x
    have h : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom := by
      rw [← hS, Ideal.span_le]
      exact fun a ha => hx a ha
    refine ⟨f.liftOfSurjective hf g h, Subtype.ext (funext fun i => ?_)⟩
    have e := DFunLike.congr_fun (AlgHom.liftOfSurjective_comp f hf g h) (MvPolynomial.X i)
    exact e.trans (MvPolynomial.aeval_X x i)

namespace Tower

variable (L : Tower F) (X : Over (Spec (.of F)))

private abbrev pts (m : ℕ) := Over.mk (Spec.algebraMap F (L.E m)) ⟶ X

private def members (m : ℕ) (U : X.left.Opens) : Set (pts L X m) :=
  {x | x.left (IsLocalRing.closedPoint (L.E m)) ∈ U}

private def counts (R : Type) [CommRing R] (U : X.left.Opens) : ℕ → R :=
  fun m => (members L X m U).ncard

private def sections (m : ℕ) (U : X.left.Opens) :=
  {g : Spec (.of (L.E m)) ⟶ (U : Scheme) // g ≫ U.ι ≫ X.hom = Spec.algebraMap F (L.E m)}

omit [Finite F] in
private lemma ncard_members (m : ℕ) (U : X.left.Opens) :
    (members L X m U).ncard = Nat.card (sections L X m U) := by
  let j : sections L X m U → members L X m U := fun g =>
    ⟨Over.homMk (g.val ≫ U.ι) (by rw [Category.assoc]; exact g.property), by
      change (g.val ≫ U.ι) (IsLocalRing.closedPoint (L.E m)) ∈ U
      exact (g.val (IsLocalRing.closedPoint (L.E m))).property⟩
  rw [← Nat.card_coe_set_eq, eq_comm]
  refine Nat.card_congr (Equiv.ofBijective j ⟨?_, ?_⟩)
  · intro g g' h
    exact Subtype.ext ((cancel_mono U.ι).mp (congrArg (fun a => a.val.left) h))
  · rintro ⟨g, h⟩
    have hr : Set.range g.left ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      have he := Subsingleton.elim (α := PrimeSpectrum (L.E m)) z (IsLocalRing.closedPoint (L.E m))
      exact (congrArg g.left he).symm ▸ h
    let l := IsOpenImmersion.lift U.ι g.left hr
    have hl : l ≫ U.ι = g.left := IsOpenImmersion.lift_fac ..
    refine ⟨⟨l, by rw [← Category.assoc, hl, Over.w]; rfl⟩, Subtype.ext ?_⟩
    exact (Over.forget _).map_injective hl

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left]

omit [TopologicalSpace R] [IsTopologicalRing R] in
private lemma union_counts (U V : X.left.Opens) :
    counts L X R (U ⊔ V) = counts L X R U + counts L X R V - counts L X R (U ⊓ V) := by
  funext m
  have : Finite (L.E m) := Module.finite_of_finite F
  have : Finite (pts L X m) := Points.finite_points (L.E m) X
  have h := Set.ncard_union_add_ncard_inter (members L X m U) (members L X m V)
  apply eq_sub_of_add_eq
  have he := congrArg (Nat.cast : ℕ → R) h
  simp only [Nat.cast_add] at he
  exact he

omit [Finite F] [CompactSpace X.left] in
private theorem affine_count (U : X.left.Opens) (hU : IsAffineOpen U) :
    ∃ n, ∃ S : Finset (MvPolynomial (Fin n) F), ∀ m,
      (members L X m U).ncard = Nat.card (Solutions S (L.E m)) := by
  have : IsAffine (U : Scheme) := hU
  let A := Γ((U : Scheme), ⊤)
  let g := (U : Scheme).isoSpec.inv ≫ U.ι ≫ X.hom
  let φ := Spec.preimage g
  let : Algebra F A := φ.hom.toAlgebra
  have he : Spec.algebraMap F A = g := Spec.map_preimage _
  have ht : LocallyOfFiniteType (Spec.map φ) := by rw [Spec.map_preimage]; unfold g; infer_instance
  have : Algebra.FiniteType F A := (show RingHom.FiniteType φ.hom from
    HasRingHomProperty.Spec_iff.mp ht)
  obtain ⟨n, S, hS⟩ := solution_count (F := F) A
  refine ⟨n, S, fun m => ?_⟩
  rw [ncard_members, ← hS (L.E m)]
  apply Nat.card_congr
  refine Equiv.trans ?_ (Spec.homEquivAlgHom (R := F) (A := A) (B := L.E m))
  let e := (U : Scheme).isoSpec
  exact (Iso.homCongr (Iso.refl _) e).subtypeEquiv (fun f => by
    change (f ≫ U.ι ≫ X.hom = _) ↔ (𝟙 _ ≫ f ≫ e.hom) ≫ Spec.algebraMap F A = _
    rw [he, Category.id_comp]
    simp only [g, e, Category.assoc, Iso.hom_inv_id_assoc])

/-- If all polynomial solution counts are `Scaled`, so are the point counts of a separated `X`. -/
theorem scaled_counts [IsSeparated X.hom]
    (h : ∀ n, ∀ S : Finset (MvPolynomial (Fin n) F),
      Scaled p (fun m => (Nat.card (Solutions S (L.E m)) : R))) :
    Scaled p (fun m => (Points.sequence X m : R)) := by
  have : IsSeparated (terminal.from X.left) := by
    rw [← terminal.comp_from X.hom]
    infer_instance
  have hAffine (U : X.left.Opens) (hU : IsAffineOpen U) : Scaled p (counts L X R U) := by
    obtain ⟨n, S, hS⟩ := affine_count L X U hU
    refine (h n S).congr fun m _ => ?_
    exact congrArg (Nat.cast : ℕ → R) (hS m).symm
  let P := fun U : X.left.Opens => Scaled p (counts L X R U) ∧
    ∀ V : X.left.Opens, IsAffineOpen V → Scaled p (counts L X R (U ⊓ V))
  have hall : P ⊤ := by
    apply compact_open_induction_on (P := P) ⊤ isCompact_univ
    · exact ⟨hAffine _ (isAffineOpen_bot _), fun V _ => by
        rw [bot_inf_eq]; exact hAffine _ (isAffineOpen_bot _)⟩
    · intro U _ V ih
      have hv : IsAffineOpen V.val := V.property
      constructor
      · rw [union_counts]
        exact (ih.1.add (hAffine V.val hv)).sub (ih.2 V.val hv)
      · intro W hw
        rw [inf_sup_right, union_counts, inf_assoc]
        exact ((ih.2 W hw).add (hAffine _ (hv.inf hw))).sub (ih.2 _ (hw.inf (hv.inf hw)))
  refine hall.1.congr fun m hm => ?_
  have he : members L X m ⊤ = Set.univ := by ext; simp [members]
  rw [counts, he, Set.ncard_univ]
  exact congrArg (Nat.cast : ℕ → R) ((Points.sequence_eq (L.E m) X).symm.trans
    (congrArg (Points.sequence X) (L.rank m hm)))

end Tower
end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal

end Affine

section Character

open MvPolynomial AlgebraicGeometry CategoryTheory

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Character

universe u v
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable {n : ℕ} (S : Finset (MvPolynomial (Fin n) F))

/- Each equation is multiplied by its own auxiliary variable. -/
private def phase : MvPolynomial (Fin n ⊕ S) F :=
  ∑ f : S, X (Sum.inr f) * rename Sum.inl f.val

private lemma char_sum {I : Type*} (s : Finset I) {R : Type*} [CommRing R] (ψ : AddChar E R)
    (f : I → E) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ψ.map_add_eq_mul, ih]

private lemma orthogonality [Fintype E] [DecidableEq E] {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq (↥S)] (ψ : AddChar E R) (hψ : ψ.IsPrimitive) (v : Fin n → E) :
    ∑ w : S → E, ψ (∑ f : S, w f * aeval v f.val) =
      if ∀ f ∈ S, aeval v f = 0 then (Fintype.card E : R) ^ S.card else 0 := by
  classical
  simp_rw [char_sum]
  rw [← Fintype.prod_sum (κ := fun _ : S => E)
    (fun (f : S) (w : E) => ψ (w * aeval v f.val))]
  simp only [AddChar.sum_mulShift _ hψ, Nat.cast_ite, Nat.cast_zero, Fintype.prod_ite_zero]
  simp [Subtype.forall]

/- A primitive additive character sum over all variables of `phase S` equals the number of
solutions times the field size to the number of equations. -/
private theorem point_formula [Fintype E] {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq (↥S)] (ψ : AddChar E R) (hψ : ψ.IsPrimitive) :
    ∑ x : Fin n ⊕ S → E, ψ (aeval x (phase S)) =
      (Nat.card E : R) ^ S.card * (Nat.card (Solutions S E) : R) := by
  classical
  let e := Equiv.sumArrowEquivProdArrow (Fin n) S E
  let g (a : (Fin n → E) × (S → E)) := ψ (∑ f : S, a.2 f * aeval a.1 f.val)
  have he : ∑ x : Fin n ⊕ S → E, ψ (aeval x (phase S)) = ∑ a, g a := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp only [phase, aeval_sum, map_mul, aeval_X, aeval_rename]
    rfl
  rw [he, Fintype.sum_prod_type]
  simp only [g, orthogonality S ψ hψ]
  let P := fun v : Fin n → E => ∀ f ∈ S, aeval v f = 0
  have hS : Nat.card (Solutions S E) = (Finset.univ.filter P).card := by
    unfold Solutions
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hS, Nat.card_eq_fintype_card, mul_comm]

variable {I : Type v} [Fintype I] [DecidableEq I]

/- The polynomial on the torus indexed by `s` obtained by setting all other variables to zero. -/
private def face (f : MvPolynomial I F) (s : Finset I) : MvPolynomial s F :=
  bind₁ (fun i => if h : i ∈ s then X (⟨i, h⟩ : s) else 0) f

private def extend (s : Finset I) (u : s → Eˣ) (i : I) : E :=
  if h : i ∈ s then u ⟨i, h⟩ else 0

omit [Fintype I] in
private lemma extend_ne (s : Finset I) (u : s → Eˣ) (i : I) :
    extend s u i ≠ 0 ↔ i ∈ s := by
  by_cases h : i ∈ s <;> simp [extend, h]

private def stratify : (Σ s : Finset I, s → Eˣ) ≃ (I → E) := by
  classical
  refine Equiv.ofBijective (fun t => extend t.1 t.2) ⟨?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨t, y⟩ he
    change extend s x = extend t y at he
    have hst : s = t := by
      ext i
      rw [← extend_ne s x, he, extend_ne]
    subst t
    congr 1
    funext i
    apply Units.ext
    simpa [extend, i.property] using congrFun he i.val
  · intro f
    let s := Finset.univ.filter fun i => f i ≠ 0
    let x : s → Eˣ := fun i => Units.mk0 (f i) (Finset.mem_filter.mp i.property).2
    refine ⟨⟨s, x⟩, funext fun i => ?_⟩
    change extend s x i = f i
    by_cases h : f i = 0 <;> simp [extend, s, h, x]

/- The sum over affine space is the sum over all coordinate tori, counted once each. -/
private theorem split_tori [Fintype E] [Fintype Eˣ] {R : Type*} [CommRing R] (ψ : AddChar E R)
    (f : MvPolynomial I F) :
    ∑ x : I → E, ψ (aeval x f) =
      ∑ s : Finset I, ∑ u : s → Eˣ, ψ (aeval (fun j => (u j : E)) (face f s)) := by
  rw [← (stratify (I := I) (E := E)).sum_comp (fun x => ψ (aeval x f)), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
  rw [face, aeval_bind₁]
  apply congrArg ψ
  change aeval (extend s x) f = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i ∈ s <;> simp [extend, hi]

variable {p : ℕ} {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R]

omit [IsDomain R] [IsTopologicalRing R] in
private lemma virtual_zero : Fredholm.Virtual p (fun _ : ℕ => (0 : R)) := by
  let M : Fredholm.Block p R := { I := Fin 0, mat := 0 }
  have hM : Fredholm.Uniform (fun _ => M) := fun _ =>
    ⟨0, fun _ => ⟨∅, by simp, fun i => Fin.elim0 i⟩⟩
  exact ⟨_, _, hM, hM, fun _ _ => by simp only [sub_self]; exact tendsto_const_nhds⟩

omit [IsDomain R] in
private lemma virtual_sum {J : Type*} (s : Finset J) (f : J → ℕ → R)
    (h : ∀ j, Fredholm.Virtual p (f j)) : Fredholm.Virtual p (fun m => ∑ j ∈ s, f j m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (virtual_zero (p := p) (R := R))
  | @insert j s hj ih =>
    simpa only [Finset.sum_insert hj, Pi.add_def] using (h j).add ih

variable [Finite F] (L : Tower F)
  [∀ m, Fintype (L.E m)ˣ]

/-- Virtual traces of primitive character sums on tori make polynomial solution counts `Scaled`. -/
theorem scaled_of_tori (ψ : ∀ m, AddChar (L.E m) R) (hψ : ∀ m, (ψ m).IsPrimitive)
    (h : ∀ (J : Type u) [Fintype J] [DecidableEq J] (f : MvPolynomial J F),
      Fredholm.Virtual p (fun m => ∑ x : J → (L.E m)ˣ,
        ψ m (aeval (fun j => (x j : L.E m)) f))) :
    Scaled p (fun m => (Nat.card (Solutions S (L.E m)) : R)) := by
  classical
  let : ∀ m, Finite (L.E m) := fun m => Module.finite_of_finite F
  let : ∀ m, Fintype (L.E m) := fun m => Fintype.ofFinite (L.E m)
  let I := Fin n ⊕ S
  let t (s : Finset I) (m : ℕ) := ∑ x : s → (L.E m)ˣ,
    ψ m (aeval (fun j => (x j : L.E m)) (face (phase S) s))
  have ht := virtual_sum Finset.univ t (fun s => h s (face (phase S) s))
  have hfull : Fredholm.Virtual p (fun m => ∑ x : I → L.E m, ψ m (aeval x (phase S))) := by
    convert ht using 1
    funext m
    exact split_tori (ψ m) (phase S)
  obtain ⟨A, B, ha, hb, ht⟩ := hfull
  refine ⟨Nat.card F ^ S.card, Nat.pow_pos Nat.card_pos, A, B, ha, hb, fun m hm => ?_⟩
  have he : (Nat.card (L.E m) : R) ^ S.card = ((Nat.card F ^ S.card : ℕ) : R) ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := F), L.rank m hm, Nat.cast_pow, Nat.cast_pow,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hpoint := point_formula S (ψ m) (hψ m)
  rw [he] at hpoint
  dsimp only
  rw [← hpoint]
  exact ht m hm

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Character

end Character

section Carry

open Matrix

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Carry

variable {I L R : Type*} [Fintype I] [DecidableEq I] [Fintype L] [CommRing R]

/- A `q`-ary digit word evaluated in each coordinate, least significant digit first. -/
private def value (q : ℕ) (d : L → I → ℕ) {m : ℕ} (w : Fin m → L) (i : I) : ℕ :=
  ∑ k, q ^ k.val * d (w k) i

/- The transition condition for `m` steps from `a` to `b` in the digit box. -/
private def Path (q : ℕ) {D : ℕ} (m : ℕ) (a b : I → Fin (D + 1)) (v : I → ℕ) : Prop :=
  ∀ i, q ^ m * (a i).val = (b i).val + v i

open Classical in
/- The matrix of single-step weights. -/
private def transfer (q D : ℕ) (d : L → I → ℕ) (f : L → R) :
    Matrix (I → Fin (D + 1)) (I → Fin (D + 1)) R :=
  Matrix.of fun a b => ∑ l, if Path q 1 a b (d l) then f l else 0

variable {q D : ℕ} (hq : 2 ≤ q) (d : L → I → ℕ) (hd : ∀ l i, d l i ≤ D)

omit [Fintype I] [DecidableEq I] [Fintype L] in
private lemma value_cons {m : ℕ} (l : L) (w : Fin m → L) (i : I) :
    value q d (Fin.cons l w) i = d l i + q * value q d w i := by
  rw [value, Fin.sum_univ_succ, value, Finset.mul_sum]
  simp [pow_succ', mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype L] in
private lemma step {m : ℕ} (l : L) (w : Fin m → L) (a b c : I → Fin (D + 1))
    (h₁ : Path q m a c (value q d w)) (h₂ : Path q 1 c b (d l)) :
    Path q (m + 1) a b (value q d (Fin.cons l w)) := by
  intro i
  have hc := h₂ i
  rw [pow_one] at hc
  rw [value_cons, pow_succ', mul_assoc, h₁, mul_add, hc, add_assoc]

include hq hd in
omit [Fintype I] [DecidableEq I] [Fintype L] in
private lemma split {m : ℕ} (l : L) (w : Fin m → L) (a b : I → Fin (D + 1))
    (h : Path q (m + 1) a b (value q d (Fin.cons l w))) :
    ∃! c : I → Fin (D + 1), Path q m a c (value q d w) ∧ Path q 1 c b (d l) := by
  have he (i : I) : q * (q ^ m * (a i).val) = (b i).val + d l i + q * value q d w i := by
    simpa only [value_cons, pow_succ', mul_assoc, add_assoc] using h i
  have hle (i : I) : value q d w i ≤ q ^ m * (a i).val := by
    refine le_of_mul_le_mul_left ?_ (by omega : 0 < q)
    rw [he]
    omega
  have hc (i : I) : q * (q ^ m * (a i).val - value q d w i) = (b i).val + d l i := by
    rw [Nat.mul_sub_left_distrib, he, Nat.add_sub_cancel]
  have hb (i : I) : q ^ m * (a i).val - value q d w i < D + 1 := by
    apply Nat.lt_succ_of_le
    refine le_of_mul_le_mul_left ?_ (by omega : 0 < q)
    rw [hc]
    exact le_trans (Nat.add_le_add (Nat.le_of_lt_succ (b i).isLt) (hd l i))
      (by rw [← two_mul]; exact Nat.mul_le_mul_right D hq)
  refine ⟨fun i => ⟨_, hb i⟩, ⟨fun i => ?_, fun i => ?_⟩, fun c h' => ?_⟩
  · exact (Nat.sub_add_cancel (hle i)).symm
  · rw [pow_one]; exact hc i
  · funext i
    apply Fin.ext
    exact (Nat.eq_sub_of_add_eq (h'.1 i).symm)

open Classical in
include hq hd in
omit [Fintype L] in
private lemma contract {m : ℕ} (l : L) (w : Fin m → L) (a b : I → Fin (D + 1)) (x y : R) :
    (∑ c : I → Fin (D + 1),
      (if Path q m a c (value q d w) then x else 0) *
      (if Path q 1 c b (d l) then y else 0)) =
      if Path q (m + 1) a b (value q d (Fin.cons l w)) then y * x else 0 := by
  split_ifs with hp
  · obtain ⟨c, hc, hu⟩ := split hq d hd l w a b hp
    rw [Fintype.sum_eq_single c]
    · rw [ite_eq_left hc.1, ite_eq_left hc.2, mul_comm]
    · intro c' hne
      split_ifs with h₁ h₂
      · exact (hne (hu c' ⟨h₁, h₂⟩)).elim
      all_goals simp
  · apply Finset.sum_eq_zero
    intro c _
    split_ifs with h₁ h₂
    · exact (hp (step d l w a b c h₁ h₂)).elim
    all_goals simp

open Classical in
include hq hd in
/- A matrix power counts digit words satisfying the matching endpoint condition. -/
private theorem power (f : L → R) (m : ℕ) (a b : I → Fin (D + 1)) :
    (transfer q D d f ^ m) a b =
      ∑ w : Fin m → L, if Path q m a b (value q d w) then ∏ i, f (w i) else 0 := by
  induction m generalizing b with
  | zero =>
    have he (w : Fin 0 → L) : Path q 0 a b (value q d w) ↔ a = b := by
      simp only [Path, pow_zero, one_mul, value, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact ⟨fun h => funext fun i => Fin.ext (h i), fun h i => by rw [h]⟩
    simp [Matrix.one_apply, he]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [transfer, Matrix.of_apply, Finset.sum_mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => L)).sum_comp
      (fun w => if Path q (m + 1) a b (value q d w) then ∏ i, f (w i) else 0),
      Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (γ := L)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = if Path q (m + 1) a b (value q d (Fin.cons l w)) then
      ∏ i : Fin (m + 1), f ((Fin.cons l w : Fin (m + 1) → L) i) else 0
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact contract hq d hd l w a b (∏ i, f (w i)) (f l)

include hq hd in
omit [Fintype I] [DecidableEq I] [Fintype L] in
private lemma value_le {m : ℕ} (w : Fin m → L) (i : I) :
    value q d w i ≤ (q ^ m - 1) * D := by
  induction m with
  | zero => simp [value]
  | succ m ih =>
    obtain ⟨⟨l, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (m + 1) => L)).surjective w
    change value q d (Fin.cons l v) i ≤ _
    rw [value_cons, pow_succ']
    have hle := Nat.add_le_add (hd l i) (Nat.mul_le_mul_left q (ih v))
    refine hle.trans ?_
    rw [← mul_assoc, ← one_add_mul]
    refine Nat.mul_le_mul_right D ?_
    have hpos := Nat.pow_pos (show 0 < q by omega) (n := m)
    have he := congrArg (q * ·) (Nat.sub_add_cancel (show 1 ≤ q ^ m from hpos))
    rw [mul_add, mul_one] at he
    omega

omit [Fintype I] [DecidableEq I] [Fintype L] in
private lemma diagonal_iff {m : ℕ} (w : Fin m → L) (a : I → Fin (D + 1)) (h : 1 < q ^ m) :
    Path q m a a (value q d w) ↔ ∀ i, (q ^ m - 1) * (a i).val = value q d w i := by
  unfold Path
  apply forall_congr'
  intro i
  have he := congrArg (· * (a i).val) (Nat.sub_add_cancel (show 1 ≤ q ^ m by omega))
  rw [add_mul, one_mul] at he
  omega

open Classical in
include hq hd in
/- The trace of the `m`-th power is the sum of the weights of words for which every
coordinate of the base-`q` exponent is a multiple of `q^m - 1`. -/
private theorem trace_power (f : L → R) (m : ℕ) (hm : 0 < m) :
    (transfer q D d f ^ m).trace = ∑ w : Fin m → L,
      if ∀ i, q ^ m - 1 ∣ value q d w i then ∏ i, f (w i) else 0 := by
  have hp : 1 < q ^ m := one_lt_pow₀ (by omega) hm.ne'
  have hpos : 0 < q ^ m - 1 := by omega
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, power hq d hd, diagonal_iff d _ _ hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : ∀ i, q ^ m - 1 ∣ value q d w i
  · have hb (i) : value q d w i / (q ^ m - 1) ≤ D := by
      refine le_of_mul_le_mul_left ?_ hpos
      rw [Nat.mul_div_cancel' (h i)]
      exact value_le hq d hd w i
    let a : I → Fin (D + 1) := fun i => ⟨_, Nat.lt_succ_of_le (hb i)⟩
    have ha (i) : (q ^ m - 1) * (a i).val = value q d w i := Nat.mul_div_cancel' (h i)
    rw [ite_eq_left h, Fintype.sum_eq_single a, ite_eq_left ha]
    intro b hn
    refine ite_eq_right (fun he => hn ?_)
    funext i
    exact Fin.ext (mul_left_cancel₀ hpos.ne' ((he i).trans (ha i).symm))
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun he => h fun i => ⟨_, (he i).symm⟩

section Torus

variable {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G] [IsDomain R]
    (χ : G →* R) (hχ : Function.Injective χ)

include hχ in
private lemma cyclic_sum (k : ℕ) :
    ∑ x : G, χ x ^ k = if Fintype.card G ∣ k then (Fintype.card G : R) else 0 := by
  split_ifs with hk
  · obtain ⟨r, rfl⟩ := hk
    simp [pow_mul, ← map_pow, pow_card_eq_one]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    rw [Nat.card_eq_fintype_card] at hg
    have hne : χ g ^ k ≠ 1 := by
      rw [← map_pow, ← map_one χ, ne_eq, hχ.eq_iff, ← orderOf_dvd_iff_pow_eq_one, hg]
      exact hk
    refine eq_zero_of_mul_eq_self_left hne ?_
    rw [Finset.mul_sum]
    simpa only [Equiv.coe_mulLeft, map_mul, mul_pow] using
      Equiv.sum_comp (Equiv.mulLeft g) (fun x => χ x ^ k)

include hχ in
private lemma torus_sum (e : I → ℕ) :
    ∑ x : I → G, ∏ i, χ (x i) ^ e i =
      if ∀ i, Fintype.card G ∣ e i then (Fintype.card G : R) ^ Fintype.card I else 0 := by
  rw [← Fintype.prod_sum (κ := fun _ : I => G) (fun i g => χ g ^ e i)]
  simp only [cyclic_sum χ hχ, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]

/- Evaluation of the weighted alphabet at `x`. -/
private def eval (f : L → R) (x : I → R) : R := ∑ l, f l * ∏ i, x i ^ d l i

open Classical in
include hq hd hχ in
/- The sum over a product of cyclic groups of the product of polynomial values along a
Frobenius orbit is the group order to the number of variables times a transfer-matrix trace. -/
private theorem trace_formula (f : L → R) (m : ℕ) (hm : 0 < m) (hG : Fintype.card G = q ^ m - 1) :
    (∑ x : I → G, ∏ j : Fin m, eval d f (fun i => χ (x i) ^ (q ^ j.val))) =
      (Fintype.card G : R) ^ Fintype.card I * (transfer q D d f ^ m).trace := by
  rw [trace_power hq d hd f m hm, Finset.mul_sum]
  simp only [eval, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he (x : I → G) : (∏ j : Fin m,
      f (w j) * ∏ i, (χ (x i) ^ (q ^ j.val)) ^ d (w j) i) =
      (∏ j, f (w j)) * ∏ i, χ (x i) ^ value q d w i := by
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    simp only [value, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [← Finset.mul_sum, torus_sum χ hχ, hG]
  split_ifs <;> simp [mul_comm]

end Torus
end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Carry

end Carry

section Transfer

open Matrix Filter Topology

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Carry

variable {I L R : Type*} [Fintype I] [DecidableEq I] [Fintype L] [CommRing R]
variable {q D T p : ℕ} (hq : 2 ≤ q) (hT : 0 < T) (d : L → I → ℕ)
private def wt (T : ℕ) (a : I → Fin (D + 1)) : ℕ := Finset.univ.sup fun i => (a i).val / T

omit [DecidableEq I] [Fintype L] in
include hq hT in
private lemma wt_le (l : L) (a b : I → Fin (D + 1)) (h : Path q 1 a b (d l)) :
    wt T a + wt T b / 2 ≤ wt T b + Finset.univ.sup (fun i => d l i / T) := by
  let J := wt T b
  let K := Finset.univ.sup fun i => d l i / T
  have hm : wt T a ≤ (J + K + 1) / 2 := by
    apply Finset.sup_le
    intro i hi
    have hb : (b i).val / T ≤ J := Finset.le_sup (f := fun j => (b j).val / T) hi
    have hd : d l i / T ≤ K := Finset.le_sup (f := fun j => d l j / T) hi
    have h₁ := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_of_le hb)
    have h₂ := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_of_le hd)
    have hq' := Nat.mul_le_mul_right (a i).val hq
    have he := h i
    rw [pow_one] at he
    have hc : (2 * ((a i).val / T)) * T < (J + K + 2) * T := by
      have hh := Nat.div_mul_le_self (a i).val T
      rw [mul_assoc, add_mul, add_mul]
      rw [Nat.succ_mul] at h₁ h₂
      omega
    have := lt_of_mul_lt_mul_right hc (Nat.zero_le T)
    omega
  change wt T a + J / 2 ≤ J + K
  omega

include hq hT in
omit [DecidableEq I] in
private lemma entry_dvd (f : L → R) (p : ℕ)
    (hf : ∀ l i, (p : R) ^ (d l i / T) ∣ f l) (a b : I → Fin (D + 1)) :
    (p : R) ^ (wt T a + wt T b / 2) ∣ transfer q D d f a b * (p : R) ^ wt T b := by
  classical
  rw [transfer, Matrix.of_apply, Finset.sum_mul]
  apply Finset.dvd_sum
  intro l _
  split_ifs with h
  · have hm := wt_le hq hT d l a b h
    refine (pow_dvd_pow _ hm).trans ?_
    rw [pow_add, mul_comm (f l)]
    apply mul_dvd_mul_left
    rcases isEmpty_or_nonempty I with he | he
    · simp [Finset.univ_eq_empty]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => d l i / T)
    rw [hi]
    exact hf l i
  · simp

private lemma reweight {J : Type*} [Fintype J] [DecidableEq J] [IsDomain R] {x : R} (hx : x ≠ 0)
    (M : Matrix J J R) (w : J → ℕ)
    (h : ∀ i j, x ^ (w i + w j / 2) ∣ M i j * x ^ w j) :
    ∃ A : Matrix J J R, (∀ i j, x ^ (w j / 2) ∣ A i j) ∧
      ∀ m : ℕ, (A ^ m).trace = (M ^ m).trace := by
  choose c hc using h
  let A := Matrix.of fun i j => x ^ (w j / 2) * c i j
  have he (i j) : x ^ w i * A i j = M i j * x ^ w j := by
    rw [hc i j, pow_add, mul_assoc]; rfl
  have hp (m : ℕ) (i j) : x ^ w i * (A ^ m) i j = (M ^ m) i j * x ^ w j := by
    induction m generalizing j with
    | zero => simp [Matrix.one_apply]; split_ifs with h <;> simp [h]
    | succ m ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ih, mul_assoc, he, mul_assoc]
  refine ⟨A, fun i j => dvd_mul_right _ _, fun m => ?_⟩
  rw [Matrix.trace, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_left_cancel₀ (pow_ne_zero (w i) hx) ((hp m i i).trans (mul_comm _ _))

private lemma low_card {T : ℕ} (hT : 0 < T) (r : ℕ) :
    (Finset.univ.filter (fun j : I → Fin (D + 1) => wt T j / 2 < r)).card ≤
      (2 * r * T) ^ Fintype.card I := by
  let S := Finset.univ.filter (fun j : I → Fin (D + 1) => wt T j / 2 < r)
  let f (j : S) (i : I) : Fin (2 * r * T) := ⟨(j.val i).val, by
    have hj := (Finset.mem_filter.mp j.property).2
    have h : (j.val i).val / T ≤ wt T j.val :=
      Finset.le_sup (f := fun k => (j.val k).val / T) (Finset.mem_univ i)
    exact (Nat.div_lt_iff_lt_mul hT).mp (by omega)⟩
  have hi : Function.Injective f := by
    intro j k he
    exact Subtype.ext (funext fun i => Fin.ext
      (congrArg (Fin.val (n := 2 * r * T)) (congrFun he i)))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

section
variable {K : Type} [CommRing K] [IsDomain K] [CharZero K]
include hq hT in
private lemma exists_block (hp : p.Prime) (f : L → K) (hf : ∀ l i, (p : K) ^ (d l i / T) ∣ f l) :
    ∃ A : Fredholm.Block p K,
      (∀ m, (A.mat ^ m).trace = (transfer q D d f ^ m).trace) ∧
      ∀ r : ℕ, ∃ S : Finset A.I, S.card ≤ (2 * r * T) ^ Fintype.card I ∧
        ∀ i j, j ∉ S → (p : K) ^ r ∣ A.mat i j := by
  classical
  let J := I → Fin (D + 1)
  let e := Fintype.equivFin J
  obtain ⟨M, hM, htr⟩ := reweight (Nat.cast_ne_zero.mpr hp.ne_zero : (p : K) ≠ 0)
    (transfer q D d f) (wt T) (entry_dvd hq hT d f p hf)
  let A : Fredholm.Block p K :=
    { I := Fin (Fintype.card J), mat := Matrix.reindexRingEquiv K e M }
  refine ⟨A, fun m => ?_, fun r => ?_⟩
  · rw [← htr]
    change ((Matrix.reindexRingEquiv K e M) ^ m).trace = _
    rw [← map_pow]
    exact Equiv.sum_comp e.symm fun i => (M ^ m) i i
  · let S := Finset.univ.filter (fun j : J => wt T j / 2 < r)
    have hcard : (S.map e.toEmbedding).card ≤ (2 * r * T) ^ Fintype.card I := by
      rw [Finset.card_map]
      exact low_card hT r
    refine ⟨S.map e.toEmbedding, hcard, fun i j hj => ?_⟩
    have hle : r ≤ wt T (e.symm j) / 2 := by
      by_contra! h
      exact hj (Finset.mem_map.mpr ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
        e.apply_symm_apply j⟩)
    exact (pow_dvd_pow _ hle).trans (hM (e.symm i) (e.symm j))
end

section Limits

variable {K : Type} [CommRing K] [IsDomain K] [CharZero K] [TopologicalSpace K]
  [IsTopologicalRing K] [CompactSpace K] [FirstCountableTopology K]
  {B : Type*} [CommRing B] [IsDomain B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
  (ι : K →+* B) (hinj : Function.Injective ι) (hcont : Continuous ι)

include hinj hcont in
omit [IsDomain K] [CharZero K] [IsDomain B] in
private lemma virtual_of_trace (s : ℕ → K) {A : ℕ → Fredholm.Block p K} (hA : Fredholm.Uniform A)
    (q r : ℕ) (h : ∀ m : ℕ, 0 < m → Tendsto
      (fun n => ((q : B) ^ m - 1) ^ r * ι (((A n).mat ^ m).trace)) atTop (𝓝 (ι (s m)))) :
    Fredholm.Virtual p s := by
  obtain ⟨t, σ, hσ, ht⟩ := CompactSpace.tendsto_subseq
    (fun n m : ℕ => ((A n).mat ^ m).trace)
  have hsub : Fredholm.Uniform (A ∘ σ) := by
    intro k
    obtain ⟨b, hb⟩ := hA k
    exact ⟨b, fun n => hb (σ n)⟩
  let Z : Fredholm.Block p K := { I := Fin 0, mat := 0 }
  have hz : Fredholm.Uniform (fun _ => Z) := fun _ =>
    ⟨0, fun _ => ⟨∅, by simp, fun i => Fin.elim0 i⟩⟩
  have hv : Fredholm.Virtual p t := by
    refine ⟨_, _, hsub, hz, fun m _ => ?_⟩
    simp only [Matrix.trace_eq_zero_of_isEmpty, sub_zero]
    exact tendsto_pi_nhds.mp ht m
  obtain ⟨P, N, hP, hN, hpn⟩ := hv.mul_torus q r
  refine ⟨P, N, hP, hN, fun m hm => ?_⟩
  have he : ((q : K) ^ m - 1) ^ r * t m = s m := by
    apply hinj
    rw [map_mul, map_pow, map_sub, map_pow, map_natCast, map_one]
    exact tendsto_nhds_unique (((hcont.tendsto (t m)).comp
      (tendsto_pi_nhds.mp ht m)).const_mul _) ((h m hm).comp hσ.tendsto_atTop)
  rw [← he]
  exact hpn m hm

variable (G : ℕ → Type*) [∀ m, CommGroup (G m)] [∀ m, Fintype (G m)]
    [∀ m, IsCyclic (G m)] (χ : ∀ m, G m →* B)

include hq hT hinj hcont in
/- A sequence of polynomial approximations with a uniform linear valuation bound gives a
virtual trace formula for a limiting sequence of torus sums. The multiplicative lifts `χ` need
only take values in a common Hausdorff extension of the compact coefficient ring. -/
private theorem virtual_of_polynomials (hp : p.Prime) (hχ : ∀ m, Function.Injective (χ m))
    (hG : ∀ m, 0 < m → Fintype.card (G m) = q ^ m - 1)
    (J : ℕ → Type*) [∀ n, Fintype (J n)] (D : ℕ → ℕ) (v : ∀ n, J n → I → ℕ)
    (f : ∀ n, J n → K) (hd : ∀ n l i, v n l i ≤ D n)
    (hf : ∀ n l i, (p : K) ^ (v n l i / T) ∣ f n l)
    (s : ℕ → K) (h : ∀ m : ℕ, 0 < m → Tendsto (fun n =>
      ∑ x : I → G m, ∏ j : Fin m, eval (v n) (ι ∘ f n)
        (fun i => χ m (x i) ^ (q ^ j.val))) atTop (𝓝 (ι (s m)))) : Fredholm.Virtual p s := by
  classical
  choose A ha hb using fun n => exists_block (D := D n) hq hT (v n) hp (f n) (hf n)
  have hunif : Fredholm.Uniform A := fun r => ⟨_, fun n => hb n r⟩
  refine virtual_of_trace ι hinj hcont s hunif q (Fintype.card I) fun m hm => ?_
  refine (h m hm).congr' (Eventually.of_forall fun n => ?_)
  have hmap : ι.mapMatrix (transfer q (D n) (v n) (f n)) =
      transfer q (D n) (v n) (ι ∘ f n) := by
    ext i j
    simp [transfer, map_sum, apply_ite ι]
  dsimp only
  rw [trace_formula hq (v n) (hd n) (χ m) (hχ m) (ι ∘ f n) m hm (hG m hm), ha,
    ← hmap, ← map_pow, AddMonoidHom.map_trace, hG m hm, Nat.cast_sub (one_le_pow₀ (by omega)),
    Nat.cast_pow, Nat.cast_one]
  rfl

end Limits
end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Carry

end Transfer

section Splitting

open Filter Topology

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

universe u
variable {I J K B : Type*} [Fintype I] [Fintype J] [CommRing K] [CommRing B]
  (d : J → I → ℕ) (c : J → ℕ → K) (ι : K →+* B)

private def digits (n : ℕ) (w : J → Fin n) (i : I) : ℕ := ∑ j, d j i * (w j).val

private def weight (n : ℕ) (w : J → Fin n) : K := ∏ j, c j (w j).val

private def bound : ℕ := (Finset.univ.sup fun i => ∑ j, d j i) + 1

private lemma digits_le {n : ℕ} (w : J → Fin n) (i : I) (r : ℕ) (h : ∀ j, (w j).val ≤ r) :
    digits d n w i ≤ bound d * r := by
  have hl : ∑ j, d j i ≤ bound d :=
    le_trans (Finset.le_sup (f := fun k => ∑ j, d j k) (Finset.mem_univ i)) (Nat.le_succ _)
  refine le_trans ?_ (Nat.mul_le_mul_right r hl)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h j)

private lemma weight_dvd {p T : ℕ} (hT : 0 < T) (hc : ∀ j k, (p : K) ^ (k / T) ∣ c j k)
    (n : ℕ) (w : J → Fin n) (i : I) :
    (p : K) ^ (digits d n w i / (bound d * T)) ∣ weight c n w := by
  classical
  rcases isEmpty_or_nonempty J with h | h
  · simp [digits]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j => (w j).val)
  have hb : 0 < bound d := Nat.succ_pos _
  have he := digits_le d w i (w j).val (fun k => hj ▸
    Finset.le_sup (f := fun j => (w j).val) (Finset.mem_univ k))
  have hle : digits d n w i / (bound d * T) ≤ (w j).val / T := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hb hT), mul_left_comm]
    exact he.trans_lt (Nat.mul_lt_mul_of_pos_left
      ((Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self _)) hb)
  exact ((pow_dvd_pow _ hle).trans (hc j _)).trans
    (Finset.dvd_prod_of_mem (fun l => c l (w l).val) (Finset.mem_univ j))

private lemma expansion [DecidableEq J] (x : I → B) (n : ℕ) :
    Carry.eval (digits d n) (ι ∘ weight c n) x =
      ∏ j, ∑ k : Fin n, ι (c j k.val) * (∏ i, x i ^ d j i) ^ k.val := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  simp only [Function.comp_apply, weight, map_prod, digits, ← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm (γ := J)]
  simp only [Finset.prod_pow_eq_pow_sum]

variable {F E : Type u} [Field F] [Field E] [Algebra F E]

private lemma character_expansion (ψ : AddChar E K) (f : MvPolynomial I F) (x : I → Eˣ) :
    ψ (MvPolynomial.aeval (fun i => (x i : E)) f) =
      ∏ j : f.support, ψ (algebraMap F E (f.coeff j.val) * (↑(∏ i, x i ^ j.val i) : E)) := by
  conv_lhs => rw [f.as_sum, MvPolynomial.aeval_sum, Character.char_sum]
  rw [← Finset.prod_attach]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

variable [TopologicalSpace B] [IsTopologicalRing B]

private lemma orbit [DecidableEq J] (q m : ℕ) (χ : Eˣ →* B) (x : I → Eˣ) (a : J → B)
    (he : ∀ j, Tendsto (fun n => ∏ t : Fin m, ∑ k : Fin n, ι (c j k.val) *
      (χ (∏ i, x i ^ d j i) ^ (q ^ t.val)) ^ k.val) atTop (𝓝 (a j))) :
    Tendsto (fun n => ∏ t : Fin m, Carry.eval (digits d n) (ι ∘ weight c n)
      (fun i => χ (x i) ^ (q ^ t.val))) atTop (𝓝 (∏ j, a j)) := by
  refine (tendsto_finsetProd Finset.univ (fun j _ => he j)).congr' (Eventually.of_forall ?_)
  intro n
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [expansion]
  simp only [map_prod, map_pow, Finset.prod_pow, pow_right_comm (χ _)]

section Lift

variable {p T : ℕ} [Finite F] (L : Tower F) [∀ m, Fintype (L.E m)ˣ]
  {R : Type} [CommRing R] [IsDomain R] [CharZero R] [TopologicalSpace R]
  [IsTopologicalRing R] [CompactSpace R] [FirstCountableTopology R]
  [IsDomain B] [T2Space B] (φ : R →+* B)
  (χ : ∀ m, (L.E m)ˣ →* B) (ψ : ∀ m, AddChar (L.E m) R)

/-- Truncations of `∑ b a k Xᵏ` multiplied along Frobenius orbits of `χ x` tend to `ψ (a * x)`. -/
@[expose] def Splits (b : F → ℕ → R) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ a : F, ∀ x : (L.E m)ˣ,
    Tendsto (fun n => ∏ t : Fin m, ∑ k : Fin n, φ (b a k.val) *
      (χ m x ^ (Nat.card F ^ t.val)) ^ k.val) atTop
      (𝓝 (φ (ψ m (algebraMap F (L.E m) a * x))))

/-- A splitting function with linear `p`-adic decay gives virtual traces of torus character sums. -/
theorem virtual_of_splits [DecidableEq I] (hφ : Function.Injective φ) (hcont : Continuous φ)
    (hχ : ∀ m, Function.Injective (χ m)) (hp : p.Prime) (hT : 0 < T)
    (b : F → ℕ → R) (hb : ∀ a k, (p : R) ^ (k / T) ∣ b a k) (hs : Splits L φ χ ψ b)
    (f : MvPolynomial I F) : Fredholm.Virtual p (fun m => ∑ x : I → (L.E m)ˣ,
      ψ m (MvPolynomial.aeval (fun i => (x i : L.E m)) f)) := by
  classical
  let v : f.support → I → ℕ := fun j => j.val
  let g : f.support → ℕ → R := fun j => b (f.coeff j.val)
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hG (m : ℕ) (hm : 0 < m) : Fintype.card (L.E m)ˣ = Nat.card F ^ m - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Module.natCard_eq_pow_finrank (K := F),
      L.rank m hm]
  have hpos := Nat.mul_pos (show 0 < bound v from Nat.succ_pos _) hT
  refine Carry.virtual_of_polynomials hq hpos φ hφ hcont (fun m => (L.E m)ˣ) χ hp hχ hG
    (fun n => f.support → Fin n) (fun n => bound v * n) (digits v) (weight g)
    (fun n w i => digits_le v w i n fun j => (w j).isLt.le)
    (weight_dvd v g hT (fun j => hb (f.coeff j.val))) _ ?_
  intro m hm
  rw [map_sum]
  refine tendsto_finsetSum _ fun x _ => ?_
  rw [character_expansion, map_prod]
  exact orbit v g φ (Nat.card F) m (χ m) x _ fun j =>
    hs m hm (f.coeff j.val) (∏ i, x i ^ v j i)

end Lift
end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

end Splitting
