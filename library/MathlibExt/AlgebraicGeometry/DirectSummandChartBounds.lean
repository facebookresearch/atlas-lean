/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs
public import MathlibExt.RingTheory.AdicCompletion.LocalRing

/-!
# Quantitative Riemann extension bounds

Let `A` be an integral perfectoid ring with compatible `p`-power roots `a` of `p`, and let `g ∈ A`
have compatible `p`-power roots `b`. For every `k` and `m` there are a perfectoid `A`-algebra `C`
in which `g` divides a power of `p` and an `A`-algebra map `t : C → D` such that the kernel of
`A ⧸ p ^ m → D ⧸ p ^ m` is killed by `a k * b k` and `a k * b k` carries the image of `C` in
`D ⧸ p ^ m` into the image of `A`.

Source: B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, Theorem 4.2 and Remark 4.4; cf. Lemma 2.6 in Remark 2.5).

Source: P. Scholze, *Perfectoid spaces* (arXiv:1111.4914v1, 2011, Lemmas 5.6, 5.7 and 6.4 and
Theorem 6.3).
-/

open MvPolynomial

namespace DirectSummandAux.Internal

universe u

variable {A : Type u} [CommRing A]

/- The relations of the chart `A[(p ^ N / g) ^ (1 / p ^ ∞)]`: the variable `X k` stands for
`(p ^ N / g) ^ (1 / p ^ k)`. -/
private noncomputable def chartIdeal (p N : ℕ) (a b : ℕ → A) : Ideal (MvPolynomial ℕ A) :=
  Ideal.span (Set.range (fun k => X (k + 1) ^ p - X k) ∪
    Set.range (fun k => X k * C (b k) - C (a k ^ N)))

/- The chart `A[(p ^ N / g) ^ (1 / p ^ ∞)]`. -/
private abbrev chartRing (p N : ℕ) (a b : ℕ → A) := MvPolynomial ℕ A ⧸ chartIdeal p N a b

private theorem roots_pow_sub {p : ℕ} {x : A} {a : ℕ → A} (h : Roots p x a) {j K : ℕ}
    (hjK : j ≤ K) : a K ^ (p ^ (K - j)) = a j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjK
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', pow_mul, ← add_assoc, h.succ, ih (Nat.le_add_right j d)]

private theorem mk_X_succ_pow (p M : ℕ) (a b : ℕ → A) (j : ℕ) :
    (Ideal.Quotient.mk (chartIdeal p M a b) (X (j + 1))) ^ p =
      Ideal.Quotient.mk (chartIdeal p M a b) (X j) := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨j, rfl⟩)

private theorem mk_X_eq_pow (p M : ℕ) (a b : ℕ → A) {j K : ℕ} (hjK : j ≤ K) :
    Ideal.Quotient.mk (chartIdeal p M a b) (X j) =
      (Ideal.Quotient.mk (chartIdeal p M a b) (X K)) ^ (p ^ (K - j)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjK
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih (Nat.le_add_right j d), pow_succ', pow_mul, ← add_assoc, mk_X_succ_pow]

private theorem mk_X_mul (p M : ℕ) (a b : ℕ → A) (K : ℕ) :
    Ideal.Quotient.mk (chartIdeal p M a b) (X K) * algebraMap A (chartRing p M a b) (b K) =
      algebraMap A (chartRing p M a b) (a K) ^ M := by
  rw [← map_pow, ← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, ← map_mul,
    ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, algebraMap_eq]
  exact Ideal.subset_span (Or.inr ⟨K, rfl⟩)

/-- Every element of a chart is a polynomial in a single variable `X K`, for `K` large. -/
private theorem exists_polynomial (p M : ℕ) (a b : ℕ → A) (P : MvPolynomial ℕ A) (k : ℕ) :
    ∃ K, k ≤ K ∧ ∃ q : Polynomial A, Ideal.Quotient.mk (chartIdeal p M a b) P =
      Polynomial.aeval (Ideal.Quotient.mk (chartIdeal p M a b) (X K)) q := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C r =>
    exact ⟨k, le_rfl, Polynomial.C r, by
      rw [Polynomial.aeval_C, ← Ideal.Quotient.mk_algebraMap, algebraMap_eq]⟩
  | add P Q hP hQ =>
    obtain ⟨K₁, hK₁, q₁, h₁⟩ := hP k
    obtain ⟨K₂, hK₂, q₂, h₂⟩ := hQ K₁
    refine ⟨K₂, hK₁.trans hK₂, q₁.comp (Polynomial.X ^ (p ^ (K₂ - K₁))) + q₂, ?_⟩
    rw [map_add, h₁, h₂, map_add, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X,
      ← mk_X_eq_pow p M a b hK₂]
  | mul_X P n hP =>
    obtain ⟨K, hK, q, h⟩ := hP (max k n)
    refine ⟨K, (le_max_left _ _).trans hK, q * Polynomial.X ^ (p ^ (K - n)), ?_⟩
    rw [map_mul, h, map_mul, map_pow, Polynomial.aeval_X,
      ← mk_X_eq_pow p M a b ((le_max_right _ _).trans hK)]

private theorem chart_smul (p N : ℕ) (a b : ℕ → A) (r : A) (w : chartRing p N a b) :
    r • w = algebraMap A (chartRing p N a b) r * w :=
  Algebra.smul_def r w

/-- Bhatt's bound on one monomial `X K ^ E` of a single chart of level `N ≥ p ^ k * m` (Bhatt,
arXiv:1608.08882v2, proof of Theorem 4.2). -/
private theorem chart_term (p : ℕ) (a b : ℕ → A) (ha : Roots p (p : A) a) (g : A)
    (hg : Roots p g b) (N k m K : ℕ) (hN : p ^ k * m ≤ N) (hkK : k ≤ K) (r : A) (E : ℕ) :
    ∃ x : A, b k • (r • Ideal.Quotient.mk (chartIdeal p N a b) (X K) ^ E) - algebraMap A _ x ∈
      Ideal.span {((p : chartRing p N a b)) ^ m} := by
  have hu := mk_X_mul p N a b K
  by_cases hE : E < p ^ (K - k)
  · have hb : b k = b K ^ (p ^ (K - k) - E) * b K ^ E := by
      rw [← pow_add, Nat.sub_add_cancel hE.le, roots_pow_sub hg hkK]
    refine ⟨b K ^ (p ^ (K - k) - E) * r * (a K ^ N) ^ E, ?_⟩
    rw [sub_eq_zero.mpr ?_]
    · exact zero_mem _
    simp only [chart_smul, hb, map_mul, map_pow]
    rw [← hu]
    ring
  · have hE' : p ^ (K - k) ≤ E := not_lt.mp hE
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, Ideal.mem_span_singleton]
    refine ⟨algebraMap A _ r * algebraMap A _ (a K) ^ ((N - p ^ k * m) * p ^ (K - k)) *
      Ideal.Quotient.mk _ (X K) ^ (E - p ^ (K - k)), ?_⟩
    have hb : algebraMap A (chartRing p N a b) (b k) =
        algebraMap A _ (b K) ^ (p ^ (K - k)) := by rw [← map_pow, roots_pow_sub hg hkK]
    have hX : Ideal.Quotient.mk (chartIdeal p N a b) (X K) ^ E =
        Ideal.Quotient.mk _ (X K) ^ (E - p ^ (K - k)) *
          Ideal.Quotient.mk _ (X K) ^ (p ^ (K - k)) := by
      rw [← pow_add, Nat.sub_add_cancel hE']
    have hp : (p : chartRing p N a b) ^ m =
        algebraMap A _ (a K) ^ (p ^ k * m * p ^ (K - k)) := by
      rw [← map_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hkK, pow_mul, roots_pow ha K,
        map_pow, map_natCast]
    have hsplit : (N - p ^ k * m) * p ^ (K - k) + p ^ k * m * p ^ (K - k) = N * p ^ (K - k) := by
      rw [← add_mul, Nat.sub_add_cancel hN]
    have key : Ideal.Quotient.mk (chartIdeal p N a b) (X K) ^ (p ^ (K - k)) *
        algebraMap A _ (b K) ^ (p ^ (K - k)) =
          algebraMap A _ (a K) ^ ((N - p ^ k * m) * p ^ (K - k)) *
            algebraMap A _ (a K) ^ (p ^ k * m * p ^ (K - k)) := by
      rw [← mul_pow, hu, ← pow_add, hsplit, ← pow_mul]
    rw [chart_smul, chart_smul, hb, hX, hp]
    linear_combination (algebraMap A (chartRing p N a b) r *
      Ideal.Quotient.mk (chartIdeal p N a b) (X K) ^ (E - p ^ (K - k))) * key

/-- Bhatt's cokernel bound on a single chart: if `N ≥ p ^ k * m`, then `b k` carries the chart of
level `N` into the image of `A`, modulo `p ^ m` (Bhatt, arXiv:1608.08882v2, Theorem 4.2 (2)). -/
private theorem chart_cokernel (p : ℕ) (a b : ℕ → A) (ha : Roots p (p : A) a) (g : A)
    (hg : Roots p g b) (N k m : ℕ) (hN : p ^ k * m ≤ N) (z : chartRing p N a b) :
    ∃ x : A, b k • z - algebraMap A _ x ∈ Ideal.span {((p : chartRing p N a b)) ^ m} := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨K, hkK, q, hq⟩ := exists_polynomial p N a b P k
  rw [hq, Polynomial.aeval_eq_sum_range, Finset.smul_sum]
  refine Finset.sum_induction _ (fun w => ∃ x : A, w - algebraMap A _ x ∈
    Ideal.span {((p : chartRing p N a b)) ^ m}) (fun w₁ w₂ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ =>
      ⟨x₁ + x₂, by rw [map_add, add_sub_add_comm]; exact add_mem h₁ h₂⟩)
    ⟨0, by rw [map_zero, sub_zero]; exact zero_mem _⟩ fun i _ => ?_
  exact chart_term p a b ha g hg N k m K hN hkK _ i

section Kernel

variable (p m k n : ℕ) (a b : ℕ → A)

/-- The exponent `p ^ K * e` of the monomial `X ^ s`, where `X ^ s` stands for
`(p ^ n / g) ^ e`. -/
private noncomputable def expo (K : ℕ) (s : ℕ →₀ ℕ) : ℕ := s.sum fun j e => e * p ^ (K - j)

/-- The value `g ^ (1 / p ^ k - e) * p ^ (n * e)` of the functional on `X ^ s`, computed at the
level `K`, and `0` when `e > 1 / p ^ k`. -/
private noncomputable def val (K : ℕ) (s : ℕ →₀ ℕ) : modP A p m :=
  if expo p K s ≤ p ^ (K - k) then
    red p m (b K ^ (p ^ (K - k) - expo p K s) * a K ^ (n * expo p K s)) else 0

private theorem expo_add_single (K : ℕ) (s : ℕ →₀ ℕ) (j e : ℕ) :
    expo p K (s + Finsupp.single j e) = expo p K s + e * p ^ (K - j) := by
  rw [expo, expo, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]

private theorem expo_mul {K K' : ℕ} {s : ℕ →₀ ℕ} (hs : ∀ i ∈ s.support, i ≤ K) (hKK' : K ≤ K') :
    expo p K' s = expo p K s * p ^ (K' - K) := by
  rw [expo, expo, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun i hi => ?_
  rw [mul_assoc, ← pow_add, show K - i + (K' - K) = K' - i by have := hs i hi; omega]

variable {p a b} in
private theorem val_eq (hp : 0 < p) (ha : Roots p (p : A) a) {g : A} (hg : Roots p g b)
    {K K' : ℕ} {s : ℕ →₀ ℕ} (hs : ∀ i ∈ s.support, i ≤ K) (hk : k ≤ K) (hKK' : K ≤ K') :
    val p m k n a b K' s = val p m k n a b K s := by
  have hq : 0 < p ^ (K' - K) := pow_pos hp _
  have hP : p ^ (K' - k) = p ^ (K - k) * p ^ (K' - K) := by
    rw [← pow_add, show K - k + (K' - K) = K' - k by omega]
  have hb' : b K' ^ (p ^ (K - k) * p ^ (K' - K) - expo p K s * p ^ (K' - K)) =
      b K ^ (p ^ (K - k) - expo p K s) := by
    rw [← Nat.sub_mul, mul_comm _ (p ^ (K' - K)), pow_mul, roots_pow_sub hg hKK']
  have ha' : a K' ^ (n * (expo p K s * p ^ (K' - K))) = a K ^ (n * expo p K s) := by
    rw [show n * (expo p K s * p ^ (K' - K)) = p ^ (K' - K) * (n * expo p K s) by ring, pow_mul,
      roots_pow_sub ha hKK']
  rw [val, val, expo_mul p hs hKK', hP]
  by_cases h : expo p K s ≤ p ^ (K - k)
  · rw [ite_eq_left (Nat.mul_le_mul_right _ h), ite_eq_left h, hb', ha']
  · rw [ite_eq_right fun h' => h ((Nat.mul_le_mul_right_iff hq).mp h'), ite_eq_right h]

private noncomputable def φ (s : ℕ →₀ ℕ) : modP A p m := val p m k n a b (s.support.sup id + k) s

variable {p a b} in
private theorem φ_eq (hp : 0 < p) (ha : Roots p (p : A) a) {g : A} (hg : Roots p g b) {K : ℕ}
    {s : ℕ →₀ ℕ} (hs : ∀ i ∈ s.support, i ≤ K) (hk : k ≤ K) :
    φ p m k n a b s = val p m k n a b K s := by
  have h0 : ∀ i ∈ s.support, i ≤ s.support.sup id + k := fun i hi =>
    (Finset.le_sup (f := id) hi).trans (Nat.le_add_right _ _)
  rw [φ, ← val_eq m k n hp ha hg h0 (Nat.le_add_left k _) (le_max_left _ K),
    ← val_eq m k n hp ha hg hs hk (le_max_right _ K)]

private noncomputable def Φ : MvPolynomial ℕ A →ₗ[A] modP A p m :=
  (basisMonomials ℕ A).constr A (φ p m k n a b)

private theorem Φ_monomial (s : ℕ →₀ ℕ) (c : A) :
    Φ p m k n a b (monomial s c) = c • φ p m k n a b s := by
  rw [show monomial s c = c • monomial s (1 : A) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, Φ, ← (basisMonomials ℕ A).constr_basis A (φ p m k n a b) s, coe_basisMonomials]

private theorem support_add_single {t : ℕ →₀ ℕ} {j e K : ℕ} (ht : ∀ i ∈ t.support, i ≤ K)
    (hj : j ≤ K) : ∀ i ∈ (t + Finsupp.single j e).support, i ≤ K := by
  intro i hi
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi | hi
  · exact ht i hi
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi)]
    exact hj

variable {p a b} in
private theorem Φ_mul_mem (hp : 0 < p) (ha : Roots p (p : A) a) {g : A} (hg : Roots p g b)
    (hn : m * p ^ k ≤ n) (r f : MvPolynomial ℕ A) (hf : f ∈ chartIdeal p n a b) :
    Φ p m k n a b (r * f) = 0 := by
  induction hf using Submodule.span_induction generalizing r with
  | mem f hf =>
    induction r using MvPolynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
    | monomial t c =>
      rcases hf with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · set K := t.support.sup id + k + j + 1 with hK
        have ht : ∀ i ∈ t.support, i ≤ K := fun i hi =>
          (Finset.le_sup (f := id) hi).trans (by omega)
        have hjK : j + 1 ≤ K := by omega
        rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial, mul_one,
          map_sub,
          Φ_monomial, Φ_monomial,
          φ_eq m k n hp ha hg (support_add_single (e := p) ht hjK) (by omega),
          φ_eq m k n hp ha hg (support_add_single (e := 1) ht (by omega)) (by omega), val, val,
          expo_add_single, expo_add_single, one_mul, ← pow_succ',
          show K - (j + 1) + 1 = K - j by omega, sub_self]
      · set K := t.support.sup id + k + j with hK
        have ht : ∀ i ∈ t.support, i ≤ K := fun i hi =>
          (Finset.le_sup (f := id) hi).trans (by omega)
        have hjK : j ≤ K := by omega
        have hk : k ≤ K := by omega
        rw [mul_sub, C_apply, C_apply, X, monomial_mul_monomial, monomial_mul_monomial,
          monomial_mul_monomial, add_zero,
          add_zero, one_mul, map_sub, Φ_monomial, Φ_monomial,
          φ_eq m k n hp ha hg (support_add_single (e := 1) ht hjK) hk, φ_eq m k n hp ha hg ht hk,
          val, val, expo_add_single, one_mul]
        split_ifs with h1 h2 h2
        · rw [sub_eq_zero, Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
            ← map_mul, ← map_mul, ← roots_pow_sub hg hjK, ← roots_pow_sub ha hjK,
            show p ^ (K - k) - expo p K t =
              (p ^ (K - k) - (expo p K t + p ^ (K - j))) + p ^ (K - j) by omega]
          congr 1
          ring
        · exact absurd (le_trans (Nat.le_add_right _ _) h1) h2
        · have hK' : p ^ K = p ^ k * p ^ (K - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
          have hlt : p ^ (K - k) ≤ expo p K t + p ^ (K - j) := (not_le.mp h1).le
          have hbig : p ^ K * m ≤ p ^ (K - j) * n + n * expo p K t :=
            calc p ^ K * m = m * p ^ k * p ^ (K - k) := by rw [hK']; ring
              _ ≤ n * p ^ (K - k) := Nat.mul_le_mul_right _ hn
              _ ≤ n * (expo p K t + p ^ (K - j)) := Nat.mul_le_mul_left _ hlt
              _ = p ^ (K - j) * n + n * expo p K t := by ring
          have hdvd : (p : A) ^ m ∣ a K ^ (p ^ (K - j) * n + n * expo p K t) := by
            rw [← Nat.sub_add_cancel hbig, pow_add, pow_mul, roots_pow ha K]
            exact dvd_mul_left _ _
          rw [smul_zero, zero_sub, neg_eq_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
            ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
            ← roots_pow_sub ha hjK,
            show c * (a K ^ p ^ (K - j)) ^ n * (b K ^ (p ^ (K - k) - expo p K t) *
              a K ^ (n * expo p K t)) = c * b K ^ (p ^ (K - k) - expo p K t) *
                a K ^ (p ^ (K - j) * n + n * expo p K t) by ring]
          exact dvd_mul_of_dvd_right hdvd _
        · rw [smul_zero, smul_zero, sub_self]
  | zero => rw [mul_zero, map_zero]
  | add f₁ f₂ _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_zero]
  | smul c f _ h => rw [smul_eq_mul, ← mul_assoc, h]

end Kernel

/-- Bhatt's kernel bound (Theorem 4.2 (1)), here for every `g`: at the level `m * p ^ k`,
every `x ∈ A` such that `a k * x` vanishes in the chart modulo `p ^ m` satisfies
`a k * b k * x ≡ 0` modulo `p ^ m`. -/
private theorem chart_kernel (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) (g : A)
    (hg : Roots p g b) (k m : ℕ) (x : A)
    (hx : a k • algebraMap A (chartRing p (m * p ^ k) a b) x ∈
      Ideal.span {((p : chartRing p (m * p ^ k) a b)) ^ m}) : red p m (a k * b k * x) = 0 := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨W, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hmem : W * C ((p : A) ^ m) - C (a k * x) ∈ chartIdeal p (m * p ^ k) a b := by
    rw [← Ideal.Quotient.eq, map_mul, ← algebraMap_eq, Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.mk_algebraMap, map_pow, map_natCast, hw, chart_smul, ← map_mul]
  have h := Φ_mul_mem m k (m * p ^ k) hp.pos hA.roots hg le_rfl 1 _ hmem
  have hp0 : ((p : modP A p m)) ^ m = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hΦ : ((p : A) ^ m) • Φ p m k (m * p ^ k) a b W = 0 := by
    rw [Algebra.smul_def, map_pow, map_natCast, hp0, zero_mul]
  have hexpo : expo p k (0 : ℕ →₀ ℕ) = 0 := Finsupp.sum_zero_index
  rw [one_mul, map_sub, mul_comm W, C_mul', map_smul, C_apply, Φ_monomial,
    φ_eq m k (m * p ^ k) hp.pos hA.roots hg (K := k) (by simp) le_rfl, val, hΦ, zero_sub,
    neg_eq_zero, hexpo, Nat.sub_self, pow_zero, ite_eq_left zero_le_one, Nat.sub_zero, pow_one,
    mul_zero, pow_zero, mul_one, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at h
  rw [show a k * b k * x = a k * x * b k by ring]
  exact h

/-- Frobenius is surjective modulo `p` on every chart, one of the conditions of `Perfectoid` for
the completions of `S_*` below. -/
private theorem chart_frobenius_surj (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a)
    (N : ℕ) (x : chartRing p N a b) : ∃ y, (p : chartRing p N a b) ∣ x - y ^ p := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction P using MvPolynomial.induction_on with
  | C r =>
    obtain ⟨s, d, hd⟩ := hA.surj r
    refine ⟨algebraMap A _ s, algebraMap A _ d, ?_⟩
    rw [← algebraMap_eq, Ideal.Quotient.mk_algebraMap, ← map_pow, ← map_sub, hd, map_mul,
      map_natCast]
  | add P Q hP hQ =>
    obtain ⟨y₁, d₁, h₁⟩ := hP
    obtain ⟨y₂, d₂, h₂⟩ := hQ
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp y₁ y₂
    refine ⟨y₁ + y₂, d₁ + d₂ - y₁ * y₂ * r, ?_⟩
    rw [map_add, hr]
    linear_combination h₁ + h₂
  | mul_X P n hP =>
    obtain ⟨y, d, h⟩ := hP
    refine ⟨y * Ideal.Quotient.mk _ (X (n + 1)), d * Ideal.Quotient.mk _ (X n), ?_⟩
    rw [map_mul, mul_pow, mk_X_succ_pow]
    linear_combination Ideal.Quotient.mk (chartIdeal p N a b) (X n) * h

/-- The chart ideal together with `a 1`: its quotient is the chart modulo `a 1`. -/
private noncomputable def chartIdeal₁ (p N : ℕ) (a b : ℕ → A) : Ideal (MvPolynomial ℕ A) :=
  chartIdeal p N a b ⊔ Ideal.span {C (a 1)}

private theorem chartIdeal_le₁ (p N : ℕ) (a b : ℕ → A) :
    chartIdeal p N a b ≤ chartIdeal₁ p N a b :=
  le_sup_left

private theorem C_a_one_mem₁ (p N : ℕ) (a b : ℕ → A) : C (a 1) ∈ chartIdeal₁ p N a b :=
  Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

private theorem natCast_mem₁ (p N : ℕ) (hp : p.Prime) (a b : ℕ → A) (ha : Roots p (p : A) a) :
    (p : MvPolynomial ℕ A) ∈ chartIdeal₁ p N a b := by
  rw [← map_natCast (C : A →+* MvPolynomial ℕ A), ← (ha.succ 0).trans ha.zero, map_pow]
  exact Ideal.pow_mem_of_mem _ (C_a_one_mem₁ p N a b) p hp.pos

private theorem natCast_eq_zero₁ (p N : ℕ) (hp : p.Prime) (a b : ℕ → A)
    (ha : Roots p (p : A) a) : ((p : MvPolynomial ℕ A ⧸ chartIdeal₁ p N a b)) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (chartIdeal₁ p N a b)), Ideal.Quotient.eq_zero_iff_mem]
  exact natCast_mem₁ p N hp a b ha

private theorem mk₁_X_succ_pow (p N : ℕ) (a b : ℕ → A) (j : ℕ) :
    (Ideal.Quotient.mk (chartIdeal₁ p N a b) (X (j + 1))) ^ p =
      Ideal.Quotient.mk (chartIdeal₁ p N a b) (X j) := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact chartIdeal_le₁ p N a b (Ideal.subset_span (Or.inl ⟨j, rfl⟩))

/-- Frobenius on `A`, modulo `p`. -/
private noncomputable def frobHom (p : ℕ) (hp : p.Prime) : A →+* A ⧸ Ideal.span {(p : A)} where
  toFun r := Ideal.Quotient.mk _ (r ^ p)
  map_one' := by rw [one_pow, map_one]
  map_mul' r s := by rw [mul_pow, map_mul]
  map_zero' := by rw [zero_pow hp.ne_zero, map_zero]
  map_add' r s := by
    obtain ⟨t, ht⟩ := exists_add_pow_prime_eq hp r s
    have hp0 : Ideal.Quotient.mk (Ideal.span {(p : A)}) (p : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    simp only [ht, map_add, map_mul, hp0, zero_mul, add_zero]

private theorem frobHom_ker (p : ℕ) (hp : p.Prime) (a : ℕ → A) (ha : Roots p (p : A) a) :
    ∀ r ∈ Ideal.span {a 1}, frobHom (A := A) p hp r = 0 := by
  intro r hr
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
  change Ideal.Quotient.mk _ ((a 1 * s) ^ p) = 0
  rw [mul_pow, (ha.succ 0).trans ha.zero, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- Frobenius `A ⧸ a 1 ≃ A ⧸ p` on a perfectoid `A`. -/
private noncomputable def frobEquiv (p : ℕ) (hp : p.Prime) (a : ℕ → A) (hA : Perfectoid p a) :
    A ⧸ Ideal.span {a 1} ≃+* A ⧸ Ideal.span {(p : A)} :=
  RingEquiv.ofBijective (Ideal.Quotient.lift _ (frobHom p hp) (frobHom_ker p hp a hA.roots)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk _ (r ^ p) = 0 at hz
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        (hA.ker r (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))))
    · intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨s, hs⟩ := hA.surj r
      refine ⟨Ideal.Quotient.mk _ s, ?_⟩
      change Ideal.Quotient.mk _ (s ^ p) = Ideal.Quotient.mk _ r
      rw [Ideal.Quotient.eq, ← neg_sub, neg_mem_iff]
      exact Ideal.mem_span_singleton.mpr hs)

private theorem span_a_one_le (p N : ℕ) (a b : ℕ → A) :
    Ideal.span {a 1} ≤ (chartIdeal₁ p N a b).comap (C : A →+* MvPolynomial ℕ A) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
  exact C_a_one_mem₁ p N a b

/-- Inverse Frobenius on the coefficients, with values in the chart modulo `a 1`. -/
private noncomputable def frobInvC (p N : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) :
    A →+* MvPolynomial ℕ A ⧸ chartIdeal₁ p N a b :=
  (Ideal.quotientMap (chartIdeal₁ p N a b) C (span_a_one_le p N a b)).comp
    ((frobEquiv p hp a hA).symm.toRingHom.comp (Ideal.Quotient.mk _))

private theorem frobInvC_spec (p N : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a)
    (r s : A) (hrs : (p : A) ∣ r - s ^ p) :
    frobInvC p N hp a b hA r = Ideal.Quotient.mk _ (C s) := by
  have he : (frobEquiv p hp a hA).symm (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ s := by
    rw [RingEquiv.symm_apply_eq]
    change Ideal.Quotient.mk _ r = Ideal.Quotient.mk _ (s ^ p)
    rw [Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr hrs
  change Ideal.quotientMap (chartIdeal₁ p N a b) C (span_a_one_le p N a b)
    ((frobEquiv p hp a hA).symm (Ideal.Quotient.mk _ r)) = _
  rw [he]
  rfl

/-- Inverse Frobenius on the chart: `X j ↦ X (j + 1)`, with values in the chart modulo `a 1`. -/
private noncomputable def frobInv (p N : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) :
    MvPolynomial ℕ A →+* MvPolynomial ℕ A ⧸ chartIdeal₁ p N a b :=
  eval₂Hom (frobInvC p N hp a b hA) fun j => Ideal.Quotient.mk _ (X (j + 1))

private theorem frobInv_X (p N : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) (j : ℕ) :
    frobInv p N hp a b hA (X j) = Ideal.Quotient.mk _ (X (j + 1)) :=
  eval₂Hom_X' _ _ j

private theorem frobInv_C (p N : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) (r : A) :
    frobInv p N hp a b hA (C r) = frobInvC p N hp a b hA r :=
  eval₂Hom_C _ _ r

/-- Frobenius after inverse Frobenius is the reduction modulo `a 1`. -/
private theorem frobInv_pow (p N : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a)
    (P : MvPolynomial ℕ A) :
    frobInv p N hp a b hA P ^ p = Ideal.Quotient.mk (chartIdeal₁ p N a b) P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    obtain ⟨s, d, hd⟩ := hA.surj r
    rw [frobInv_C, frobInvC_spec p N hp a b hA r s ⟨d, hd⟩, ← map_pow, ← map_pow,
      Ideal.Quotient.eq, ← map_sub, show s ^ p - r = -((p : A) * d) by linear_combination -hd,
      map_neg, map_mul, map_natCast, neg_mem_iff]
    exact Ideal.mul_mem_right _ _ (natCast_mem₁ p N hp a b hA.roots)
  | add P Q hP hQ =>
    obtain ⟨t, ht⟩ := exists_add_pow_prime_eq hp (frobInv p N hp a b hA P)
      (frobInv p N hp a b hA Q)
    rw [map_add, ht, hP, hQ, natCast_eq_zero₁ p N hp a b hA.roots, zero_mul, zero_mul, zero_mul,
      add_zero, map_add]
  | mul_X P n hP =>
    rw [map_mul, mul_pow, hP, frobInv_X, mk₁_X_succ_pow, map_mul]

/-- Inverse Frobenius kills the chart relations. -/
private theorem frobInv_chartIdeal (p N : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a)
    (g : A) (hg : Roots p g b) (P : MvPolynomial ℕ A) (hP : P ∈ chartIdeal p N a b) :
    frobInv p N hp a b hA P = 0 := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    rcases hP with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [map_sub, map_pow, frobInv_X, frobInv_X, mk₁_X_succ_pow, sub_self]
    · have hb : (p : A) ∣ b k - b (k + 1) ^ p := by rw [hg.succ k, sub_self]; exact dvd_zero _
      have ha : (p : A) ∣ a k ^ N - (a (k + 1) ^ N) ^ p := by
        rw [← pow_mul, mul_comm N p, pow_mul, hA.roots.succ k, sub_self]
        exact dvd_zero _
      rw [map_sub, map_mul, frobInv_X, frobInv_C, frobInv_C,
        frobInvC_spec p N hp a b hA _ _ hb, frobInvC_spec p N hp a b hA _ _ ha, ← map_mul,
        ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact chartIdeal_le₁ p N a b (Ideal.subset_span (Or.inr ⟨k + 1, rfl⟩))
  | zero => exact map_zero _
  | add P Q _ _ hP hQ => rw [map_add, hP, hQ, add_zero]
  | smul r P _ hP => rw [smul_eq_mul, map_mul, hP, mul_zero]

/-- The kernel condition of `Perfectoid` on every chart: `a 1` divides every element whose `p`-th
power is divisible by `p`. -/
private theorem chart_frobenius_ker (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a)
    (g : A) (hg : Roots p g b) (N : ℕ) (x : chartRing p N a b)
    (hx : (p : chartRing p N a b) ∣ x ^ p) : algebraMap A (chartRing p N a b) (a 1) ∣ x := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy⟩ := hx
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmem : P ^ p - (p : MvPolynomial ℕ A) * Q ∈ chartIdeal p N a b := by
    rw [← Ideal.Quotient.eq, map_pow, map_mul, map_natCast]
    exact hy
  have h0 : Ideal.Quotient.mk (chartIdeal₁ p N a b) P = 0 := by
    rw [← frobInv_pow p N hp a b hA P, ← map_pow,
      show P ^ p = (P ^ p - (p : MvPolynomial ℕ A) * Q) + (p : MvPolynomial ℕ A) * Q by ring,
      map_add, frobInv_chartIdeal p N hp a b hA g hg _ hmem, map_mul, map_natCast,
      natCast_eq_zero₁ p N hp a b hA.roots, zero_mul, add_zero]
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hv
  rw [← huv]
  refine ⟨Ideal.Quotient.mk _ w, ?_⟩
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add, map_mul, mul_comm,
    ← algebraMap_eq, Ideal.Quotient.mk_algebraMap]

section Star

/-- `R[1/p]` for a chart `R`. -/
private abbrev chartLoc (p N : ℕ) (a b : ℕ → A) := Localization.Away (p : chartRing p N a b)

private theorem roots_sq_dvd {p : ℕ} (hp : 2 ≤ p) {x : A} {a : ℕ → A} (ha : Roots p x a)
    (j : ℕ) : a (j + 1) ^ 2 ∣ a j := by
  rw [← ha.succ j]
  exact pow_dvd_pow _ hp

/-- `S_*`: the elements `y` of `R[1/p]` such that `a j * y` comes from the chart `R` for every
`j`. -/
private noncomputable def starSub (p N : ℕ) (a b : ℕ → A) (hp : 2 ≤ p) (ha : Roots p (p : A) a) :
    Subring (chartLoc p N a b) where
  carrier := {y | ∀ j, ∃ z : chartRing p N a b, algebraMap _ (chartLoc p N a b) z =
    algebraMap _ (chartLoc p N a b) (algebraMap A (chartRing p N a b) (a j)) * y}
  zero_mem' := by
    intro j
    exact ⟨0, by rw [RingHom.map_zero, mul_zero]⟩
  one_mem' := by
    intro j
    exact ⟨algebraMap A _ (a j), by rw [mul_one]⟩
  add_mem' := by
    intro y y' hy hy' j
    obtain ⟨z, hz⟩ := hy j
    obtain ⟨z', hz'⟩ := hy' j
    exact ⟨z + z', by rw [RingHom.map_add, hz, hz', mul_add]⟩
  neg_mem' := by
    intro y hy j
    obtain ⟨z, hz⟩ := hy j
    exact ⟨-z, by rw [RingHom.map_neg, hz, mul_neg]⟩
  mul_mem' := by
    intro y y' hy hy' j
    obtain ⟨z, hz⟩ := hy (j + 1)
    obtain ⟨z', hz'⟩ := hy' (j + 1)
    obtain ⟨d, hd⟩ := roots_sq_dvd hp ha j
    refine ⟨z * z' * algebraMap A _ d, ?_⟩
    rw [RingHom.map_mul, RingHom.map_mul, hz, hz', hd, RingHom.map_mul, RingHom.map_mul,
      RingHom.map_pow, RingHom.map_pow]
    ring

private theorem mem_starSub (p N : ℕ) (a b : ℕ → A) (hp : 2 ≤ p) (ha : Roots p (p : A) a)
    (y : chartLoc p N a b) : y ∈ starSub p N a b hp ha ↔ ∀ j, ∃ z : chartRing p N a b,
      algebraMap _ (chartLoc p N a b) z =
        algebraMap _ (chartLoc p N a b) (algebraMap A (chartRing p N a b) (a j)) * y :=
  Iff.rfl

/-- The map from the chart to `S_*`. -/
private noncomputable def toStar (p N : ℕ) (a b : ℕ → A) (hp : 2 ≤ p) (ha : Roots p (p : A) a) :
    chartRing p N a b →+* starSub p N a b hp ha :=
  (algebraMap (chartRing p N a b) (chartLoc p N a b)).codRestrict _ fun z =>
    (mem_starSub p N a b hp ha _).mpr fun j => ⟨algebraMap A _ (a j) * z, RingHom.map_mul _ _ _⟩

/-- The `p`-adic completion of `S_*`, a model for the functions bounded by one where
`|p ^ N| ≤ |g|`. -/
private abbrev starC (p N : ℕ) (a b : ℕ → A) (hp : 2 ≤ p) (ha : Roots p (p : A) a) :=
  AdicCompletion (Ideal.span {(p : starSub p N a b hp ha)}) (starSub p N a b hp ha)

/-- The map from the chart to the completion of `S_*`. -/
private noncomputable def starMap (p N : ℕ) (a b : ℕ → A) (hp : 2 ≤ p) (ha : Roots p (p : A) a) :
    chartRing p N a b →+* starC p N a b hp ha :=
  (algebraMap (starSub p N a b hp ha) (starC p N a b hp ha)).comp (toStar p N a b hp ha)

/-- Frobenius kernel at every level of a perfectoid ring: `a e ∣ y ^ p` implies `a (e + 1) ∣ y`.
An ingredient of the torsion bound below: the kernel of `Φ ^ e` on `A ⧸ p` is `a e`. -/
private theorem ker_succ (p : ℕ) (hp : p.Prime) (a : ℕ → A) (hA : Perfectoid p a) (e : ℕ) (y : A)
    (hy : a e ∣ y ^ p) : a (e + 1) ∣ y := by
  obtain ⟨z, hz⟩ := hy
  obtain ⟨s, t, ht⟩ := hA.surj z
  have h1 : y ^ p = (a (e + 1) * s) ^ p + (p : A) * (a e * t) := by
    rw [hz, mul_pow, hA.roots.succ]
    linear_combination (a e) * ht
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (y - a (e + 1) * s) (a (e + 1) * s)
  rw [sub_add_cancel] at hr
  have h2 : (p : A) ∣ (y - a (e + 1) * s) ^ p :=
    ⟨a e * t - (y - a (e + 1) * s) * (a (e + 1) * s) * r, by linear_combination h1 - hr⟩
  obtain ⟨u, hu⟩ := hA.ker _ h2
  have h3 : a 1 = a (e + 1) * a (e + 1) ^ (p ^ e - 1) := by
    have h4 := roots_pow_sub hA.roots (show 1 ≤ e + 1 by omega)
    rw [Nat.add_sub_cancel] at h4
    rw [← h4, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
  exact ⟨s + a (e + 1) ^ (p ^ e - 1) * u, by linear_combination hu + u * h3⟩

/-- On a perfectoid ring, `p ∣ y ^ p ^ e` implies `a e ∣ y`. -/
private theorem ker_iter (p : ℕ) (hp : p.Prime) (a : ℕ → A) (hA : Perfectoid p a) (e : ℕ) (y : A)
    (hy : (p : A) ∣ y ^ p ^ e) : a e ∣ y := by
  induction e generalizing y with
  | zero =>
    rw [hA.roots.zero]
    simpa using hy
  | succ e ih =>
    apply ker_succ p hp a hA e
    apply ih
    rw [← pow_mul, ← pow_succ']
    exact hy

section Torsion

/-- The relation `b K * Y - a K ^ N` of the chart of level `K`, in one variable `Y`. -/
private noncomputable def fpoly (N : ℕ) (a b : ℕ → A) (K : ℕ) : Polynomial A :=
  Polynomial.C (b K) * Polynomial.X - Polynomial.C (a K ^ N)

/-- Evaluation of the chart variables at the level `K`: `X i ↦ Y ^ p ^ (K - i)`. -/
private noncomputable def evK (p K : ℕ) : MvPolynomial ℕ A →ₐ[A] Polynomial A :=
  MvPolynomial.aeval fun i => Polynomial.X ^ (p ^ (K - i))

private theorem evK_X (p K i : ℕ) : evK (A := A) p K (X i) = Polynomial.X ^ (p ^ (K - i)) :=
  MvPolynomial.aeval_X _ _

private theorem evK_C (p K : ℕ) (r : A) : evK (A := A) p K (C r) = Polynomial.C r := by
  have h := (evK (A := A) p K).commutes r
  rwa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] at h

/-- The polynomials whose evaluation lies in the relation at every large level. -/
private noncomputable def eventualIdeal (p N : ℕ) (a b : ℕ → A) : Ideal (MvPolynomial ℕ A) where
  carrier := {P | ∃ K₀, ∀ K, K₀ ≤ K → evK p K P ∈ Ideal.span {fpoly N a b K}}
  add_mem' := by
    rintro P Q ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    exact ⟨max K₁ K₂, fun K hK => by
      rw [map_add]
      exact add_mem (h₁ K (le_of_max_le_left hK)) (h₂ K (le_of_max_le_right hK))⟩
  zero_mem' := ⟨0, fun K _ => by rw [map_zero]; exact zero_mem _⟩
  smul_mem' := by
    rintro c P ⟨K₀, h⟩
    exact ⟨K₀, fun K hK => by
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ (h K hK)⟩

private theorem mem_eventualIdeal (p N : ℕ) (a b : ℕ → A) (P : MvPolynomial ℕ A) :
    P ∈ eventualIdeal p N a b ↔ ∃ K₀, ∀ K, K₀ ≤ K → evK p K P ∈ Ideal.span {fpoly N a b K} :=
  Iff.rfl

/-- Every chart relation evaluates into the relation at every large level. -/
private theorem chartIdeal_le_eventual (p N : ℕ) (a b : ℕ → A) (ha : Roots p (p : A) a) (g : A)
    (hg : Roots p g b) : chartIdeal p N a b ≤ eventualIdeal p N a b := by
  rw [chartIdeal, Ideal.span_le]
  rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> rw [SetLike.mem_coe, mem_eventualIdeal]
  · refine ⟨k + 1, fun K hK => ?_⟩
    rw [map_sub, map_pow, evK_X, evK_X, ← pow_mul,
      show p ^ (K - (k + 1)) * p = p ^ (K - k) by rw [← pow_succ]; congr 1; omega, sub_self]
    exact zero_mem _
  · refine ⟨k, fun K hK => ?_⟩
    have hb := roots_pow_sub hg hK
    have ha' := roots_pow_sub ha hK
    have e : evK p K (X k * C (b k) - C (a k ^ N)) =
        (Polynomial.C (b K) * Polynomial.X) ^ (p ^ (K - k)) -
          (Polynomial.C (a K ^ N)) ^ (p ^ (K - k)) := by
      rw [map_sub, map_mul, evK_X, evK_C, evK_C, ← hb, ← ha']
      simp only [Polynomial.C_pow]
      ring
    rw [e, Ideal.mem_span_singleton]
    exact sub_dvd_pow_sub_pow _ _ _

private theorem aeval_mem_span (p N : ℕ) (a b : ℕ → A) (K : ℕ) (s : Polynomial A)
    (hs : s ∈ Ideal.span {fpoly N a b K}) :
    Polynomial.aeval (Ideal.Quotient.mk (chartIdeal p N a b) (X K)) s = 0 := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hs
  rw [map_mul, fpoly, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
    mul_comm (algebraMap A _ (b K)), mk_X_mul, map_pow, sub_self, mul_zero]

private theorem aeval_comp_pow (p N : ℕ) (a b : ℕ → A) {K₁ K : ℕ} (hK : K₁ ≤ K)
    (q : Polynomial A) :
    Polynomial.aeval (Ideal.Quotient.mk (chartIdeal p N a b) (X K))
      (q.comp (Polynomial.X ^ (p ^ (K - K₁)))) =
        Polynomial.aeval (Ideal.Quotient.mk (chartIdeal p N a b) (X K₁)) q := by
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, ← mk_X_eq_pow p N a b hK]

private theorem evK_aeval (p K K₁ : ℕ) (q : Polynomial A) :
    evK p K (Polynomial.aeval (X K₁ : MvPolynomial ℕ A) q) =
      q.comp (Polynomial.X ^ (p ^ (K - K₁))) := by
  rw [← Polynomial.aeval_algHom_apply, evK_X, Polynomial.comp_eq_aeval]

/-- Coefficientwise `p ^ e`-th roots modulo `p` of a polynomial over a perfectoid ring. -/
private theorem surj_iter (p : ℕ) (hp : p.Prime) (a : ℕ → A) (hA : Perfectoid p a) (e : ℕ)
    (c : A) : ∃ c' t : A, c = c' ^ p ^ e + (p : A) * t := by
  induction e generalizing c with
  | zero => exact ⟨c, 0, by rw [pow_zero, pow_one, mul_zero, add_zero]⟩
  | succ e ih =>
    obtain ⟨c₁, t₁, h₁⟩ := ih c
    obtain ⟨c₂, t₂, h₂⟩ := hA.surj c₁
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (c₂ ^ p) ((p : A) * t₂) e
    have hc : c₂ ^ p = c₁ - (p : A) * t₂ := by linear_combination -h₂
    have hpe : ((p : A) * t₂) ^ p ^ e = (p : A) * ((p : A) ^ (p ^ e - 1) * t₂ ^ p ^ e) := by
      rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
    refine ⟨c₂, t₁ + (p : A) ^ (p ^ e - 1) * t₂ ^ p ^ e + c₂ ^ p * ((p : A) * t₂) * r, ?_⟩
    rw [pow_succ, pow_mul]
    have e1 : (c₂ ^ p + (p : A) * t₂) ^ p ^ e = c₁ ^ p ^ e := by rw [hc, sub_add_cancel]
    linear_combination h₁ - e1 + hr + hpe

private theorem frob_root_poly (p : ℕ) (hp : p.Prime) (a : ℕ → A) (hA : Perfectoid p a) (e : ℕ)
    (h : Polynomial A) : ∃ h' r : Polynomial A,
      h.comp (Polynomial.X ^ p ^ e) = h' ^ p ^ e + (p : Polynomial A) * r := by
  induction h using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨g₁, r₁, h₁⟩ := ih₁
    obtain ⟨g₂, r₂, h₂⟩ := ih₂
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp g₁ g₂ e
    refine ⟨g₁ + g₂, r₁ + r₂ - g₁ * g₂ * r, ?_⟩
    rw [Polynomial.add_comp, h₁, h₂]
    linear_combination -hr
  | monomial n c =>
    obtain ⟨c', t, hc⟩ := surj_iter p hp a hA e c
    refine ⟨Polynomial.C c' * Polynomial.X ^ n, Polynomial.C t * Polynomial.X ^ (n * p ^ e), ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, hc, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_mul,
      Polynomial.C_add, Polynomial.C_mul, ← Polynomial.C_eq_natCast]
    ring

/-- The geometric sum `∑ u ^ i * v ^ (m - 1 - i)` is `(u - v) ^ (m - 1)` modulo `p`, for
`m = p ^ e`. -/
private theorem geom_sum_congr {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (e : ℕ)
    (u v : R) : ∃ r : R, ∑ i ∈ Finset.range (p ^ e), u ^ i * v ^ (p ^ e - 1 - i) =
      (u - v) ^ (p ^ e - 1) + (p : R) * r := by
  have : Fact p.Prime := ⟨hp⟩
  let D : MvPolynomial (Fin 2) ℤ :=
    ∑ i ∈ Finset.range (p ^ e), X 0 ^ i * X 1 ^ (p ^ e - 1 - i) - (X 0 - X 1) ^ (p ^ e - 1)
  have hD : MvPolynomial.map (Int.castRingHom (ZMod p)) D = 0 := by
    have hne : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod p)) ≠ 0 := by
      intro h
      have h1 := congrArg (MvPolynomial.eval ![(1 : ZMod p), 0]) h
      simp at h1
    have hmap : MvPolynomial.map (Int.castRingHom (ZMod p)) D =
        ∑ i ∈ Finset.range (p ^ e),
            (X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ i * X 1 ^ (p ^ e - 1 - i) -
          (X 0 - X 1) ^ (p ^ e - 1) := by
      simp only [D, map_sub, map_sum, map_mul, map_pow, MvPolynomial.map_X]
    rw [hmap, sub_eq_zero]
    apply mul_left_cancel₀ hne
    rw [mul_comm, geom_sum₂_mul, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos),
      sub_pow_char_pow]
  obtain ⟨Dq, hDq⟩ := (MvPolynomial.C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
    (fun r => by simpa using CharP.intCast_eq_zero_iff (ZMod p) p r) D).mpr hD
  refine ⟨MvPolynomial.aeval ![u, v] Dq, ?_⟩
  have h := congrArg (MvPolynomial.aeval (R := ℤ) ![u, v]) hDq
  simp only [D, map_sub, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_natCast] at h
  linear_combination h

/-- If `p` divides `d ^ p ^ e` in `A[Y]`, then `a e` divides `d`. -/
private theorem dvd_of_pow_poly (p : ℕ) (hp : p.Prime) (a : ℕ → A) (hA : Perfectoid p a)
    (e : ℕ) (d : Polynomial A) (hd : (p : Polynomial A) ∣ d ^ p ^ e) :
    Polynomial.C (a e) ∣ d := by
  induction hn : d.natDegree using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    have hm1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
    have hsplit := Polynomial.X_mul_divX_add d
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (Polynomial.X * d.divX)
      (Polynomial.C (d.coeff 0)) e
    rw [hsplit] at hr
    obtain ⟨s, hs⟩ := hd
    have hXk : (Polynomial.X * d.divX) ^ p ^ e =
        Polynomial.X * (Polynomial.X ^ (p ^ e - 1) * d.divX ^ p ^ e) := by
      rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm1]
    have h0 : (p : A) ∣ d.coeff 0 ^ p ^ e := by
      have e0 := congrArg (fun z : Polynomial A => z.coeff 0) (hr.symm.trans hs)
      simp only [hXk, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_zero, mul_assoc, Polynomial.coeff_X_mul_zero,
        mul_zero, zero_add, add_zero] at e0
      exact ⟨_, e0⟩
    have hc0 := ker_iter p hp a hA e _ h0
    by_cases hdeg : d.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      exact Polynomial.C_dvd_iff_dvd_coeff _ _ |>.mpr fun i => by
        rw [Polynomial.coeff_C]
        split_ifs
        · exact hc0
        · exact dvd_zero _
    · have hlt : d.divX.natDegree < n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      obtain ⟨t0, ht0⟩ := h0
      have hC : Polynomial.C (d.coeff 0) ^ p ^ e = (p : Polynomial A) * Polynomial.C t0 := by
        rw [← Polynomial.C_pow, ht0, Polynomial.C_mul, Polynomial.C_eq_natCast]
      have hkey : Polynomial.X ^ p ^ e * d.divX ^ p ^ e = (p : Polynomial A) *
          (s - Polynomial.C t0 - Polynomial.X * d.divX * Polynomial.C (d.coeff 0) * r) := by
        rw [← mul_pow]
        linear_combination (-1 : Polynomial A) * hr + hs - hC
      have hdvdX : Polynomial.X ^ p ^ e ∣
          (s - Polynomial.C t0 - Polynomial.X * d.divX * Polynomial.C (d.coeff 0) * r) := by
        rw [Polynomial.X_pow_dvd_iff]
        intro i hi
        have e1 := congrArg (fun z : Polynomial A => z.coeff i) hkey
        simp only [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
          ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul] at e1
        exact hA.regular.left (e1.symm.trans (mul_zero (p : A)).symm)
      obtain ⟨g', hg'⟩ := hdvdX
      have hf : d.divX ^ p ^ e = (p : Polynomial A) * g' := by
        ext i
        have e1 := congrArg (fun z : Polynomial A => z.coeff (i + p ^ e)) hkey
        simp only [hg', mul_left_comm (p : Polynomial A), Polynomial.coeff_X_pow_mul] at e1
        exact e1
      rw [← hsplit]
      exact dvd_add (dvd_mul_of_dvd_right (ih _ hlt d.divX ⟨g', hf⟩ rfl) _)
        (map_dvd Polynomial.C hc0)

private theorem poly_p_cancel (p : ℕ) (a : ℕ → A) (hA : Perfectoid p a) (x y : Polynomial A)
    (h : (p : Polynomial A) * x = p * y) : x = y := by
  ext i
  have h1 := congrArg (fun z : Polynomial A => z.coeff i) h
  simp only [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul] at h1
  exact hA.regular.left h1

/-- The mod-`p` analysis at the level `K₀ + j`: if `p * q = f_{K₀} * h` in `A[Y]`, then
`a j * q(Y ^ p ^ j)` is a multiple of `f_{K₀ + j}`. -/
private theorem torsion_level (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a)
    (g : A) (hg : Roots p g b) (N K₀ j : ℕ) (q h : Polynomial A)
    (hqh : (p : Polynomial A) * q = fpoly N a b K₀ * h) :
    Polynomial.C (a j) * q.comp (Polynomial.X ^ (p ^ (K₀ + j - K₀))) ∈
      Ideal.span {fpoly N a b (K₀ + j)} := by
  rw [Nat.add_sub_cancel_left]
  have hb : b (K₀ + j) ^ p ^ j = b K₀ := by
    have h := roots_pow_sub hg (Nat.le_add_right K₀ j)
    rwa [Nat.add_sub_cancel_left] at h
  have ha : a (K₀ + j) ^ p ^ j = a K₀ := by
    have h := roots_pow_sub hA.roots (Nat.le_add_right K₀ j)
    rwa [Nat.add_sub_cancel_left] at h
  obtain ⟨u, hu⟩ : ∃ u : Polynomial A, u = Polynomial.C (b (K₀ + j)) * Polynomial.X :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Polynomial A, v = Polynomial.C (a (K₀ + j) ^ N) := ⟨_, rfl⟩
  have hfK : fpoly N a b (K₀ + j) = u - v := by rw [fpoly, hu, hv]
  have hF0 : (fpoly N a b K₀).comp (Polynomial.X ^ p ^ j) = u ^ p ^ j - v ^ p ^ j := by
    rw [fpoly, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← hb, ← ha, hu, hv]
    simp only [Polynomial.C_pow, mul_pow]
    ring
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial A,
      Q = ∑ i ∈ Finset.range (p ^ j), u ^ i * v ^ (p ^ j - 1 - i) := ⟨_, rfl⟩
  have hQuv : Q * (u - v) = u ^ p ^ j - v ^ p ^ j := by rw [hQ]; exact geom_sum₂_mul u v _
  obtain ⟨h', r1, hr1⟩ := frob_root_poly p hp a hA j h
  obtain ⟨r2, hr2⟩ := geom_sum_congr p hp j u v
  rw [← hQ] at hr2
  have hpq : (p : Polynomial A) * q.comp (Polynomial.X ^ p ^ j) =
      (u - v) * (Q * h.comp (Polynomial.X ^ p ^ j)) := by
    have e := congrArg (fun z => z.comp (Polynomial.X ^ p ^ j)) hqh
    simp only [Polynomial.mul_comp, Polynomial.natCast_comp] at e
    rw [e, hF0, ← hQuv]
    ring
  have hm1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  have hpow : (u - v) ^ p ^ j = (u - v) * (u - v) ^ (p ^ j - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  have hdiv : (p : Polynomial A) ∣ ((u - v) * h') ^ p ^ j := by
    refine ⟨q.comp (Polynomial.X ^ p ^ j) - ((u - v) * r2 * (h' ^ p ^ j + p * r1) +
      (u - v) ^ p ^ j * r1), ?_⟩
    rw [mul_pow]
    linear_combination (-1 : Polynomial A) * hpq +
      (-(u - v) * h.comp (Polynomial.X ^ p ^ j)) * hr2 +
      (-(u - v) * ((u - v) ^ (p ^ j - 1) + p * r2)) * hr1 + (h' ^ p ^ j + p * r1) * hpow
  obtain ⟨d, hd⟩ := dvd_of_pow_poly p hp a hA j _ hdiv
  have hajm : Polynomial.C (a j) * Polynomial.C (a j) ^ (p ^ j - 1) = (p : Polynomial A) := by
    rw [← pow_succ', Nat.sub_add_cancel hm1, ← Polynomial.C_pow, roots_pow hA.roots j,
      Polynomial.C_eq_natCast]
  have hpowh : h' ^ p ^ j = h' ^ (p ^ j - 1) * h' := by
    rw [← pow_succ, Nat.sub_add_cancel hm1]
  have hdm : (u - v) ^ (p ^ j - 1) * h' ^ (p ^ j - 1) =
      Polynomial.C (a j) ^ (p ^ j - 1) * d ^ (p ^ j - 1) := by
    rw [← mul_pow, ← mul_pow, hd]
  have hH : Polynomial.C (a j) * (Q * h.comp (Polynomial.X ^ p ^ j)) = (p : Polynomial A) *
      (d ^ (p ^ j - 1) * h' + Polynomial.C (a j) * (r2 * (h' ^ p ^ j + p * r1) +
        (u - v) ^ (p ^ j - 1) * r1)) := by
    rw [hr2, hr1]
    linear_combination (Polynomial.C (a j) * (u - v) ^ (p ^ j - 1)) * hpowh +
      (Polynomial.C (a j) * h') * hdm + (d ^ (p ^ j - 1) * h') * hajm
  rw [Ideal.mem_span_singleton', hfK]
  refine ⟨d ^ (p ^ j - 1) * h' + Polynomial.C (a j) * (r2 * (h' ^ p ^ j + p * r1) +
    (u - v) ^ (p ^ j - 1) * r1), poly_p_cancel p a hA _ _ ?_⟩
  linear_combination (-(u - v)) * hH + (-Polynomial.C (a j)) * hpq

end Torsion

/-- Step 2: the `p`-torsion of a chart is killed by every `a j` (cf. Bhatt, arXiv:1608.08882v2,
Lemma 2.6 in Remark 2.5; for the chart, cf. Scholze, arXiv:1111.4914v1, Lemma 6.4 (i)). -/
private theorem chart_torsion (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) (g : A)
    (hg : Roots p g b) (N : ℕ) (x : chartRing p N a b) (hx : (p : chartRing p N a b) * x = 0)
    (j : ℕ) : algebraMap A (chartRing p N a b) (a j) * x = 0 := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨K₁, -, q, hq⟩ := exists_polynomial p N a b P 0
  have hP : Ideal.Quotient.mk (chartIdeal p N a b) P = Ideal.Quotient.mk (chartIdeal p N a b)
      (Polynomial.aeval (X K₁ : MvPolynomial ℕ A) q) := by
    rw [hq, ← Ideal.Quotient.mkₐ_eq_mk A, Polynomial.aeval_algHom_apply]
  have hmem : (p : MvPolynomial ℕ A) * Polynomial.aeval (X K₁ : MvPolynomial ℕ A) q ∈
      chartIdeal p N a b := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← hP]
    exact hx
  obtain ⟨K₂, hK₂⟩ := (mem_eventualIdeal p N a b _).mp
    (chartIdeal_le_eventual p N a b hA.roots g hg hmem)
  have h1 := hK₂ (max K₂ K₁) (le_max_left _ _)
  rw [map_mul, map_natCast, evK_aeval] at h1
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp h1
  have h2 := torsion_level p hp a b hA g hg N (max K₂ K₁) j _ h (by rw [← hh, mul_comm])
  have h3 := aeval_mem_span p N a b _ _ h2
  rw [map_mul, Polynomial.aeval_C, aeval_comp_pow p N a b (Nat.le_add_right _ j),
    aeval_comp_pow p N a b (le_max_right K₂ K₁)] at h3
  rw [hq]
  exact h3

/-- The `p`-power torsion of a chart is killed by every `a j`. -/
private theorem chart_torsion_pow (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a)
    (g : A) (hg : Roots p g b) (N n : ℕ) (x : chartRing p N a b)
    (hx : (p : chartRing p N a b) ^ n * x = 0) (j : ℕ) :
    algebraMap A (chartRing p N a b) (a j) * x = 0 := by
  induction n generalizing x j with
  | zero =>
    rw [pow_zero, one_mul] at hx
    rw [hx, mul_zero]
  | succ n ih =>
    have h1 : ∀ i, (p : chartRing p N a b) * (algebraMap A _ (a i) * x) = 0 := fun i => by
      rw [mul_left_comm]
      exact ih _ (by rw [← mul_assoc, ← pow_succ]; exact hx) i
    obtain ⟨d, hd⟩ := roots_sq_dvd hp.two_le hA.roots j
    calc algebraMap A (chartRing p N a b) (a j) * x
        = algebraMap A _ d * (algebraMap A _ (a (j + 1)) * (algebraMap A _ (a (j + 1)) * x)) := by
          rw [hd, RingHom.map_mul, RingHom.map_pow]
          ring
      _ = 0 := by rw [chart_torsion p hp a b hA g hg N _ (h1 (j + 1)) (j + 1), mul_zero]

/-- Step 3, kernel: on `S_*`, `a 1` divides every element whose `p`-th power is divisible by
`p` (Scholze, arXiv:1111.4914v1, Lemma 5.6). -/
private theorem star_ker (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) (g : A)
    (hg : Roots p g b) (N : ℕ) (s : starSub p N a b hp.two_le hA.roots)
    (hs : (p : starSub p N a b hp.two_le hA.roots) ∣ s ^ p) :
    toStar p N a b hp.two_le hA.roots (algebraMap A _ (a 1)) ∣ s := by
  let φ := algebraMap (chartRing p N a b) (chartLoc p N a b)
  let α : ℕ → chartLoc p N a b := fun j => φ (algebraMap A _ (a j))
  have hα : ∀ j, α (j + 1) ^ p = α j := fun j => by
    change φ (algebraMap A _ (a (j + 1))) ^ p = φ (algebraMap A _ (a j))
    rw [← RingHom.map_pow, ← RingHom.map_pow, hA.roots.succ]
  have hp1 : α 1 ^ p = (p : chartLoc p N a b) := by
    rw [hα 0]
    change φ (algebraMap A _ (a 0)) = _
    rw [hA.roots.zero, map_natCast (algebraMap A (chartRing p N a b)), map_natCast φ]
  have hpu : IsUnit (p : chartLoc p N a b) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := chartLoc p N a b)
      (p : chartRing p N a b)
    rwa [map_natCast φ] at h
  have hu : IsUnit (α 1) := (isUnit_pow_iff hp.ne_zero).mp (hp1 ▸ hpu)
  obtain ⟨y, hy⟩ := hs
  have hy' : (s : chartLoc p N a b) ^ p = (p : chartLoc p N a b) * (y : chartLoc p N a b) := by
    rw [← Subring.coe_pow, hy, Subring.coe_mul, Subring.coe_natCast]
  let q : chartLoc p N a b := (s : chartLoc p N a b) * ↑hu.unit⁻¹
  have hq : α 1 * q = s := by
    change α 1 * ((s : chartLoc p N a b) * ↑hu.unit⁻¹) = s
    rw [mul_comm, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hqS : q ∈ starSub p N a b hp.two_le hA.roots := by
    refine (mem_starSub p N a b hp.two_le hA.roots q).mpr fun j => ?_
    obtain ⟨w, hw⟩ := (mem_starSub p N a b hp.two_le hA.roots s).mp s.2 (j + 1)
    obtain ⟨v, hv⟩ := (mem_starSub p N a b hp.two_le hA.roots y).mp y.2 j
    have htor : φ (w ^ p - (p : chartRing p N a b) * v) = 0 := by
      rw [RingHom.map_sub, RingHom.map_pow, hw, RingHom.map_mul, hv, map_natCast φ, mul_pow]
      change α (j + 1) ^ p * (s : chartLoc p N a b) ^ p - _ * (α j * _) = 0
      rw [hα, hy']
      ring
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (p : chartRing p N a b)) (chartLoc p N a b) _).mp htor
    have h0 := chart_torsion_pow p hp a b hA g hg N n _ hn j
    have hdiv : (p : chartRing p N a b) ∣ (algebraMap A _ (a (j + 1)) * w) ^ p := by
      refine ⟨algebraMap A _ (a j) * v, ?_⟩
      rw [mul_pow, ← RingHom.map_pow, hA.roots.succ]
      linear_combination h0
    obtain ⟨u, hu'⟩ := chart_frobenius_ker p hp a b hA g hg N _ hdiv
    obtain ⟨d, hd⟩ := roots_sq_dvd hp.two_le hA.roots j
    have hφu : φ u = α (j + 1) ^ 2 * q := by
      have h1 := congrArg φ hu'
      rw [RingHom.map_mul, RingHom.map_mul, hw, ← hq] at h1
      apply hu.mul_left_cancel
      change α 1 * φ u = α 1 * (α (j + 1) ^ 2 * q)
      rw [← h1]
      change α (j + 1) * (α (j + 1) * (α 1 * q)) = α 1 * (α (j + 1) ^ 2 * q)
      ring
    refine ⟨algebraMap A _ d * u, ?_⟩
    rw [RingHom.map_mul, hφu]
    change φ (algebraMap A _ d) * (α (j + 1) ^ 2 * q) = φ (algebraMap A _ (a j)) * q
    rw [hd, RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, RingHom.map_pow]
    change φ (algebraMap A _ d) * (α (j + 1) ^ 2 * q) = α (j + 1) ^ 2 * φ (algebraMap A _ d) * q
    ring
  refine ⟨⟨q, hqS⟩, Subtype.ext ?_⟩
  rw [Subring.coe_mul]
  change (s : chartLoc p N a b) = α 1 * q
  exact hq.symm

private theorem alpha_isUnit (p N : ℕ) (hp : p.Prime) (a b : ℕ → A) (ha : Roots p (p : A) a)
    (j : ℕ) :
    IsUnit (algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a j))) := by
  have h : algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a j)) ^ (p ^ j) =
      (p : chartLoc p N a b) := by
    rw [← RingHom.map_pow, ← RingHom.map_pow, roots_pow ha j,
      map_natCast (algebraMap A (chartRing p N a b)),
      map_natCast (algebraMap (chartRing p N a b) (chartLoc p N a b))]
  have hpu := IsLocalization.Away.algebraMap_isUnit (S := chartLoc p N a b)
    (p : chartRing p N a b)
  rw [map_natCast (algebraMap (chartRing p N a b) (chartLoc p N a b))] at hpu
  exact (isUnit_pow_iff (pow_ne_zero j hp.ne_zero)).mp (h ▸ hpu)

private theorem alpha_one_pow (p N : ℕ) (a b : ℕ → A) (ha : Roots p (p : A) a) :
    algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) ^ p =
      (p : chartLoc p N a b) := by
  rw [← RingHom.map_pow, ← RingHom.map_pow, (ha.succ 0).trans ha.zero,
    map_natCast (algebraMap A (chartRing p N a b)),
    map_natCast (algebraMap (chartRing p N a b) (chartLoc p N a b))]

/-- `S_*` is closed under `p`-th roots in `R[1/p]` (Scholze, arXiv:1111.4914v1, Lemma 5.7). -/
private theorem star_root (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) (g : A)
    (hg : Roots p g b) (N : ℕ) (x : chartLoc p N a b)
    (hx : x ^ p ∈ starSub p N a b hp.two_le hA.roots) :
    x ∈ starSub p N a b hp.two_le hA.roots := by
  have hu := alpha_isUnit p N hp a b hA.roots 1
  have hp1 := alpha_one_pow p N a b hA.roots
  have hφS : ∀ r, algebraMap (chartRing p N a b) (chartLoc p N a b) r ∈
      starSub p N a b hp.two_le hA.roots := fun r => (toStar p N a b hp.two_le hA.roots r).2
  have key : ∀ k, algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) ^ k * x ∈
      starSub p N a b hp.two_le hA.roots → x ∈ starSub p N a b hp.two_le hA.roots := by
    intro k
    induction k with
    | zero =>
      intro h
      rwa [pow_zero, one_mul] at h
    | succ k ih =>
      intro hk
      apply ih
      have hdiv : (p : starSub p N a b hp.two_le hA.roots) ∣
          (⟨_, hk⟩ : starSub p N a b hp.two_le hA.roots) ^ p := by
        refine ⟨⟨algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) ^
          (k * p) * x ^ p, mul_mem (pow_mem (hφS _) _) hx⟩, Subtype.ext ?_⟩
        rw [Subring.coe_pow, Subring.coe_mul, Subring.coe_natCast]
        change (algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) ^ (k + 1) *
          x) ^ p = (p : chartLoc p N a b) * (algebraMap (chartRing p N a b) (chartLoc p N a b)
            (algebraMap A _ (a 1)) ^ (k * p) * x ^ p)
        rw [← hp1, mul_pow, ← pow_mul]
        ring
      obtain ⟨q, hq⟩ := star_ker p hp a b hA g hg N _ hdiv
      have h1 := congrArg Subtype.val hq
      rw [Subring.coe_mul] at h1
      change algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) ^ (k + 1) *
        x = algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) * q at h1
      have h2 : algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) *
          (algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) ^ k * x) =
          algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) * q := by
        rw [← h1]
        ring
      rw [hu.mul_left_cancel h2]
      exact q.2
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ :=
    IsLocalization.surj (Submonoid.powers (p : chartRing p N a b)) x
  apply key (p * n)
  have hr' : algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) ^ (p * n) *
      x = algebraMap (chartRing p N a b) (chartLoc p N a b) r := by
    rw [pow_mul, hp1, mul_comm, ← map_natCast (algebraMap (chartRing p N a b) (chartLoc p N a b)) p,
      ← RingHom.map_pow]
    exact hr
  rw [hr']
  exact hφS r

/-- One round of approximation of Frobenius on `S_*`. -/
private theorem star_round (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) (g : A)
    (hg : Roots p g b) (N : ℕ) (x : starSub p N a b hp.two_le hA.roots) :
    ∃ z e : starSub p N a b hp.two_le hA.roots,
      z ^ p = x + toStar p N a b hp.two_le hA.roots (algebraMap A _ (a 1)) ^ (p - 1) * e := by
  obtain ⟨r, hr⟩ := (mem_starSub p N a b hp.two_le hA.roots x).mp x.2 1
  obtain ⟨y, d, hd⟩ := chart_frobenius_surj p hp a b hA N r
  have hu1 := alpha_isUnit p N hp a b hA.roots 1
  have hu2 := alpha_isUnit p N hp a b hA.roots 2
  have hp1 := alpha_one_pow p N a b hA.roots
  have hα21 : algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 2)) ^ p =
      algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) := by
    rw [← RingHom.map_pow, ← RingHom.map_pow, hA.roots.succ]
  have hφS : ∀ r, algebraMap (chartRing p N a b) (chartLoc p N a b) r ∈
      starSub p N a b hp.two_le hA.roots := fun r => (toStar p N a b hp.two_le hA.roots r).2
  let z : chartLoc p N a b := algebraMap (chartRing p N a b) (chartLoc p N a b) y * ↑hu2.unit⁻¹
  have hz : z ^ p = (x : chartLoc p N a b) +
      algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) ^ (p - 1) *
        -(algebraMap (chartRing p N a b) (chartLoc p N a b) d) := by
    apply hu1.mul_left_cancel
    have hd' : algebraMap (chartRing p N a b) (chartLoc p N a b) r -
        algebraMap (chartRing p N a b) (chartLoc p N a b) y ^ p =
          (p : chartLoc p N a b) * algebraMap (chartRing p N a b) (chartLoc p N a b) d := by
      rw [← RingHom.map_pow, ← RingHom.map_sub, hd, RingHom.map_mul,
        map_natCast (algebraMap (chartRing p N a b) (chartLoc p N a b))]
    have hinv := IsUnit.mul_val_inv hu2
    have hpα : (p : chartLoc p N a b) =
        algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) *
          algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le, hp1]
    calc algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 1)) * z ^ p
        = (algebraMap (chartRing p N a b) (chartLoc p N a b) (algebraMap A _ (a 2)) *
            ↑hu2.unit⁻¹) ^ p * algebraMap (chartRing p N a b) (chartLoc p N a b) y ^ p := by
          change _ * (algebraMap (chartRing p N a b) (chartLoc p N a b) y * ↑hu2.unit⁻¹) ^ p = _
          rw [← hα21]
          ring
      _ = algebraMap (chartRing p N a b) (chartLoc p N a b) y ^ p := by
          rw [hinv, one_pow, one_mul]
      _ = _ := by
          linear_combination -hd' + hr -
            (algebraMap (chartRing p N a b) (chartLoc p N a b) d) * hpα
  have hzS : z ∈ starSub p N a b hp.two_le hA.roots :=
    star_root p hp a b hA g hg N z (by
      rw [hz]
      exact add_mem x.2 (mul_mem (pow_mem (hφS _) _) (neg_mem (hφS d))))
  refine ⟨⟨z, hzS⟩, -toStar p N a b hp.two_le hA.roots d, Subtype.ext ?_⟩
  rw [Subring.coe_pow, Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_neg]
  exact hz

/-- Step 3, Frobenius: Frobenius is surjective modulo `p` on `S_*` (Scholze, arXiv:1111.4914v1,
Lemma 5.6). -/
private theorem star_surj (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a) (g : A)
    (hg : Roots p g b) (N : ℕ) (s : starSub p N a b hp.two_le hA.roots) :
    ∃ t, (p : starSub p N a b hp.two_le hA.roots) ∣ s - t ^ p := by
  obtain ⟨z, e, hz⟩ := star_round p hp a b hA g hg N s
  obtain ⟨z', e', hz'⟩ := star_round p hp a b hA g hg N e
  let c1 := toStar p N a b hp.two_le hA.roots (algebraMap A _ (a 1))
  let c2 := toStar p N a b hp.two_le hA.roots (algebraMap A _ (a 2))
  have hc1 : c1 ^ p = (p : starSub p N a b hp.two_le hA.roots) := by
    change toStar p N a b hp.two_le hA.roots (algebraMap A _ (a 1)) ^ p = _
    rw [← RingHom.map_pow, ← RingHom.map_pow, (hA.roots.succ 0).trans hA.roots.zero,
      map_natCast (algebraMap A (chartRing p N a b)),
      map_natCast (toStar p N a b hp.two_le hA.roots)]
  have hc2 : c2 ^ p = c1 := by
    change toStar p N a b hp.two_le hA.roots (algebraMap A _ (a 2)) ^ p = _
    rw [← RingHom.map_pow, ← RingHom.map_pow, hA.roots.succ]
  set w := c2 ^ (p - 1) * z' with hwdef
  obtain ⟨t, ht⟩ := exists_add_pow_prime_eq hp (z - w) w
  rw [sub_add_cancel] at ht
  have hw : w ^ p = c1 ^ (p - 1) * z' ^ p := by
    rw [hwdef, mul_pow, ← pow_mul, mul_comm (p - 1) p, pow_mul, hc2]
  have hc : c1 ^ (p - 1) * c1 ^ (p - 1) =
      (p : starSub p N a b hp.two_le hA.roots) * c1 ^ (p - 2) := by
    rw [← pow_add, ← hc1, ← pow_add]
    congr 1
    have := hp.two_le
    omega
  refine ⟨z - w, (z - w) * w * t + c1 ^ (p - 2) * e', ?_⟩
  linear_combination -hz + ht + hw + c1 ^ (p - 1) * hz' + e' * hc

/-- `p` is regular on the completion of `S_*`. -/
private theorem starC_regular (p N : ℕ) (a b : ℕ → A) (hp : 2 ≤ p) (ha : Roots p (p : A) a) :
    IsRegular (p : starC p N a b hp ha) := by
  let I : Ideal (starSub p N a b hp ha) := Ideal.span {(p : starSub p N a b hp ha)}
  have fg : I.FG := Submodule.fg_span_singleton _
  have hpu : IsUnit (p : chartLoc p N a b) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := chartLoc p N a b)
      (p : chartRing p N a b)
    rwa [map_natCast (algebraMap (chartRing p N a b) (chartLoc p N a b))] at h
  have hcancel : ∀ s t : starSub p N a b hp ha,
      (p : starSub p N a b hp ha) * s = p * t → s = t := by
    intro s t h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    rw [Subring.coe_mul, Subring.coe_mul, Subring.coe_natCast] at h'
    exact hpu.mul_left_cancel h'
  refine isLeftRegular_iff_isRegular.mp (isLeftRegular_iff.mpr
    (IsSMulRegular.of_right_eq_zero_of_smul fun x hx => ?_))
  have hH := (AdicCompletion.isAdicComplete_self I fg).toIsHausdorff
  refine hH.haus x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
  obtain ⟨s, y, hy, rfl⟩ := AdicCompletion.exists_eq_algebraMap_add I fg (n + 1) x
  have h1 : algebraMap (starSub p N a b hp ha) (starC p N a b hp ha)
      ((p : starSub p N a b hp ha) * s) = -((p : starC p N a b hp ha) * y) := by
    rw [map_mul, map_natCast]
    rw [smul_eq_mul, mul_add] at hx
    linear_combination hx
  have h2 : algebraMap (starSub p N a b hp ha) (starC p N a b hp ha)
      ((p : starSub p N a b hp ha) * s) ∈
        (I ^ (n + 1)).map (algebraMap (starSub p N a b hp ha) (starC p N a b hp ha)) := by
    rw [h1]
    exact neg_mem (Ideal.mul_mem_left _ _ hy)
  rw [← AdicCompletion.ker_evalₐ_eq_map_pow I fg (n + 1), RingHom.mem_ker,
    AdicCompletion.evalₐ_algebraMap, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h2
  obtain ⟨u, hu⟩ := h2
  have hs : s = (p : starSub p N a b hp ha) ^ n * u := hcancel _ _ (by rw [hu]; ring)
  refine add_mem (Ideal.mem_map_of_mem _ ?_) (Ideal.map_mono (Ideal.pow_le_pow_right n.le_succ) hy)
  rw [hs, Ideal.span_singleton_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- Step 3: the completion of `S_*` is perfectoid (Scholze, arXiv:1111.4914v1, Lemma 5.6). -/
private theorem starC_perfectoid (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a)
    (g : A) (hg : Roots p g b) (N : ℕ) :
    Perfectoid p (fun j => starMap p N a b hp.two_le hA.roots (algebraMap A _ (a j))) := by
  set S := starSub p N a b hp.two_le hA.roots
  let c : ℕ → S := fun j => toStar p N a b hp.two_le hA.roots (algebraMap A _ (a j))
  have hc : Roots p (p : S) c := by
    refine ⟨?_, fun i => ?_⟩
    · change toStar p N a b hp.two_le hA.roots (algebraMap A _ (a 0)) = (p : S)
      rw [hA.roots.zero, map_natCast (algebraMap A (chartRing p N a b)),
        map_natCast (toStar p N a b hp.two_le hA.roots)]
    · change toStar p N a b hp.two_le hA.roots (algebraMap A _ (a (i + 1))) ^ p =
        toStar p N a b hp.two_le hA.roots (algebraMap A _ (a i))
      rw [← RingHom.map_pow, ← RingHom.map_pow, hA.roots.succ]
  have hd : c 1 ∣ (p : S) := by
    rw [← hc.zero, ← hc.succ 0]
    exact dvd_pow_self _ hp.ne_zero
  obtain ⟨hcomp, hsurj, hker⟩ := completion_surj_ker p (c 1) hd
    (star_surj p hp a b hA g hg N) (star_ker p hp a b hA g hg N)
  refine ⟨⟨?_, fun i => ?_⟩, starC_regular p N a b hp.two_le hA.roots, hcomp, hsurj, hker⟩
  · change algebraMap S (starC p N a b hp.two_le hA.roots) (c 0) = _
    rw [hc.zero, map_natCast]
  · change algebraMap S (starC p N a b hp.two_le hA.roots) (c (i + 1)) ^ p =
      algebraMap S (starC p N a b hp.two_le hA.roots) (c i)
    rw [← map_pow, hc.succ]

/-- Step 4: the map from the chart to the completion of `S_*` is almost injective modulo
`p ^ m`. -/
private theorem starMap_almost_injective (p : ℕ) (hp : p.Prime) (a b : ℕ → A)
    (hA : Perfectoid p a) (g : A) (hg : Roots p g b) (N m : ℕ) (w : chartRing p N a b)
    (hw : starMap p N a b hp.two_le hA.roots w ∈
      Ideal.span {((p : starC p N a b hp.two_le hA.roots)) ^ m}) (j : ℕ) :
    a j • w ∈ Ideal.span {((p : chartRing p N a b)) ^ m} := by
  set S := starSub p N a b hp.two_le hA.roots
  let I : Ideal S := Ideal.span {(p : S)}
  have hmap : (I ^ m).map (algebraMap S (starC p N a b hp.two_le hA.roots)) =
      Ideal.span {((p : starC p N a b hp.two_le hA.roots)) ^ m} := by
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have hw' : algebraMap S (starC p N a b hp.two_le hA.roots) (toStar p N a b hp.two_le hA.roots w)
      ∈ (I ^ m).map (algebraMap S (starC p N a b hp.two_le hA.roots)) := by
    rw [hmap]
    exact hw
  rw [← AdicCompletion.ker_evalₐ_eq_map_pow I (Submodule.fg_span_singleton _) m,
    RingHom.mem_ker, AdicCompletion.evalₐ_algebraMap, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hw'
  obtain ⟨t, ht⟩ := hw'
  obtain ⟨z, hz⟩ := (mem_starSub p N a b hp.two_le hA.roots t).mp t.2 (j + 1)
  have ht' : algebraMap (chartRing p N a b) (chartLoc p N a b) w =
      (t : chartLoc p N a b) * (p : chartLoc p N a b) ^ m := by
    change ((toStar p N a b hp.two_le hA.roots w : S) : chartLoc p N a b) = _
    rw [← ht, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
  have hL : algebraMap (chartRing p N a b) (chartLoc p N a b)
      (algebraMap A _ (a (j + 1)) * w - (p : chartRing p N a b) ^ m * z) = 0 := by
    rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_mul, ht', RingHom.map_pow, hz,
      map_natCast (algebraMap (chartRing p N a b) (chartLoc p N a b)) p]
    ring
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (p : chartRing p N a b)) (chartLoc p N a b) _).mp hL
  have h0 := chart_torsion_pow p hp a b hA g hg N n _ hn (j + 1)
  obtain ⟨d, hd⟩ := roots_sq_dvd hp.two_le hA.roots j
  rw [Ideal.mem_span_singleton]
  refine ⟨algebraMap A _ d * (algebraMap A _ (a (j + 1)) * z), ?_⟩
  rw [chart_smul, hd, RingHom.map_mul, RingHom.map_pow]
  linear_combination (algebraMap A (chartRing p N a b) d) * h0

/-- Step 4: the map from the chart to the completion of `S_*` is almost surjective modulo
`p ^ m`. -/
private theorem starMap_almost_surjective (p N : ℕ) (a b : ℕ → A) (hp : 2 ≤ p)
    (ha : Roots p (p : A) a) (m : ℕ) (y : starC p N a b hp ha) (j : ℕ) :
    ∃ z, starMap p N a b hp ha (algebraMap A _ (a j)) * y - starMap p N a b hp ha z ∈
      Ideal.span {((p : starC p N a b hp ha)) ^ m} := by
  let I : Ideal (starSub p N a b hp ha) := Ideal.span {(p : starSub p N a b hp ha)}
  obtain ⟨s, e, he, rfl⟩ := AdicCompletion.exists_eq_algebraMap_add I
    (Submodule.fg_span_singleton _) m y
  obtain ⟨z, hz⟩ := (mem_starSub p N a b hp ha s).mp s.2 j
  refine ⟨z, ?_⟩
  have hs : toStar p N a b hp ha (algebraMap A _ (a j)) * s = toStar p N a b hp ha z :=
    Subtype.ext hz.symm
  have hmap : (I ^ m).map (algebraMap (starSub p N a b hp ha) (starC p N a b hp ha)) =
      Ideal.span {((p : starC p N a b hp ha)) ^ m} := by
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  rw [hmap] at he
  have key : starMap p N a b hp ha (algebraMap A _ (a j)) *
      algebraMap (starSub p N a b hp ha) (starC p N a b hp ha) s = starMap p N a b hp ha z := by
    change algebraMap (starSub p N a b hp ha) (starC p N a b hp ha)
        (toStar p N a b hp ha (algebraMap A _ (a j))) *
          algebraMap (starSub p N a b hp ha) (starC p N a b hp ha) s =
      algebraMap (starSub p N a b hp ha) (starC p N a b hp ha) (toStar p N a b hp ha z)
    rw [← RingHom.map_mul, hs]
  have e2 : starMap p N a b hp ha (algebraMap A _ (a j)) *
      (algebraMap (starSub p N a b hp ha) (starC p N a b hp ha) s + e) -
        starMap p N a b hp ha z = starMap p N a b hp ha (algebraMap A _ (a j)) * e := by
    rw [mul_add, key]
    ring
  rw [e2]
  exact Ideal.mul_mem_left _ _ he

end Star

/-- A perfectoid `A`-algebra `C` receiving the chart of level `N`, such that the chart map is
injective and surjective modulo `p ^ m` up to multiplication by every `a j` (after Scholze,
*Perfectoid spaces*, arXiv:1111.4914v1, Lemmas 5.6 and 6.4 and Theorem 6.3). -/
private theorem perfectoid_chart (p : ℕ) (hp : p.Prime) (a b : ℕ → A) (hA : Perfectoid p a)
    (g : A) (hg : Roots p g b) (N m : ℕ) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (ι : chartRing p N a b →ₐ[A] C),
      Perfectoid p (algebraMap A C ∘ a) ∧
      (∀ w, ι w ∈ Ideal.span {((p : C)) ^ m} → ∀ j,
        a j • w ∈ Ideal.span {((p : chartRing p N a b)) ^ m}) ∧
      ∀ y : C, ∀ j, ∃ z, a j • y - ι z ∈ Ideal.span {((p : C)) ^ m} := by
  let φ := starMap p N a b hp.two_le hA.roots
  let : Algebra A (starC p N a b hp.two_le hA.roots) := (φ.comp (algebraMap A _)).toAlgebra
  let ι : chartRing p N a b →ₐ[A] starC p N a b hp.two_le hA.roots :=
    { φ with commutes' := fun _ => rfl }
  refine ⟨starC p N a b hp.two_le hA.roots, inferInstance, inferInstance, ι,
    starC_perfectoid p hp a b hA g hg N, fun w hw j =>
      starMap_almost_injective p hp a b hA g hg N m w hw j, fun y j => ?_⟩
  obtain ⟨z, hz⟩ := starMap_almost_surjective p N a b hp.two_le hA.roots m y j
  exact ⟨z, by rw [Algebra.smul_def]; exact hz⟩

/-- Quantitative Riemann extension (cf. Bhatt, arXiv:1608.08882v2, Theorem 4.2, Remark 4.4). -/
public theorem chart_bounds (A : Type u) [CommRing A] (p : ℕ) (hp : p.Prime)
    (a b : ℕ → A) (hA : Perfectoid p a) (g : A) (hg : Roots p g b) (k m : ℕ) :
    ∃ (C D : Type u) (_ : CommRing C) (_ : CommRing D) (_ : Algebra A C) (_ : Algebra A D)
      (t : C →ₐ[A] D), Perfectoid p (algebraMap A C ∘ a) ∧
      (∃ n : ℕ, algebraMap A C g ∣ (p : C) ^ n) ∧
      (∀ x : A, algebraMap A (modP D p m) x = 0 → red p m ((a k * b k) * x) = 0) ∧
      ∀ y : C, ∃ x : A, (a k * b k) • red p m (t y) = algebraMap A (modP D p m) x := by
  obtain ⟨C, _, _, ι, hC, hinj, hsurj⟩ := perfectoid_chart p hp a b hA g hg (m * p ^ k) m
  refine ⟨C, C, inferInstance, inferInstance, inferInstance, inferInstance, AlgHom.id A C, hC,
    ⟨m * p ^ k, ?_⟩, fun x hx => ?_, fun y => ?_⟩
  · have h := congrArg ι (mk_X_mul p (m * p ^ k) a b 0)
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, hg.zero, hA.roots.zero,
      map_natCast] at h
    exact ⟨ι (Ideal.Quotient.mk _ (X 0)), by rw [← h, mul_comm]⟩
  · refine chart_kernel p hp a b hA g hg k m x (hinj _ ?_ k)
    rw [AlgHom.commutes]
    rw [← Ideal.Quotient.mk_algebraMap] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  · obtain ⟨z, hz⟩ := hsurj y (k + 1)
    obtain ⟨x, hx⟩ := chart_cokernel p a b hA.roots g hg (m * p ^ k) k m (by rw [mul_comm]) z
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hx
    have h1 : red p m (a (k + 1) • y) = red p m (ι z) := Ideal.Quotient.eq.mpr hz
    have e := congrArg ι hv
    rw [map_sub, map_smul, AlgHom.commutes, map_mul, map_pow, map_natCast] at e
    have h2 : red p m (b k • ι z) = red p m (algebraMap A C x) := Ideal.Quotient.eq.mpr (by
      rw [e]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    rw [Algebra.smul_def, map_mul, Ideal.Quotient.mk_algebraMap] at h1 h2
    rw [Ideal.Quotient.mk_algebraMap] at h2
    have ha : a k * b k = a (k + 1) ^ (p - 1) * b k * a (k + 1) := by
      rw [← hA.roots.succ k, mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    refine ⟨a (k + 1) ^ (p - 1) * x, ?_⟩
    change (a k * b k) • red p m y = _
    rw [Algebra.smul_def, ha, map_mul, map_mul, map_mul, map_pow]
    linear_combination (algebraMap A (modP C p m) (a (k + 1)) ^ (p - 1) *
      algebraMap A (modP C p m) (b k)) * h1 + algebraMap A (modP C p m) (a (k + 1)) ^ (p - 1) * h2

end DirectSummandAux.Internal
