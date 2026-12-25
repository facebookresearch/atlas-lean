/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MockThetaCoefficients
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct

/-!
# The coefficients of `q^{6n+5}` in the mock theta function `v(q)` are divisible by 3

Let $P_v(n)$ be the coefficient of $q^n$ in the eighth-order mock theta function
$v(q) = \sum_{n \ge 0} q^{(n+1)^2} (-q; q^2)_n / (q; q^2)_{n+1}$. This module proves
`mockThetaV_coeff_six_mul_add_five_mod_three`: $P_v(6n+5) \equiv 0 \pmod 3$ for every
$n \ge 0$, together with the sign-difference identity
`qEulerProduct_mul_mockThetaV_sub_rescale`.

The proof is self-contained and uses formal power series only.

* The terms of $v(q)$ and $v(-q)$ combine into the bilateral series
  $v(q) - v(-q) = q S(q)$, $S(q) = \sum_{n \in \mathbb{Z}} q^{n^2+2n} (-q;q^2)_n / (q;q^2)_{n+1}$,
  so $2 P_v(2m+1)$ is the coefficient of $q^{2m}$ in $S$.
* Each infinite product $\prod_{k \ge 0} (1 + \varepsilon q^{a+ck})$ is handled through its Euler
  series $\sum_t \varepsilon^t q^{c t(t-1)/2 + a t} / (q^c;q^c)_t$; product identities between
  these series follow from the recursion in $a$ and a uniqueness principle.
* Multiplying each term of $S$ by $(q;q^2)_\infty (-q;q^2)_\infty$ gives a product of two
  Euler-type series; regrouping the resulting triple series and evaluating
  $\sum_{i+k=N} (-1)^k / ((q^2;q^2)_i (q^2;q^2)_k)$ gives
  $S(q) (q;q^2)_\infty (-q;q^2)_\infty = (-q^4;q^4)_\infty \sum_{B \in \mathbb{Z}} q^{2B^2+2B}$.
* The Jacobi triple product at $z = q^d$, proved from Euler's identities and a Durfee-type
  identity, gives $\sum_{B \in \mathbb{Z}} q^{d(B^2+B)} = 2 (-q^{2d};q^{2d})_\infty^2
  (q^{2d};q^{2d})_\infty$, and hence $S(q) = (-q^4;q^4)_\infty^3 \sum_{B \in \mathbb{Z}} q^{B^2+B}$.
* Modulo 3 the cube is a series in $q^{12}$, while $B^2+B \not\equiv 4 \pmod 6$.

## References

* Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock Theta
  Functions*, INTEGERS 25 (2025), Article A72, Theorem 2 (i).
-/

open PowerSeries Function

namespace MetaMathlibExt

@[expose] public section

namespace mockThetaV_coeff_six_mul_add_five_mod_three

/-- Coefficientwise finiteness of a family of power series. -/
private def CF {ι : Type*} (f : ι → ℤ⟦X⟧) : Prop := ∀ m, HasFiniteSupport fun i => coeff m (f i)

/-- The coefficientwise sum of a family of power series. -/
private noncomputable def ssum {ι : Type*} (f : ι → ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m => ∑ᶠ i, coeff m (f i)

private theorem coeff_ssum {ι : Type*} (f : ι → ℤ⟦X⟧) (m : ℕ) :
    coeff m (ssum f) = ∑ᶠ i, coeff m (f i) := by
  simp [ssum]

private theorem ssum_congr {ι : Type*} {f g : ι → ℤ⟦X⟧} (h : ∀ i, f i = g i) : ssum f = ssum g :=
  congrArg ssum (funext h)

private theorem ssum_comp_equiv {ι κ : Type*} (e : κ ≃ ι) (f : ι → ℤ⟦X⟧) :
    ssum (fun j => f (e j)) = ssum f := by
  ext m
  simp only [coeff_ssum]
  exact finsum_comp_equiv e (f := fun i => coeff m (f i))

private theorem mul_ssum {ι : Type*} (c : ℤ⟦X⟧) {f : ι → ℤ⟦X⟧} (hf : CF f) :
    c * ssum f = ssum (fun i => c * f i) := by
  ext m
  rw [PowerSeries.coeff_mul, coeff_ssum]
  simp_rw [coeff_ssum, mul_finsum, PowerSeries.coeff_mul]
  rw [sum_finsum_comm]
  intro p _
  exact Set.Finite.subset (hf p.2) (fun i hi => by
    simp only [mem_support] at hi ⊢
    intro h
    apply hi
    simp [h])

private theorem ssum_mul {ι : Type*} (c : ℤ⟦X⟧) {f : ι → ℤ⟦X⟧} (hf : CF f) :
    ssum f * c = ssum (fun i => f i * c) := by
  rw [mul_comm, mul_ssum c hf]
  exact ssum_congr fun i => mul_comm _ _

private theorem ssum_curry {ι κ : Type*} (F : ι × κ → ℤ⟦X⟧) (hF : CF F) :
    ssum F = ssum (fun i => ssum (fun j => F (i, j))) := by
  ext m
  simp only [coeff_ssum]
  exact finsum_curry _ (hF m)

private theorem cf_of_dvd {ι : Type*} {f : ι → ℤ⟦X⟧} (e : ι → ℕ) (he : ∀ m, {i | e i ≤ m}.Finite)
    (hd : ∀ i, X ^ e i ∣ f i) : CF f := by
  intro m
  apply (he m).subset
  intro i hi
  by_contra h
  simp only [Set.mem_ofPred_eq, not_le] at h
  obtain ⟨g, hg⟩ := hd i
  apply hi
  simp [hg, coeff_X_pow_mul', h.not_ge]

private theorem cf_curry {ι κ : Type*} {F : ι × κ → ℤ⟦X⟧} (hF : CF F) (i : ι) :
    CF (fun j => F (i, j)) := by
  intro m
  exact Set.Finite.preimage (f := fun j => (i, j)) (fun a _ b _ h => by simpa using h) (hF m)

private theorem cf_ssum_curry {ι κ : Type*} {F : ι × κ → ℤ⟦X⟧} (hF : CF F) :
    CF (fun i => ssum (fun j => F (i, j))) := by
  classical
  intro m
  have h1 : HasFiniteSupport fun i => ∑ᶠ j, coeff m (F (i, j)) := by
    apply ((hF m).toFinset.image Prod.fst).finite_toSet.subset
    intro i hi
    by_contra hni
    apply hi
    apply finsum_eq_zero_of_forall_eq_zero
    intro j
    by_contra hj
    have hmem : (i, j) ∈ (hF m).toFinset := (hF m).mem_toFinset.mpr hj
    exact hni (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hmem))
  simpa [coeff_ssum] using h1

private theorem ssum_mul_ssum {ι κ : Type*} {f : ι → ℤ⟦X⟧} {g : κ → ℤ⟦X⟧} (hf : CF f) (hg : CF g)
    (hfg : CF (fun p : ι × κ => f p.1 * g p.2)) :
    ssum f * ssum g = ssum (fun p : ι × κ => f p.1 * g p.2) := by
  rw [ssum_curry _ hfg]
  rw [ssum_mul _ hf]
  exact ssum_congr fun i => mul_ssum _ hg

private theorem sublevel_nat {e : ℕ → ℕ} (h : ∀ t, t ≤ e t + 1) (m : ℕ) : {t | e t ≤ m}.Finite := by
  apply (Finset.range (m + 2)).finite_toSet.subset
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  simp only [Finset.coe_range, Set.mem_Iio]
  have := h t
  omega

private theorem sublevel_prod {ι κ : Type*} {e₁ : ι → ℕ} {e₂ : κ → ℕ}
    (h₁ : ∀ m, {i | e₁ i ≤ m}.Finite)
    (h₂ : ∀ m, {j | e₂ j ≤ m}.Finite) (m : ℕ) : {p : ι × κ | e₁ p.1 + e₂ p.2 ≤ m}.Finite := by
  apply ((h₁ m).prod (h₂ m)).subset
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  exact ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩

/-- `finsum` over `ℕ` peeling off the first term. -/
private theorem finsum_nat_eq_zero_add {h : ℕ → ℤ} (hh : HasFiniteSupport h) :
    ∑ᶠ t, h t = h 0 + ∑ᶠ t, h (t + 1) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ t, N ≤ t → h t = 0 := by
    obtain ⟨N, hN⟩ := hh.bddAbove
    exact ⟨N + 1, fun t ht => by
      by_contra h0
      have := hN (show t ∈ support h from h0)
      omega⟩
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 1)),
    finsum_eq_sum_of_support_subset (s := Finset.range N), Finset.sum_range_succ']
  · ring
  · intro t ht
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact ht (hN _ (by omega))
  · intro t ht
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact ht (hN _ (by omega))

/-! ### Finite `q`-Pochhammer symbols and their inverses -/

/-- `(q^c; q^c)_t`. -/
private noncomputable def qp (c t : ℕ) : ℤ⟦X⟧ := ∏ k ∈ Finset.range t, (1 - X ^ (c * (k + 1)))

/-- `1 / (q^c; q^c)_t`. -/
private noncomputable def iqp (c t : ℕ) : ℤ⟦X⟧ := invOfUnit (qp c t) 1

private theorem constantCoeff_qp {c : ℕ} (hc : 1 ≤ c) (t : ℕ) : constantCoeff (qp c t) = 1 := by
  simp only [qp, map_prod, map_sub, map_one, map_pow, constantCoeff_X]
  apply Finset.prod_eq_one
  intro k _
  rw [zero_pow (by positivity), sub_zero]

private theorem qp_mul_iqp {c : ℕ} (hc : 1 ≤ c) (t : ℕ) : qp c t * iqp c t = 1 :=
  mul_invOfUnit _ _ (by simp [constantCoeff_qp hc])

private theorem iqp_zero (c : ℕ) : iqp c 0 = 1 := by
  have h := mul_invOfUnit (qp c 0) 1 (by simp [qp])
  simpa [qp, iqp] using h

private theorem iqp_succ {c : ℕ} (hc : 1 ≤ c) (t : ℕ) :
    iqp c (t + 1) * (1 - X ^ (c * (t + 1))) = iqp c t := by
  have h1 := qp_mul_iqp hc t
  have h2 := qp_mul_iqp hc (t + 1)
  have h3 : qp c (t + 1) = qp c t * (1 - X ^ (c * (t + 1))) := Finset.prod_range_succ _ _
  calc iqp c (t + 1) * (1 - X ^ (c * (t + 1)))
      = iqp c (t + 1) * (1 - X ^ (c * (t + 1))) * (qp c t * iqp c t) := by rw [h1, mul_one]
    _ = (qp c (t + 1) * iqp c (t + 1)) * iqp c t := by rw [h3]; ring
    _ = iqp c t := by rw [h2, one_mul]

private theorem le_choose_two_add_one (t : ℕ) : t ≤ t.choose 2 + 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega

/-- The basic recursion for sums against `1 / (q^c; q^c)_t`. -/
private theorem ssum_shift {c : ℕ} (hc : 1 ≤ c) (s : ℕ → ℤ⟦X⟧) (e : ℕ → ℕ)
    (h1 : CF fun t => s t * X ^ e t * iqp c t)
    (h2 : CF fun t => s t * X ^ (e t + c * t) * iqp c t) :
    ssum (fun t => s t * X ^ e t * iqp c t) =
      ssum (fun t => s t * X ^ (e t + c * t) * iqp c t) +
        ssum (fun t => s (t + 1) * X ^ e (t + 1) * iqp c t) := by
  ext m
  simp only [map_add, coeff_ssum]
  set r : ℕ → ℤ := fun t => coeff m (s t * X ^ e t * iqp c t) -
    coeff m (s t * X ^ (e t + c * t) * iqp c t) with hr
  have hr0 : r 0 = 0 := by simp [hr]
  have hrs : ∀ t, r (t + 1) = coeff m (s (t + 1) * X ^ e (t + 1) * iqp c t) := by
    intro t
    simp only [hr, ← map_sub]
    congr 1
    rw [pow_add]
    linear_combination (s (t + 1) * X ^ e (t + 1)) * iqp_succ hc t
  have hrf : HasFiniteSupport r := by
    apply ((h1 m).union (h2 m)).subset
    intro t ht
    by_contra hc'
    simp only [Set.mem_union, mem_support, not_or, not_not] at hc'
    apply ht
    simp [hr, hc'.1, hc'.2]
  have hsplit : (fun t => coeff m (s t * X ^ e t * iqp c t)) =
      fun t => coeff m (s t * X ^ (e t + c * t) * iqp c t) + r t := by
    funext t
    simp [hr]
  rw [hsplit, finsum_add_distrib (h2 m) hrf, finsum_nat_eq_zero_add hrf, hr0, zero_add]
  simp_rw [hrs]

/-! ### Euler's product series -/

/-- The Euler series `∑_t ε^t q^{c t(t-1)/2 + a t} / (q^c; q^c)_t` of the product
`∏_{k ≥ 0} (1 + ε q^{a + c k})`. -/
private noncomputable def G (ε : ℤ) (a c : ℕ) : ℤ⟦X⟧ :=
  ssum fun t : ℕ => C ε ^ t * X ^ (c * t.choose 2 + a * t) * iqp c t

private theorem cf_monomial_iqp {c : ℕ} (s : ℕ → ℤ⟦X⟧) (e : ℕ → ℕ) (he : ∀ t, t ≤ e t + 1) :
    CF fun t => s t * X ^ e t * iqp c t :=
  cf_of_dvd e (sublevel_nat he) fun t => ⟨s t * iqp c t, by ring⟩

private theorem choose_le {c : ℕ} (hc : 1 ≤ c) (t : ℕ) : t ≤ c * t.choose 2 + 1 := by
  have := le_choose_two_add_one t
  have : t.choose 2 ≤ c * t.choose 2 := Nat.le_mul_of_pos_left _ hc
  omega

private theorem G_rec (ε : ℤ) (a : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    G ε a c = (1 + C ε * X ^ a) * G ε (a + c) c := by
  have hsh := ssum_shift hc (fun t => C ε ^ t) (fun t => c * t.choose 2 + a * t)
    (cf_monomial_iqp _ _ fun t => by have := choose_le hc t; omega)
    (cf_monomial_iqp _ _ fun t => by have := choose_le hc t; omega)
  have e1 : ∀ t : ℕ, c * t.choose 2 + a * t + c * t = c * t.choose 2 + (a + c) * t := by
    intro t; ring
  have e2 : ∀ t : ℕ, c * (t + 1).choose 2 + a * (t + 1) = a + (c * t.choose 2 + (a + c) * t) := by
    intro t; rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  unfold G
  rw [hsh, add_mul, one_mul]
  congr 1
  · exact ssum_congr fun t => by rw [e1]
  · rw [mul_ssum _ (cf_monomial_iqp _ _ fun t => by have := choose_le hc t; omega)]
    exact ssum_congr fun t => by rw [e2, pow_add, pow_succ]; ring

private theorem coeff_G_lt (ε : ℤ) {a c m : ℕ} (hm : m < a) :
    coeff m (G ε a c) = if m = 0 then 1 else 0 := by
  rw [G, coeff_ssum, finsum_eq_single _ 0]
  · simp [iqp_zero, coeff_one]
  · intro t ht
    rw [mul_comm (C ε ^ t), mul_assoc, coeff_X_pow_mul']
    have : ¬ (c * t.choose 2 + a * t ≤ m) := by
      have : a ≤ a * t := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht)
      omega
    simp [this]

private theorem X_pow_dvd_G_sub_one (ε : ℤ) (a c : ℕ) : X ^ a ∣ G ε a c - 1 := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_G_lt ε hm, coeff_one]
  simp

private theorem constantCoeff_G (ε : ℤ) {a : ℕ} (ha : 1 ≤ a) (c : ℕ) :
    constantCoeff (G ε a c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_G_lt ε (by omega : 0 < a)]
  simp

/-! ### A uniqueness principle for products -/

private theorem uniq {R : Type*} [CommRing R] (F H u : ℕ → R⟦X⟧) {c : ℕ} (a₀ : ℕ) (hc : 1 ≤ c)
    (hF : ∀ a, a₀ ≤ a → F a = u a * F (a + c)) (hH : ∀ a, a₀ ≤ a → H a = u a * H (a + c))
    (hd : ∀ a, a₀ ≤ a → X ^ a ∣ F a - H a) : ∀ a, a₀ ≤ a → F a = H a := by
  have key : ∀ N b, a₀ ≤ b → X ^ (b + N * c) ∣ F b - H b := by
    intro N
    induction N with
    | zero => intro b hb; simpa using hd b hb
    | succ N ih =>
      intro b hb
      have h1 := ih (b + c) (by omega)
      rw [hF b hb, hH b hb, ← mul_sub, show b + (N + 1) * c = b + c + N * c by ring]
      exact Dvd.dvd.mul_left h1 _
  intro a ha
  rw [← sub_eq_zero]
  ext m
  obtain ⟨g, hg⟩ := key (m + 1) a ha
  rw [hg, coeff_X_pow_mul', map_zero]
  have : ¬ (a + (m + 1) * c ≤ m) := by nlinarith
  simp [this]

private theorem G_mul_neg {c : ℕ} (hc : 1 ≤ c) :
    ∀ a, 1 ≤ a → G 1 a c * G (-1) a c = G (-1) (2 * a) (2 * c) := by
  refine uniq (fun a => G 1 a c * G (-1) a c) (fun a => G (-1) (2 * a) (2 * c))
    (fun a => 1 - X ^ (2 * a)) 1 hc ?_ ?_ ?_
  · intro a _
    rw [G_rec 1 a hc, G_rec (-1) a hc]
    simp only [map_one, map_neg, one_mul, neg_mul]
    rw [pow_mul']
    ring
  · intro a _
    rw [G_rec (-1) (2 * a) (by omega), show 2 * a + 2 * c = 2 * (a + c) by ring]
    simp only [map_neg, map_one, neg_mul, one_mul]
    ring
  · intro a _
    obtain ⟨u, hu⟩ := X_pow_dvd_G_sub_one 1 a c
    obtain ⟨v, hv⟩ := X_pow_dvd_G_sub_one (-1) a c
    obtain ⟨w, hw⟩ := X_pow_dvd_G_sub_one (-1) (2 * a) (2 * c)
    rw [sub_eq_iff_eq_add] at hu hv hw
    rw [hu, hv, hw, show X ^ (2 * a) = (X : ℤ⟦X⟧) ^ a * X ^ a by ring]
    exact ⟨u * (X ^ a * v + 1) + v - X ^ a * w, by ring⟩

private theorem G_split (ε : ℤ) {c : ℕ} (hc : 1 ≤ c) :
    ∀ a, 1 ≤ a → G ε a c = G ε a (2 * c) * G ε (a + c) (2 * c) := by
  refine uniq (fun a => G ε a c) (fun a => G ε a (2 * c) * G ε (a + c) (2 * c))
    (fun a => (1 + C ε * X ^ a) * (1 + C ε * X ^ (a + c))) 1 (by omega : 1 ≤ 2 * c) ?_ ?_ ?_
  · intro a _
    rw [G_rec ε a hc, G_rec ε (a + c) hc, show a + c + c = a + 2 * c by ring]
    ring
  · intro a _
    rw [G_rec ε a (by omega : 1 ≤ 2 * c), G_rec ε (a + c) (by omega : 1 ≤ 2 * c),
      show a + c + 2 * c = a + 2 * c + c by ring]
    ring
  · intro a ha
    obtain ⟨u, hu⟩ := X_pow_dvd_G_sub_one ε a c
    obtain ⟨v, hv⟩ := X_pow_dvd_G_sub_one ε a (2 * c)
    obtain ⟨w, hw⟩ := X_pow_dvd_G_sub_one ε (a + c) (2 * c)
    rw [sub_eq_iff_eq_add] at hu hv hw
    rw [hu, hv, hw, pow_add]
    exact ⟨u - v * (X ^ a * X ^ c * w + 1) - X ^ c * w, by ring⟩

private theorem G_prefix (ε : ℤ) (a : ℕ) {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    G ε a c = (∏ k ∈ Finset.range n, (1 + C ε * X ^ (a + c * k))) * G ε (a + c * n) c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, G_rec ε (a + c * n) hc, Finset.prod_range_succ, show a + c * n + c = a + c * (n + 1) by
      ring]
    ring

private theorem G_ne_zero (ε : ℤ) {a : ℕ} (ha : 1 ≤ a) (c : ℕ) : G ε a c ≠ 0 := by
  intro h
  have := constantCoeff_G ε ha c
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- `(-q^d; q^d)_∞ (q^d; q^{2d})_∞ = 1`. -/
private theorem G_odd_distinct {d : ℕ} (hd : 1 ≤ d) : G 1 d d * G (-1) d (2 * d) = 1 := by
  have h1 := G_mul_neg hd d hd
  have h2 := G_split (-1) hd d hd
  rw [h2, show d + d = 2 * d by ring] at h1
  have h3 : (G 1 d d * G (-1) d (2 * d) - 1) * G (-1) (2 * d) (2 * d) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h3 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (G_ne_zero (-1) (by omega) _)

private theorem G_expand (ε : ℤ) {m : ℕ} (hm : m ≠ 0) {c : ℕ} (hc : 1 ≤ c) :
    ∀ a, 1 ≤ a → G ε (m * a) (m * c) = expand m hm (G ε a c) := by
  refine uniq (fun a => G ε (m * a) (m * c)) (fun a => expand m hm (G ε a c))
    (fun a => 1 + C ε * X ^ (m * a)) 1 hc ?_ ?_ ?_
  · intro a _
    rw [G_rec ε (m * a) (Nat.one_le_iff_ne_zero.mpr (by positivity)), mul_add]
  · intro a _
    rw [G_rec ε a hc, map_mul, map_add, map_one, map_mul, expand_C, map_pow, expand_X, ← pow_mul]
  · intro a ha
    obtain ⟨u, hu⟩ := X_pow_dvd_G_sub_one ε (m * a) (m * c)
    obtain ⟨v, hv⟩ := X_pow_dvd_G_sub_one ε a c
    have hv' : expand m hm (G ε a c) - 1 = X ^ (m * a) * expand m hm v := by
      rw [← map_one (expand m hm), ← map_sub, hv, map_mul, map_pow, expand_X, ← pow_mul]
    have hma : a ≤ m * a := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hma
    rw [show G ε (m * a) (m * c) - expand m hm (G ε a c) =
      (G ε (m * a) (m * c) - 1) - (expand m hm (G ε a c) - 1) by ring, hu, hv', hk, pow_add]
    exact ⟨X ^ k * u - X ^ k * expand m hm v, by ring⟩

/-! ### Two convolution identities -/

/-- The auxiliary variable for generating functions over `ℤ⟦X⟧`. -/
private noncomputable abbrev Y : PowerSeries ℤ⟦X⟧ := PowerSeries.X

private theorem coeff_one_sub_Y_mul (F : PowerSeries ℤ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - Y) * F) = coeff (n + 1) F - coeff n F := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]

private theorem coeff_one_add_Y_mul (F : PowerSeries ℤ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 + Y) * F) = coeff (n + 1) F + coeff n F := by
  rw [add_mul, one_mul, map_add, coeff_succ_X_mul]

private theorem coeff_zero_one_sub_Y_mul (F : PowerSeries ℤ⟦X⟧) :
    coeff 0 ((1 - Y) * F) = coeff 0 F := by
  rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero]

private theorem coeff_zero_one_add_Y_mul (F : PowerSeries ℤ⟦X⟧) :
    coeff 0 ((1 + Y) * F) = coeff 0 F := by
  rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero]

private theorem iqp_split {c : ℕ} (hc : 1 ≤ c) (t : ℕ) :
    iqp c (t + 1) = X ^ (c * (t + 1)) * iqp c (t + 1) + iqp c t := by
  linear_combination iqp_succ hc t

/-- `1 / (z; q^c)_∞` as a series in `z`. -/
private noncomputable def Uc (c : ℕ) : PowerSeries ℤ⟦X⟧ := PowerSeries.mk fun i => iqp c i

private theorem Uc_rec {c : ℕ} (hc : 1 ≤ c) : (1 - Y) * Uc c = rescale (X ^ c) (Uc c) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_rescale]
  cases n with
  | zero => simp [coeff_zero_one_sub_Y_mul, Uc]
  | succ n =>
    rw [coeff_one_sub_Y_mul]
    simp only [Uc, coeff_mk]
    rw [← pow_mul]
    linear_combination iqp_split hc n

/-- `∑_{i + k = N} (-1)^k / ((q^c;q^c)_i (q^c;q^c)_k)` vanishes for odd `N` and equals
`1 / (q^{2c}; q^{2c})_{N/2}` for even `N`. -/
private theorem alt_conv {c : ℕ} (hc : 1 ≤ c) (t : ℕ) :
    (∑ p ∈ Finset.antidiagonal (2 * t), (-1) ^ p.2 * (iqp c p.1 * iqp c p.2)) = iqp (2 * c) t ∧
      (∑ p ∈ Finset.antidiagonal (2 * t + 1), (-1) ^ p.2 * (iqp c p.1 * iqp c p.2)) = 0 := by
  set V : PowerSeries ℤ⟦X⟧ := PowerSeries.mk fun k => (-1) ^ k * iqp c k with hV
  have hVrec : (1 + Y) * V = rescale (X ^ c) V := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_rescale]
    cases n with
    | zero => simp [coeff_zero_one_add_Y_mul, hV]
    | succ n =>
      rw [coeff_one_add_Y_mul]
      simp only [hV, coeff_mk]
      rw [← pow_mul, pow_succ]
      linear_combination (-(-1 : ℤ⟦X⟧) ^ n) * iqp_split hc n
  have hW : (1 - Y ^ 2) * (Uc c * V) = rescale (X ^ c) (Uc c * V) := by
    rw [map_mul, ← Uc_rec hc, ← hVrec]
    ring
  have hw : ∀ N, coeff N (Uc c * V) =
      ∑ p ∈ Finset.antidiagonal N, (-1) ^ p.2 * (iqp c p.1 * iqp c p.2) := by
    intro N
    rw [coeff_mul]
    exact Finset.sum_congr rfl fun p _ => by simp only [Uc, hV, coeff_mk]; ring
  have hstep : ∀ N, coeff (N + 2) (Uc c * V) * (1 - X ^ (c * (N + 2))) =
      coeff N (Uc c * V) := by
    intro N
    have h := congrArg (coeff (N + 2)) hW
    rw [coeff_rescale, sub_mul, one_mul, map_sub, pow_two, mul_assoc, coeff_succ_X_mul,
      coeff_succ_X_mul, ← pow_mul] at h
    linear_combination h
  have hcancel : ∀ (k : ℕ) (u v : ℤ⟦X⟧), 1 ≤ k → u * (1 - X ^ k) = v * (1 - X ^ k) → u = v := by
    intro k u v hk h
    have hne : (1 - X ^ k : ℤ⟦X⟧) ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      simp [zero_pow (by omega : k ≠ 0)] at this
    exact mul_right_cancel₀ hne h
  rw [← hw, ← hw]
  induction t with
  | zero =>
    constructor
    · rw [hw]; simp [iqp_zero]
    · rw [hw]
      simp [Finset.Nat.sum_antidiagonal_succ]
      ring
  | succ t ih =>
    constructor
    · apply hcancel (2 * c * (t + 1)) _ _ (by nlinarith)
      rw [show 2 * (t + 1) = 2 * t + 2 by ring, show 2 * c * (t + 1) = c * (2 * t + 2) by ring,
        hstep, ih.1, show c * (2 * t + 2) = 2 * c * (t + 1) by ring, iqp_succ (by omega)]
    · apply hcancel (c * (2 * t + 3)) _ _ (by nlinarith)
      rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 2 by ring, hstep, ih.2, zero_mul]

/-- `∑_{l + m = s} (-1)^l q^{c l(l-1)/2} / ((q^c;q^c)_l (q^c;q^c)_m) = [s = 0]`. -/
private theorem euler_conv {c : ℕ} (hc : 1 ≤ c) (s : ℕ) :
    (∑ p ∈ Finset.antidiagonal s,
      (-1) ^ p.1 * X ^ (c * p.1.choose 2) * (iqp c p.1 * iqp c p.2)) = if s = 0 then 1 else 0 := by
  set A : PowerSeries ℤ⟦X⟧ := PowerSeries.mk fun l => (-1) ^ l * X ^ (c * l.choose 2) * iqp c l
    with hA
  have hArec : A = (1 - Y) * rescale (X ^ c) A := by
    refine PowerSeries.ext fun n => ?_
    cases n with
    | zero => simp [coeff_zero_one_sub_Y_mul, hA]
    | succ n =>
      rw [coeff_one_sub_Y_mul, coeff_rescale, coeff_rescale]
      simp only [hA, coeff_mk]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, ← pow_mul, ← pow_mul, pow_succ (-1 : ℤ⟦X⟧),
        show c * (n + n.choose 2) = c * n + c * n.choose 2 by ring, pow_add]
      linear_combination (-(-1 : ℤ⟦X⟧) ^ n * X ^ (c * n) * X ^ (c * n.choose 2)) *
        iqp_split hc n
  have hW : A * Uc c = rescale (X ^ c) (A * Uc c) := by
    rw [map_mul, ← Uc_rec hc]
    nth_rewrite 1 [hArec]
    ring
  have hw : coeff s (A * Uc c) = ∑ p ∈ Finset.antidiagonal s,
      (-1) ^ p.1 * X ^ (c * p.1.choose 2) * (iqp c p.1 * iqp c p.2) := by
    rw [coeff_mul]
    exact Finset.sum_congr rfl fun p _ => by simp only [Uc, hA, coeff_mk]; ring
  rw [← hw]
  split_ifs with hs
  · subst hs
    simp [coeff_mul, hA, Uc, iqp_zero]
  · have h := congrArg (coeff s) hW
    rw [coeff_rescale, ← pow_mul] at h
    have h2 : coeff s (A * Uc c) * (1 - X ^ (c * s)) = 0 := by linear_combination h
    have hne : (1 - X ^ (c * s) : ℤ⟦X⟧) ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      simp [zero_pow (by positivity : c * s ≠ 0)] at this
    exact (mul_eq_zero.mp h2).resolve_right hne

/-! ### Regrouping double sums along antidiagonals -/

private theorem finsum_antidiag {g : ℕ × ℕ → ℤ} (hg : HasFiniteSupport g) :
    ∑ᶠ p, g p = ∑ᶠ s, ∑ p ∈ Finset.antidiagonal s, g p := by
  classical
  rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) fun p hp => hg.mem_toFinset.mpr hp,
    ← finsum_sum_filter (fun p : ℕ × ℕ => p.1 + p.2) hg.toFinset g]
  apply finsum_congr
  intro s
  apply Finset.sum_subset
  · intro p hp
    simp only [Finset.mem_filter] at hp
    simp [Finset.mem_antidiagonal, hp.2]
  · intro p hp hpn
    rw [Finset.mem_antidiagonal] at hp
    by_contra h
    exact hpn (Finset.mem_filter.mpr ⟨hg.mem_toFinset.mpr h, hp⟩)

private theorem ssum_antidiag (f : ℕ × ℕ → ℤ⟦X⟧) (hf : CF f) :
    ssum f = ssum (fun s => ∑ p ∈ Finset.antidiagonal s, f p) := by
  ext m
  simp only [coeff_ssum, map_sum]
  exact finsum_antidiag (hf m)

private theorem dvd_term {a b : ℕ} (h : a ≤ b) (s g : ℤ⟦X⟧) : X ^ a ∣ s * X ^ b * g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨s * X ^ k * g, by ring⟩

private theorem cf_prod_of_dvd {ι κ : Type*} {f : ι → ℤ⟦X⟧} {g : κ → ℤ⟦X⟧} (e₁ : ι → ℕ) (e₂ : κ → ℕ)
    (h₁ : ∀ m, {i | e₁ i ≤ m}.Finite) (h₂ : ∀ m, {j | e₂ j ≤ m}.Finite)
    (hf : ∀ i, X ^ e₁ i ∣ f i) (hg : ∀ j, X ^ e₂ j ∣ g j) : CF (fun p : ι × κ => f p.1 * g p.2) :=
  cf_of_dvd (fun p => e₁ p.1 + e₂ p.2) (sublevel_prod h₁ h₂)
    fun p => by rw [pow_add]; exact mul_dvd_mul (hf _) (hg _)

private theorem ssum_single_zero (f : ℕ → ℤ⟦X⟧) (hf : ∀ s, s ≠ 0 → f s = 0) : ssum f = f 0 := by
  ext m
  rw [coeff_ssum, finsum_eq_single _ 0 fun s hs => by rw [hf s hs, map_zero]]

private theorem le_c_mul {c : ℕ} (hc : 1 ≤ c) (l n : ℕ) : l ≤ c * (l * l + n * l) :=
  calc l ≤ l * l := Nat.le_mul_self l
    _ ≤ l * l + n * l := Nat.le_add_right _ _
    _ ≤ c * (l * l + n * l) := Nat.le_mul_of_pos_left _ hc

/-! ### A Durfee-type identity -/

/-- `∑_l q^{c(l^2 + n l)} / ((q^c;q^c)_l (q^c;q^c)_{l+n})`. -/
private noncomputable def D (c n : ℕ) : ℤ⟦X⟧ :=
  ssum fun l : ℕ => X ^ (c * (l * l + n * l)) * (iqp c l * iqp c (l + n))

private theorem cf_D {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    CF fun l : ℕ => X ^ (c * (l * l + n * l)) * (iqp c l * iqp c (l + n)) :=
  cf_of_dvd (fun l => l) (sublevel_nat fun t => by omega) fun l => by
    simpa using dvd_term (le_c_mul hc l n) 1 (iqp c l * iqp c (l + n))

private theorem iqp_mul_G {c : ℕ} (hc : 1 ≤ c) (j : ℕ) :
    iqp c j * G (-1) c c = G (-1) (c * (j + 1)) c := by
  rw [G_prefix (-1) c hc j]
  have : (∏ k ∈ Finset.range j, (1 + C (-1 : ℤ) * X ^ (c + c * k))) = qp c j := by
    unfold qp
    apply Finset.prod_congr rfl
    intro k _
    rw [show c + c * k = c * (k + 1) by ring]
    simp only [map_neg, map_one]
    ring
  rw [this, ← mul_assoc, mul_comm (iqp c j), qp_mul_iqp hc, one_mul,
    show c + c * j = c * (j + 1) by ring]

private theorem exp_durfee (c n l m : ℕ) :
    c * (l * l + n * l) + (c * m.choose 2 + c * (l + n + 1) * m) =
      c * (n * (l + m) + (l + m + 1).choose 2) + c * l.choose 2 := by
  have h : ((c * (l * l + n * l) + (c * m.choose 2 + c * (l + n + 1) * m) : ℕ) : ℚ) =
      ((c * (n * (l + m) + (l + m + 1).choose 2) + c * l.choose 2 : ℕ) : ℚ) := by
    push_cast [Nat.cast_choose_two]
    ring
  exact_mod_cast h

private theorem D_mul_G {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : D c n * G (-1) c c = 1 := by
  set F : ℕ × ℕ → ℤ⟦X⟧ := fun p => (-1 : ℤ⟦X⟧) ^ p.2 *
    X ^ (c * (p.1 * p.1 + n * p.1) + (c * p.2.choose 2 + c * (p.1 + n + 1) * p.2)) *
      (iqp c p.1 * iqp c p.2) with hF
  have hFcf : CF F := cf_of_dvd (fun p => p.1 + p.2)
    (sublevel_prod (e₁ := fun l => l) (e₂ := fun m => m)
      (sublevel_nat fun t => by omega) (sublevel_nat fun t => by omega))
    fun p => by
      have h1 := le_c_mul hc p.1 n
      have h2 : p.2 ≤ c * (p.1 + n + 1) * p.2 := Nat.le_mul_of_pos_left _ (by positivity)
      exact dvd_term (by omega) _ _
  have step1 : D c n * G (-1) c c = ssum fun l => ssum fun m => F (l, m) := by
    rw [D, ssum_mul _ (cf_D hc n)]
    apply ssum_congr
    intro l
    rw [show X ^ (c * (l * l + n * l)) * (iqp c l * iqp c (l + n)) * G (-1) c c =
      X ^ (c * (l * l + n * l)) * iqp c l * (iqp c (l + n) * G (-1) c c) by ring,
      iqp_mul_G hc, G, mul_ssum _ (cf_monomial_iqp _ _ fun t => by
        have := choose_le hc t
        have h3 : t ≤ c * (l + n + 1) * t := Nat.le_mul_of_pos_left _ (by positivity)
        omega)]
    apply ssum_congr
    intro m
    rw [hF]
    simp only [map_neg, map_one, pow_add]
    ring
  rw [step1, ← ssum_curry F hFcf, ssum_antidiag F hFcf]
  rw [ssum_single_zero]
  · simp [hF, iqp_zero]
  · intro s hs
    have hsum : (∑ p ∈ Finset.antidiagonal s, F p) =
        (-1) ^ s * X ^ (c * (n * s + (s + 1).choose 2)) *
          ∑ p ∈ Finset.antidiagonal s,
            (-1) ^ p.1 * X ^ (c * p.1.choose 2) * (iqp c p.1 * iqp c p.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      rw [hF]
      dsimp only
      rw [exp_durfee, ← hp, pow_add, show (-1 : ℤ⟦X⟧) ^ p.2 = (-1) ^ (p.1 + p.2) * (-1) ^ p.1 by
        rw [← pow_add, show p.1 + p.2 + p.1 = p.2 + 2 * p.1 by ring, pow_add, pow_mul]; simp]
      ring
    rw [hsum, euler_conv hc, ite_eq_right_iff.mpr (fun h => absurd h hs), mul_zero]

/-! ### Gauss's identity for the triangular theta series -/

/-- Reindexing `ℕ × ℕ` by the difference and the minimum. -/
private def diffMin : ℤ × ℕ ≃ ℕ × ℕ where
  toFun q := (q.2 + q.1.toNat, q.2 + (-q.1).toNat)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv q := by ext <;> simp <;> omega
  right_inv p := by ext <;> simp <;> omega

private theorem toNat_tri_pos (j : ℕ) : ((j : ℤ) * ((j : ℤ) + 1)).toNat = 2 * (j + 1).choose 2 := by
  have h : ((j : ℤ) * ((j : ℤ) + 1)) = ((2 * (j + 1).choose 2 : ℕ) : ℤ) := by
    have h2 : ((2 * (j + 1).choose 2 : ℕ) : ℚ) = (j : ℚ) * (j + 1) := by
      push_cast [Nat.cast_choose_two]; ring
    exact_mod_cast h2.symm
  rw [h, Int.toNat_natCast]

private theorem toNat_tri_neg (j : ℕ) : (-(j : ℤ) * (-(j : ℤ) + 1)).toNat = 2 * j.choose 2 := by
  have h : (-(j : ℤ) * (-(j : ℤ) + 1)) = ((2 * j.choose 2 : ℕ) : ℤ) := by
    have h2 : ((2 * j.choose 2 : ℕ) : ℚ) = -(j : ℚ) * (-(j : ℚ) + 1) := by
      push_cast [Nat.cast_choose_two]; ring
    exact_mod_cast h2.symm
  rw [h, Int.toNat_natCast]

private theorem sublevel_tri {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    {n : ℤ | d * (n * (n + 1)).toNat ≤ m}.Finite := by
  apply (Set.finite_Icc (-(m : ℤ) - 1) m).subset
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  have h1 : (n * (n + 1)).toNat ≤ m :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hn
  have h2 : n * (n + 1) ≤ m := by omega
  simp only [Set.mem_Icc]
  constructor <;> nlinarith

private theorem theta_eq_ssum {d : ℕ} (hd : 1 ≤ d) :
    ramanujanThetaMonomial 1 (2 * d) 0 =
      ssum fun B : ℤ => X ^ (d * (B * (B + 1)).toNat) := by
  classical
  ext m
  have hexp (B : ℤ) : ((2 * d : ℕ) : ℤ) * (B * (B + 1) / 2) =
      ((d * (B * (B + 1)).toNat : ℕ) : ℤ) := by
    have hnn : 0 ≤ B * (B + 1) := by nlinarith [sq_nonneg (2 * B + 1)]
    calc
      _ = (d : ℤ) * (2 * (B * (B + 1) / 2)) := by push_cast; ring
      _ = (d : ℤ) * (B * (B + 1)) := by
        rw [Int.mul_ediv_cancel' (Int.two_dvd_mul_add_one B)]
      _ = _ := by rw [Nat.cast_mul, Int.toNat_of_nonneg hnn]
  simp only [ramanujanThetaMonomial, coeff_mk, coeff_ssum, coeff_X_pow,
    Nat.cast_zero, zero_mul, add_zero, one_pow]
  rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1))]
  · apply Finset.sum_congr rfl
    intro B _
    rw [hexp]
    simp only [Nat.cast_inj, eq_comm]
  · intro B hB
    simp only [mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hB
    have h1 : (B * (B + 1)).toNat ≤ m := by
      have := Nat.le_mul_of_pos_left (B * (B + 1)).toNat hd
      omega
    have h2 : B * (B + 1) ≤ m := by omega
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor <;> nlinarith

/-- The terms of `(-q^c;q^c)_∞ (-1;q^c)_∞` as a double series. -/
private noncomputable def jf (c : ℕ) (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  (C (1 : ℤ) ^ p.1 * X ^ (c * p.1.choose 2 + c * p.1) * iqp c p.1) *
    (C (1 : ℤ) ^ p.2 * X ^ (c * p.2.choose 2 + 0 * p.2) * iqp c p.2)

/-- The same terms, indexed by the difference and the minimum. -/
private noncomputable def jH (d : ℕ) (q : ℤ × ℕ) : ℤ⟦X⟧ :=
  X ^ (d * (q.1 * (q.1 + 1)).toNat) *
    (X ^ (2 * d * (q.2 * q.2 + q.1.natAbs * q.2)) *
      (iqp (2 * d) q.2 * iqp (2 * d) (q.2 + q.1.natAbs)))

private theorem jf_diffMin (d : ℕ) (q : ℤ × ℕ) : jf (2 * d) (diffMin q) = jH d q := by
  obtain ⟨n, m⟩ := q
  simp only [jf, jH, diffMin, Equiv.coe_fn_mk, map_one, one_pow, one_mul, zero_mul, add_zero]
  rcases Int.eq_nat_or_neg n with ⟨j, rfl | rfl⟩
  · simp only [Int.toNat_natCast, Int.natAbs_natCast, toNat_tri_pos]
    rw [show (-(j : ℤ)).toNat = 0 by omega, add_zero]
    have e : 2 * d * (m + j).choose 2 + 2 * d * (m + j) + 2 * d * m.choose 2 =
        d * (2 * (j + 1).choose 2) + 2 * d * (m * m + j * m) := by
      have h2 : ((2 * d * (m + j).choose 2 + 2 * d * (m + j) + 2 * d * m.choose 2 : ℕ) : ℚ) =
          ((d * (2 * (j + 1).choose 2) + 2 * d * (m * m + j * m) : ℕ) : ℚ) := by
        push_cast [Nat.cast_choose_two]; ring
      exact_mod_cast h2
    have e' : (X : ℤ⟦X⟧) ^ (2 * d * (m + j).choose 2 + 2 * d * (m + j)) * X ^ (2 * d * m.choose 2) =
        X ^ (d * (2 * (j + 1).choose 2)) * X ^ (2 * d * (m * m + j * m)) := by
      rw [← pow_add, ← pow_add, e]
    linear_combination (iqp (2 * d) (m + j) * iqp (2 * d) m) * e'
  · simp only [toNat_tri_neg, Int.natAbs_neg, Int.natAbs_natCast, neg_neg, Int.toNat_natCast]
    rw [show (-(j : ℤ)).toNat = 0 by omega, add_zero]
    have e : 2 * d * m.choose 2 + 2 * d * m + 2 * d * (m + j).choose 2 =
        d * (2 * j.choose 2) + 2 * d * (m * m + j * m) := by
      have h2 : ((2 * d * m.choose 2 + 2 * d * m + 2 * d * (m + j).choose 2 : ℕ) : ℚ) =
          ((d * (2 * j.choose 2) + 2 * d * (m * m + j * m) : ℕ) : ℚ) := by
        push_cast [Nat.cast_choose_two]; ring
      exact_mod_cast h2
    have e' : (X : ℤ⟦X⟧) ^ (2 * d * m.choose 2 + 2 * d * m) * X ^ (2 * d * (m + j).choose 2) =
        X ^ (d * (2 * j.choose 2)) * X ^ (2 * d * (m * m + j * m)) := by
      rw [← pow_add, ← pow_add, e]
    linear_combination (iqp (2 * d) m * iqp (2 * d) (m + j)) * e'

private theorem cf_jf {c : ℕ} (hc : 1 ≤ c) : CF (jf c) :=
  cf_prod_of_dvd (f := fun t : ℕ => C (1 : ℤ) ^ t * X ^ (c * t.choose 2 + c * t) * iqp c t)
    (g := fun t : ℕ => C (1 : ℤ) ^ t * X ^ (c * t.choose 2 + 0 * t) * iqp c t)
    (fun t => t) (fun t => t - 1) (sublevel_nat fun t => by omega)
    (sublevel_nat fun t => by omega)
    (fun t => dvd_term (by have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc; omega) _ _)
    (fun t => dvd_term (by have := choose_le hc t; omega) _ _)

private theorem cf_jH {d : ℕ} (hd : 1 ≤ d) : CF (jH d) := by
  intro m
  have h' : HasFiniteSupport fun q : ℤ × ℕ => coeff m (jf (2 * d) (diffMin q)) :=
    Set.Finite.preimage (diffMin.injective.injOn) (cf_jf (by omega) m)
  simpa only [jf_diffMin] using h'

private theorem G_mul_G0 {c : ℕ} (hc : 1 ≤ c) : G 1 c c * G 1 0 c = ssum (jf c) := by
  have hf : CF fun t : ℕ => C (1 : ℤ) ^ t * X ^ (c * t.choose 2 + c * t) * iqp c t :=
    cf_monomial_iqp _ _ fun t => by
      have := choose_le hc t
      have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
      omega
  have hg : CF fun t : ℕ => C (1 : ℤ) ^ t * X ^ (c * t.choose 2 + 0 * t) * iqp c t :=
    cf_monomial_iqp _ _ fun t => by have := choose_le hc t; omega
  unfold G
  exact ssum_mul_ssum hf hg (cf_jf hc)

/-- The Jacobi triple product at `z = q^d`:
`∑_B q^{d(B^2+B)} = 2 (-q^{2d};q^{2d})^2 (q^{2d};q^{2d})`. -/
private theorem psi_eq {d : ℕ} (hd : 1 ≤ d) :
    ramanujanThetaMonomial 1 (2 * d) 0 = 2 * G 1 (2 * d) (2 * d) ^ 2 * G (-1) (2 * d) (2 * d) := by
  have hc : 1 ≤ 2 * d := by omega
  have h0 : G 1 0 (2 * d) = 2 * G 1 (2 * d) (2 * d) := by
    rw [G_rec 1 0 hc]; simp only [map_one, pow_zero, mul_one, zero_add]; ring
  have hreg : G 1 (2 * d) (2 * d) * G 1 0 (2 * d) = ssum (jH d) := by
    rw [G_mul_G0 hc, ← ssum_comp_equiv diffMin]
    exact ssum_congr (jf_diffMin d)
  have hH2 : ssum (jH d) =
      ssum fun n : ℤ => X ^ (d * (n * (n + 1)).toNat) * D (2 * d) n.natAbs := by
    rw [ssum_curry _ (cf_jH hd)]
    apply ssum_congr
    intro n
    rw [D, mul_ssum _ (cf_D hc _)]
    rfl
  have hcfn : CF fun n : ℤ => X ^ (d * (n * (n + 1)).toNat) * D (2 * d) n.natAbs :=
    cf_of_dvd (fun n => d * (n * (n + 1)).toNat) (sublevel_tri hd)
      fun n => ⟨D (2 * d) n.natAbs, rfl⟩
  calc ramanujanThetaMonomial 1 (2 * d) 0 = ssum fun n : ℤ =>
        X ^ (d * (n * (n + 1)).toNat) * D (2 * d) n.natAbs * G (-1) (2 * d) (2 * d) := by
        rw [theta_eq_ssum hd]
        apply ssum_congr
        intro n
        rw [mul_assoc, D_mul_G hc, mul_one]
    _ = G 1 (2 * d) (2 * d) * G 1 0 (2 * d) * G (-1) (2 * d) (2 * d) := by
        rw [← ssum_mul _ hcfn, ← hH2, hreg]
    _ = 2 * G 1 (2 * d) (2 * d) ^ 2 * G (-1) (2 * d) (2 * d) := by rw [h0]; ring

/-! ### The terms of `v(q)` and `v(-q)` -/

/-- `(-q; q^2)_n`. -/
private noncomputable def Pp (n : ℕ) : ℤ⟦X⟧ := ∏ k ∈ Finset.range n, (1 + X ^ (2 * k + 1))

/-- `(q; q^2)_n`. -/
private noncomputable def Pm (n : ℕ) : ℤ⟦X⟧ := ∏ k ∈ Finset.range n, (1 - X ^ (2 * k + 1))

private theorem constantCoeff_Pp (n : ℕ) : constantCoeff (Pp n) = 1 := by
  simp [Pp, map_prod]

private theorem constantCoeff_Pm (n : ℕ) : constantCoeff (Pm n) = 1 := by
  simp [Pm, map_prod]

/-- `q^{n^2+2n} (-q;q^2)_n / (q;q^2)_{n+1}`. -/
private noncomputable def Tp (n : ℕ) : ℤ⟦X⟧ := X ^ (n * n + 2 * n) * Pp n * invOfUnit (Pm (n + 1)) 1

/-- `(-1)^n q^{n^2+2n} (q;q^2)_n / (-q;q^2)_{n+1}`. -/
private noncomputable def Tm (n : ℕ) : ℤ⟦X⟧ :=
  (-1) ^ n * X ^ (n * n + 2 * n) * Pm n * invOfUnit (Pp (n + 1)) 1

private theorem Pm_mul_inv (n : ℕ) : Pm n * invOfUnit (Pm n) 1 = 1 :=
  mul_invOfUnit _ _ (by simp [constantCoeff_Pm])

private theorem Pp_mul_inv (n : ℕ) : Pp n * invOfUnit (Pp n) 1 = 1 :=
  mul_invOfUnit _ _ (by simp [constantCoeff_Pp])

private theorem G_neg_one_prefix (n : ℕ) : G (-1) 1 2 = Pm n * G (-1) (2 * n + 1) 2 := by
  rw [G_prefix (-1) 1 (by norm_num) n, show 1 + 2 * n = 2 * n + 1 by ring]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [map_neg, map_one]
  rw [show 1 + 2 * k = 2 * k + 1 by ring]
  ring

private theorem G_one_prefix (n : ℕ) : G 1 1 2 = Pp n * G 1 (2 * n + 1) 2 := by
  rw [G_prefix 1 1 (by norm_num) n, show 1 + 2 * n = 2 * n + 1 by ring]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [map_one, one_mul]
  rw [show 1 + 2 * k = 2 * k + 1 by ring]

/-- `∑_k q^{(k-n)^2} / (q^2;q^2)_k`. -/
private noncomputable def Fs (n : ℤ) : ℤ⟦X⟧ :=
  ssum fun k : ℕ => (1 : ℤ⟦X⟧) * X ^ (((k : ℤ) - n).natAbs ^ 2) * iqp 2 k

/-- `∑_i (-1)^i q^{(i+m)^2} / (q^2;q^2)_i`. -/
private noncomputable def Js (m : ℤ) : ℤ⟦X⟧ :=
  ssum fun i : ℕ => (-1 : ℤ⟦X⟧) ^ i * X ^ (((i : ℤ) + m).natAbs ^ 2) * iqp 2 i

private theorem natAbs_sq_cast (x : ℤ) : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
  push_cast [Int.natCast_natAbs, sq_abs]; rfl

private theorem sq_le_natAbs_sq_add (k : ℕ) (n : ℤ) :
    k ≤ (((k : ℤ) - n).natAbs ^ 2) + n.natAbs + 1 := by
  have h : (k : ℤ) ≤ (((k : ℤ) - n).natAbs ^ 2 : ℕ) + n.natAbs + 1 := by
    rw [natAbs_sq_cast]
    have h2 : n ≤ (n.natAbs : ℤ) := Int.le_natAbs
    nlinarith [sq_nonneg ((k : ℤ) - n - 1), sq_nonneg ((k : ℤ) - n)]
  omega

private theorem cf_Fs (n : ℤ) :
    CF fun k : ℕ => (1 : ℤ⟦X⟧) * X ^ (((k : ℤ) - n).natAbs ^ 2) * iqp 2 k :=
  cf_of_dvd (fun k => ((k : ℤ) - n).natAbs ^ 2)
    (fun m => (Set.finite_Iic (m + n.natAbs + 1)).subset fun k hk => by
      simp only [Set.mem_ofPred_eq] at hk
      have := sq_le_natAbs_sq_add k n
      simp only [Set.mem_Iic]; omega)
    fun k => ⟨1 * iqp 2 k, by ring⟩

private theorem cf_Js (m : ℤ) :
    CF fun i : ℕ => (-1 : ℤ⟦X⟧) ^ i * X ^ (((i : ℤ) + m).natAbs ^ 2) * iqp 2 i :=
  cf_of_dvd (fun i => ((i : ℤ) + m).natAbs ^ 2)
    (fun m' => (Set.finite_Iic (m' + m.natAbs + 1)).subset fun i hi => by
      simp only [Set.mem_ofPred_eq] at hi
      have := sq_le_natAbs_sq_add i (-m)
      rw [sub_neg_eq_add, Int.natAbs_neg] at this
      simp only [Set.mem_Iic]; omega)
    fun i => ⟨(-1) ^ i * iqp 2 i, by ring⟩

private theorem Fs_zero : Fs 0 = G 1 1 2 := by
  unfold Fs G
  apply ssum_congr
  intro k
  simp only [sub_zero, Int.natAbs_natCast, map_one, one_pow]
  have h : ((k ^ 2 : ℕ) : ℚ) = ((2 * k.choose 2 + 1 * k : ℕ) : ℚ) := by
    push_cast [Nat.cast_choose_two]; ring
  have e : k ^ 2 = 2 * k.choose 2 + 1 * k := by exact_mod_cast h
  rw [e]

private theorem Js_zero : Js 0 = G (-1) 1 2 := by
  unfold Js G
  apply ssum_congr
  intro i
  simp only [add_zero, Int.natAbs_natCast, map_neg, map_one]
  have h : ((i ^ 2 : ℕ) : ℚ) = ((2 * i.choose 2 + 1 * i : ℕ) : ℚ) := by
    push_cast [Nat.cast_choose_two]; ring
  have e : i ^ 2 = 2 * i.choose 2 + 1 * i := by exact_mod_cast h
  rw [e]

private theorem Fs_succ (n : ℕ) : Fs ((n : ℤ) + 1) = (1 + X ^ (2 * n + 1)) * Fs n := by
  have hsh := ssum_shift (by norm_num : 1 ≤ 2) (fun _ => (1 : ℤ⟦X⟧))
    (fun k => ((k : ℤ) - (n + 1)).natAbs ^ 2) (cf_Fs _)
    (cf_of_dvd (fun k => ((k : ℤ) - (n + 1)).natAbs ^ 2)
      (fun m => (Set.finite_Iic (m + (n + 1 : ℤ).natAbs + 1)).subset fun k hk => by
        simp only [Set.mem_ofPred_eq] at hk
        have := sq_le_natAbs_sq_add k (n + 1)
        simp only [Set.mem_Iic]; omega)
      fun k => dvd_term (Nat.le_add_right _ _) _ _)
  unfold Fs
  rw [hsh, add_mul, one_mul, add_comm]
  congr 1
  · apply ssum_congr
    intro k
    push_cast
    rw [show (k : ℤ) + 1 - (n + 1) = k - n by ring]
  · rw [mul_ssum _ (cf_Fs _)]
    apply ssum_congr
    intro k
    have e : ((k : ℤ) - (n + 1)).natAbs ^ 2 + 2 * k = 2 * n + 1 + ((k : ℤ) - n).natAbs ^ 2 := by
      have h : ((((k : ℤ) - (n + 1)).natAbs ^ 2 + 2 * k : ℕ) : ℤ) =
          ((2 * n + 1 + ((k : ℤ) - n).natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast [sq_abs]; ring
      exact_mod_cast h
    rw [e, pow_add]
    ring

private theorem Js_neg_succ (n : ℕ) :
    Js (-((n : ℤ) + 1)) = (X ^ (2 * n + 1) - 1) * Js (-(n : ℤ)) := by
  have hsh := ssum_shift (by norm_num : 1 ≤ 2) (fun i => (-1 : ℤ⟦X⟧) ^ i)
    (fun i => ((i : ℤ) + -(n + 1)).natAbs ^ 2) (cf_Js _)
    (cf_of_dvd (fun i => ((i : ℤ) + -(n + 1)).natAbs ^ 2)
      (fun m => (Set.finite_Iic (m + (n + 1 : ℤ).natAbs + 1)).subset fun k hk => by
        simp only [Set.mem_ofPred_eq] at hk
        have := sq_le_natAbs_sq_add k (n + 1)
        rw [← sub_eq_add_neg] at hk
        simp only [Set.mem_Iic]; omega)
      fun k => dvd_term (Nat.le_add_right _ _) _ _)
  unfold Js
  rw [hsh, sub_mul, one_mul, sub_eq_add_neg]
  congr 1
  · rw [mul_ssum _ (cf_Js _)]
    apply ssum_congr
    intro i
    have e : ((i : ℤ) + -(n + 1)).natAbs ^ 2 + 2 * i = 2 * n + 1 + ((i : ℤ) + -n).natAbs ^ 2 := by
      have h : ((((i : ℤ) + -(n + 1)).natAbs ^ 2 + 2 * i : ℕ) : ℤ) =
          ((2 * n + 1 + ((i : ℤ) + -n).natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast [sq_abs]; ring
      exact_mod_cast h
    rw [e, pow_add]
    ring
  · rw [neg_eq_neg_one_mul (ssum _), mul_ssum _ (cf_Js _)]
    apply ssum_congr
    intro i
    push_cast
    rw [show (i : ℤ) + 1 + -(n + 1) = i + -n by ring, pow_succ]
    ring

private theorem Fs_nat (n : ℕ) : Fs n = Pp n * G 1 1 2 := by
  induction n with
  | zero => simp [Pp, Fs_zero]
  | succ n ih =>
    push_cast
    rw [Fs_succ, ih, show Pp (n + 1) = Pp n * (1 + X ^ (2 * n + 1)) from Finset.prod_range_succ _ _]
    ring

private theorem Js_nonpos (n : ℕ) : Js (-(n : ℤ)) = (-1) ^ n * Pm n * G (-1) 1 2 := by
  induction n with
  | zero => simp [Pm, Js_zero]
  | succ n ih =>
    push_cast
    rw [Js_neg_succ, ih,
      show Pm (n + 1) = Pm n * (1 - X ^ (2 * n + 1)) from Finset.prod_range_succ _ _]
    ring

private theorem Fs_neg (n : ℕ) : Fs (-((n : ℤ) + 1)) = X ^ ((n + 1) ^ 2) * G 1 (2 * n + 3) 2 := by
  unfold Fs G
  rw [mul_ssum _ (cf_monomial_iqp _ _ fun t => by have := choose_le (by norm_num : 1 ≤ 2) t; omega)]
  apply ssum_congr
  intro k
  simp only [map_one, one_pow, one_mul]
  have h1 : ((((k : ℤ) - -((n : ℤ) + 1)).natAbs ^ 2 : ℕ) : ℤ) = ((k + n + 1) ^ 2 : ℕ) := by
    rw [natAbs_sq_cast]; push_cast; ring
  have h2 : (((k + n + 1) ^ 2 : ℕ) : ℚ) =
      (((n + 1) ^ 2 + (2 * k.choose 2 + (2 * n + 3) * k) : ℕ) : ℚ) := by
    push_cast [Nat.cast_choose_two]; ring
  have e : ((k : ℤ) - -((n : ℤ) + 1)).natAbs ^ 2 =
      (n + 1) ^ 2 + (2 * k.choose 2 + (2 * n + 3) * k) := by
    have h1' : ((((k : ℤ) - -((n : ℤ) + 1)).natAbs ^ 2 : ℕ)) = (k + n + 1) ^ 2 := by
      exact_mod_cast h1
    have h2' : (k + n + 1) ^ 2 = (n + 1) ^ 2 + (2 * k.choose 2 + (2 * n + 3) * k) := by
      exact_mod_cast h2
    rw [h1', h2']
  rw [e, pow_add]
  ring

private theorem Js_pos (n : ℕ) : Js ((n : ℤ) + 1) = X ^ ((n + 1) ^ 2) * G (-1) (2 * n + 3) 2 := by
  unfold Js G
  rw [mul_ssum _ (cf_monomial_iqp _ _ fun t => by have := choose_le (by norm_num : 1 ≤ 2) t; omega)]
  apply ssum_congr
  intro i
  simp only [map_neg, map_one]
  have h1 : ((((i : ℤ) + ((n : ℤ) + 1)).natAbs ^ 2 : ℕ) : ℤ) = ((i + n + 1) ^ 2 : ℕ) := by
    rw [natAbs_sq_cast]; push_cast; ring
  have h2 : (((i + n + 1) ^ 2 : ℕ) : ℚ) =
      (((n + 1) ^ 2 + (2 * i.choose 2 + (2 * n + 3) * i) : ℕ) : ℚ) := by
    push_cast [Nat.cast_choose_two]; ring
  have e : ((i : ℤ) + ((n : ℤ) + 1)).natAbs ^ 2 =
      (n + 1) ^ 2 + (2 * i.choose 2 + (2 * n + 3) * i) := by
    have h1' : ((((i : ℤ) + ((n : ℤ) + 1)).natAbs ^ 2 : ℕ)) = (i + n + 1) ^ 2 := by
      exact_mod_cast h1
    have h2' : (i + n + 1) ^ 2 = (n + 1) ^ 2 + (2 * i.choose 2 + (2 * n + 3) * i) := by
      exact_mod_cast h2
    rw [h1', h2']
  rw [e, pow_add]
  ring

/-- `(q;q^2)_∞ (-q;q^2)_∞`. -/
private noncomputable def A1 : ℤ⟦X⟧ := G (-1) 1 2 * G 1 1 2

private theorem Tp_term (n : ℕ) : X * Tp n * A1 = Fs n * Js ((n : ℤ) + 1) := by
  rw [Fs_nat, Js_pos, A1, G_neg_one_prefix (n + 1), Tp, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
  have h := Pm_mul_inv (n + 1)
  rw [show (n + 1) ^ 2 = n * n + 2 * n + 1 by ring, pow_succ]
  linear_combination (X ^ (n * n + 2 * n) * X * Pp n * G (-1) (2 * n + 3) 2 * G 1 1 2) * h

private theorem Tm_term (n : ℕ) : X * Tm n * A1 = Fs (-((n : ℤ) + 1)) * Js (-(n : ℤ)) := by
  rw [Fs_neg, Js_nonpos, A1, G_one_prefix (n + 1), Tm, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
  have h := Pp_mul_inv (n + 1)
  rw [show (n + 1) ^ 2 = n * n + 2 * n + 1 by ring, pow_succ]
  linear_combination
    ((-1) ^ n * X ^ (n * n + 2 * n) * X * Pm n * G (-1) 1 2 * G 1 (2 * n + 3) 2) * h

/-! ### Splitting and regrouping sums -/

private theorem finsum_int_split {h : ℤ → ℤ} (hh : HasFiniteSupport h) :
    ∑ᶠ n, h n = ∑ᶠ k : ℕ, h k + ∑ᶠ k : ℕ, h (-((k : ℤ) + 1)) := by
  have hinj : Injective fun k : ℕ => -((k : ℤ) + 1) := fun a b hab => by simpa using hab
  rw [← finsum_mem_range (f := h) Nat.cast_injective, ← finsum_mem_range (f := h) hinj,
    ← finsum_mem_union' _ (hh.subset Set.inter_subset_right) (hh.subset Set.inter_subset_right),
    ← finsum_mem_univ]
  · apply finsum_mem_congr _ fun _ _ => rfl
    ext n
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    rcases Int.eq_nat_or_neg n with ⟨j, rfl | rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · cases j with
      | zero => exact Or.inl ⟨0, by simp⟩
      | succ j => exact Or.inr ⟨j, by push_cast; ring⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    simp only at hb
    omega

private theorem ssum_int_split (f : ℤ → ℤ⟦X⟧) (hf : CF f) :
    ssum f = ssum (fun k : ℕ => f k) + ssum (fun k : ℕ => f (-((k : ℤ) + 1))) := by
  ext m
  simp only [map_add, coeff_ssum]
  exact finsum_int_split (hf m)

private theorem ssum_even (g : ℕ → ℤ⟦X⟧) (hodd : ∀ t, g (2 * t + 1) = 0) :
    ssum g = ssum (fun t => g (2 * t)) := by
  ext m
  simp only [coeff_ssum]
  have hinj : Injective fun t : ℕ => 2 * t := fun a b h => by simpa using h
  rw [← finsum_mem_range (f := fun N => coeff m (g N)) hinj, ← finsum_mem_univ]
  apply finsum_mem_inter_support_eq'
  intro N hN
  simp only [Set.mem_univ, Set.mem_range, true_iff]
  rcases Nat.even_or_odd N with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, by omega⟩
  · exfalso
    apply hN
    simp [ht, hodd]

/-! ### The main identity -/

/-- The terms of `F_n J_{n+1}` as a triple series. -/
private noncomputable def Wt (q : ℤ × ℕ × ℕ) : ℤ⟦X⟧ :=
  ((1 : ℤ⟦X⟧) * X ^ (((q.2.1 : ℤ) - q.1).natAbs ^ 2) * iqp 2 q.2.1) *
    ((-1 : ℤ⟦X⟧) ^ q.2.2 * X ^ (((q.2.2 : ℤ) + (q.1 + 1)).natAbs ^ 2) * iqp 2 q.2.2)

private theorem sublevel_W (m : ℕ) :
    {q : ℤ × ℕ × ℕ |
      ((q.2.1 : ℤ) - q.1).natAbs ^ 2 + ((q.2.2 : ℤ) + (q.1 + 1)).natAbs ^ 2 ≤ m}.Finite := by
  apply ((Set.finite_Icc (-(m : ℤ)) m).prod ((Set.finite_Iic (2 * m)).prod
    (Set.finite_Iic (2 * m + 1)))).subset
  rintro ⟨n, k, i⟩ hq
  simp only [Set.mem_ofPred_eq] at hq
  have h1 : (((k : ℤ) - n).natAbs ^ 2 : ℕ) ≤ m := by omega
  have h2 : (((i : ℤ) + (n + 1)).natAbs ^ 2 : ℕ) ≤ m := by omega
  have h1' : ((k : ℤ) - n) ^ 2 ≤ m := by rw [← natAbs_sq_cast]; exact_mod_cast h1
  have h2' : ((i : ℤ) + (n + 1)) ^ 2 ≤ m := by rw [← natAbs_sq_cast]; exact_mod_cast h2
  have hk : (0 : ℤ) ≤ k := by positivity
  have hi : (0 : ℤ) ≤ i := by positivity
  have hkn : (k : ℤ) - n ≤ m := by nlinarith [sq_nonneg ((k : ℤ) - n - 1)]
  have hin : (i : ℤ) + (n + 1) ≤ m := by nlinarith [sq_nonneg ((i : ℤ) + n)]
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩

private theorem cf_Wt : CF Wt :=
  cf_of_dvd (fun q => ((q.2.1 : ℤ) - q.1).natAbs ^ 2 + ((q.2.2 : ℤ) + (q.1 + 1)).natAbs ^ 2)
    sublevel_W
    fun q => ⟨(-1) ^ q.2.2 * (iqp 2 q.2.1 * iqp 2 q.2.2), by unfold Wt; rw [pow_add]; ring⟩

private theorem Fs_mul_Js (n : ℤ) : Fs n * Js (n + 1) = ssum fun p : ℕ × ℕ => Wt (n, p) := by
  unfold Fs Js
  exact ssum_mul_ssum (cf_Fs n) (cf_Js (n + 1)) (cf_curry cf_Wt n)

/-- The triple series after the substitution `n = B + k`. -/
private noncomputable def W2 (q : ℤ × ℕ × ℕ) : ℤ⟦X⟧ :=
  (-1 : ℤ⟦X⟧) ^ q.2.2 * X ^ (q.1.natAbs ^ 2 + ((((q.2.1 + q.2.2 : ℕ)) : ℤ) + q.1 + 1).natAbs ^ 2) *
    (iqp 2 q.2.1 * iqp 2 q.2.2)

/-- `(B, k, i) ↦ (B + k, k, i)`. -/
private def shiftB : ℤ × ℕ × ℕ ≃ ℤ × ℕ × ℕ where
  toFun q := (q.1 + q.2.1, q.2)
  invFun q := (q.1 - q.2.1, q.2)
  left_inv q := by simp
  right_inv q := by simp

private theorem Wt_shiftB (q : ℤ × ℕ × ℕ) : Wt (shiftB q) = W2 q := by
  obtain ⟨B, k, i⟩ := q
  simp only [Wt, W2, shiftB, Equiv.coe_fn_mk]
  rw [show (k : ℤ) - (B + k) = -B by ring, Int.natAbs_neg,
    show (i : ℤ) + (B + k + 1) = ((k + i : ℕ) : ℤ) + B + 1 by push_cast; ring, pow_add]
  ring

private theorem cf_W2 : CF W2 := by
  intro m
  have h' : HasFiniteSupport fun q => coeff m (Wt (shiftB q)) :=
    Set.Finite.preimage (shiftB.injective.injOn) (cf_Wt m)
  simpa only [Wt_shiftB] using h'

/-- The regrouped double series. -/
private noncomputable def V2 (q : ℤ × ℕ) : ℤ⟦X⟧ :=
  X ^ (q.1.natAbs ^ 2 + (((2 * q.2 : ℕ) : ℤ) + q.1 + 1).natAbs ^ 2) * iqp 4 q.2

private theorem W2_regroup (B : ℤ) :
    ssum (fun p : ℕ × ℕ => W2 (B, p)) = ssum fun t : ℕ => V2 (B, t) := by
  rw [ssum_antidiag _ (cf_curry cf_W2 B)]
  have hgroup : ∀ N : ℕ, (∑ p ∈ Finset.antidiagonal N, W2 (B, p)) =
      X ^ (B.natAbs ^ 2 + ((N : ℤ) + B + 1).natAbs ^ 2) *
        ∑ p ∈ Finset.antidiagonal N, (-1) ^ p.2 * (iqp 2 p.1 * iqp 2 p.2) := by
    intro N
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    simp only [W2, hp]
    ring
  rw [ssum_congr hgroup, ssum_even]
  · apply ssum_congr
    intro t
    rw [(alt_conv (by norm_num : 1 ≤ 2) t).1, V2]
  · intro t
    rw [(alt_conv (by norm_num : 1 ≤ 2) t).2, mul_zero]

private theorem cf_V2 : CF V2 :=
  cf_of_dvd (fun q => q.1.natAbs ^ 2 + (((2 * q.2 : ℕ) : ℤ) + q.1 + 1).natAbs ^ 2)
    (fun m => by
      apply ((Set.finite_Icc (-(m : ℤ)) m).prod (Set.finite_Iic m)).subset
      rintro ⟨B, t⟩ hq
      simp only [Set.mem_ofPred_eq] at hq
      have h1 : ((B.natAbs ^ 2 : ℕ) : ℤ) ≤ m := by
        exact_mod_cast (le_trans (Nat.le_add_right _ _) hq)
      have h2 : (((((2 * t : ℕ) : ℤ) + B + 1).natAbs ^ 2 : ℕ) : ℤ) ≤ m := by
        exact_mod_cast (le_trans (Nat.le_add_left _ _) hq)
      rw [natAbs_sq_cast] at h1 h2
      push_cast at h2
      have ht : (0 : ℤ) ≤ t := by positivity
      have hB : B ≤ m := by nlinarith [sq_nonneg (B - 1)]
      have hB' : -B ≤ m := by nlinarith [sq_nonneg (B + 1)]
      have htm : 2 * (t : ℤ) + B + 1 ≤ m := by nlinarith [sq_nonneg (2 * (t : ℤ) + B)]
      simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
      refine ⟨⟨by omega, by omega⟩, by omega⟩)
    fun q => ⟨iqp 4 q.2, rfl⟩

/-- `(C, t) ↦ (C - t, t)`. -/
private def shiftC : ℤ × ℕ ≃ ℤ × ℕ where
  toFun q := (q.1 - q.2, q.2)
  invFun q := (q.1 + q.2, q.2)
  left_inv q := by simp
  right_inv q := by simp

private theorem V2_shiftC (q : ℤ × ℕ) : V2 (shiftC q) =
    X * ((X ^ (2 * (q.1 * (q.1 + 1)).toNat)) * (C (1 : ℤ) ^ q.2 * X ^ (4 * q.2.choose 2 + 4 * q.2) *
      iqp 4 q.2)) := by
  obtain ⟨C', t⟩ := q
  simp only [V2, shiftC, Equiv.coe_fn_mk, map_one, one_pow, one_mul]
  have hch : 4 * t.choose 2 + 4 * t = 2 * (t * t) + 2 * t := by
    have h : ((4 * t.choose 2 + 4 * t : ℕ) : ℚ) = ((2 * (t * t) + 2 * t : ℕ) : ℚ) := by
      push_cast [Nat.cast_choose_two]; ring
    exact_mod_cast h
  have hnn : 0 ≤ C' * (C' + 1) := by nlinarith [sq_nonneg (2 * C' + 1)]
  have e : (C' - t).natAbs ^ 2 + (((2 * t : ℕ) : ℤ) + (C' - t) + 1).natAbs ^ 2 =
      1 + (2 * (C' * (C' + 1)).toNat + (2 * (t * t) + 2 * t)) := by
    have h : (((C' - t).natAbs ^ 2 + (((2 * t : ℕ) : ℤ) + (C' - t) + 1).natAbs ^ 2 : ℕ) : ℤ) =
        ((1 + (2 * (C' * (C' + 1)).toNat + (2 * (t * t) + 2 * t)) : ℕ) : ℤ) := by
      push_cast [sq_abs, Int.toNat_of_nonneg hnn]
      ring
    exact_mod_cast h
  rw [hch, e, pow_add, pow_add, pow_one]
  ring

private theorem cf_mul_left {ι : Type*} (c : ℤ⟦X⟧) {f : ι → ℤ⟦X⟧} (hf : CF f) :
    CF fun i => c * f i := by
  intro m
  apply (Set.Finite.biUnion (Finset.antidiagonal m).finite_toSet fun p _ => hf p.2).subset
  intro i hi
  simp only [mem_support, coeff_mul] at hi
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_support]
  exact ⟨p, hp, fun h => hne (by rw [h, mul_zero])⟩

private theorem cf_Tp : CF Tp :=
  cf_of_dvd (fun n => n * n + 2 * n) (sublevel_nat fun t => by nlinarith)
    fun n => ⟨Pp n * invOfUnit (Pm (n + 1)) 1, by unfold Tp; ring⟩

private theorem cf_Tm : CF Tm :=
  cf_of_dvd (fun n => n * n + 2 * n) (sublevel_nat fun t => by nlinarith)
    fun n => ⟨(-1) ^ n * Pm n * invOfUnit (Pp (n + 1)) 1, by unfold Tm; ring⟩

private theorem main_identity :
    (ssum Tp + ssum Tm) * A1 = ramanujanThetaMonomial 1 4 0 * G 1 4 4 := by
  have hcfFJ : CF fun n : ℤ => Fs n * Js (n + 1) := by
    have h := cf_ssum_curry cf_Wt
    intro m
    simpa only [Fs_mul_Js] using h m
  have h1 : X * ((ssum Tp + ssum Tm) * A1) = ssum fun n : ℤ => Fs n * Js (n + 1) := by
    rw [ssum_int_split _ hcfFJ, show X * ((ssum Tp + ssum Tm) * A1) =
      X * ssum Tp * A1 + X * ssum Tm * A1 by ring, mul_ssum _ cf_Tp, mul_ssum _ cf_Tm,
      ssum_mul _ (cf_mul_left _ cf_Tp), ssum_mul _ (cf_mul_left _ cf_Tm)]
    congr 1
    · exact ssum_congr fun n => Tp_term n
    · apply ssum_congr
      intro n
      rw [Tm_term, show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring]
  have hcfab : CF fun q : ℤ × ℕ => X ^ (2 * (q.1 * (q.1 + 1)).toNat) *
      (C (1 : ℤ) ^ q.2 * X ^ (4 * q.2.choose 2 + 4 * q.2) * iqp 4 q.2) :=
    cf_prod_of_dvd (f := fun B : ℤ => X ^ (2 * (B * (B + 1)).toNat))
      (g := fun t : ℕ => C (1 : ℤ) ^ t * X ^ (4 * t.choose 2 + 4 * t) * iqp 4 t)
      (fun B => 2 * (B * (B + 1)).toNat) (fun t => t) (sublevel_tri (by norm_num))
      (sublevel_nat fun t => by omega) (fun B => dvd_rfl)
      (fun t => dvd_term (by omega) _ _)
  have hcfa : CF fun B : ℤ => X ^ (2 * (B * (B + 1)).toNat) :=
    cf_of_dvd (fun B => 2 * (B * (B + 1)).toNat) (sublevel_tri (by norm_num)) fun B => dvd_rfl
  have hcfb : CF fun t : ℕ => C (1 : ℤ) ^ t * X ^ (4 * t.choose 2 + 4 * t) * iqp 4 t :=
    cf_monomial_iqp _ _ fun t => by omega
  have h2 : (ssum fun n : ℤ => Fs n * Js (n + 1)) =
      X * (ramanujanThetaMonomial 1 4 0 * G 1 4 4) := by
    calc (ssum fun n : ℤ => Fs n * Js (n + 1))
          = ssum fun n : ℤ => ssum fun p : ℕ × ℕ => Wt (n, p) := ssum_congr Fs_mul_Js
      _ = ssum Wt := (ssum_curry Wt cf_Wt).symm
      _ = ssum W2 := by rw [← ssum_comp_equiv shiftB]; exact ssum_congr Wt_shiftB
      _ = ssum fun B : ℤ => ssum fun t : ℕ => V2 (B, t) := by
          rw [ssum_curry W2 cf_W2]; exact ssum_congr W2_regroup
      _ = ssum V2 := (ssum_curry V2 cf_V2).symm
      _ = ssum fun q : ℤ × ℕ => X * (X ^ (2 * (q.1 * (q.1 + 1)).toNat) *
            (C (1 : ℤ) ^ q.2 * X ^ (4 * q.2.choose 2 + 4 * q.2) * iqp 4 q.2)) := by
          rw [← ssum_comp_equiv shiftC]; exact ssum_congr V2_shiftC
      _ = X * (ramanujanThetaMonomial 1 4 0 * G 1 4 4) := by
          rw [← mul_ssum _ hcfab, theta_eq_ssum (by norm_num : 1 ≤ 2), G,
            ssum_mul_ssum hcfa hcfb hcfab]
  have h3 : X * ((ssum Tp + ssum Tm) * A1) =
      X * (ramanujanThetaMonomial 1 4 0 * G 1 4 4) := h1.trans h2
  exact mul_left_cancel₀ X_ne_zero h3

/-! ### Back to `v(q)` -/

private theorem mockThetaV_eq : mockThetaV = X * ssum Tp := by
  rw [mul_ssum _ cf_Tp]
  ext m
  rw [mockThetaV, coeff_mk, coeff_ssum, map_sum,
    finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
  · apply Finset.sum_congr rfl
    intro n _
    congr 1
    rw [Tp, Pp, Pm, show (n + 1) ^ 2 = n * n + 2 * n + 1 by ring, pow_succ]
    ring
  · intro n hn
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hn
    change coeff m (X * Tp n) = 0
    rw [Tp, show X * (X ^ (n * n + 2 * n) * Pp n * invOfUnit (Pm (n + 1)) 1) =
      X ^ (n * n + 2 * n + 1) * (Pp n * invOfUnit (Pm (n + 1)) 1) by ring, coeff_X_pow_mul']
    split_ifs with h'
    · exfalso; nlinarith
    · rfl

private theorem rescale_ssum {ι : Type*} (a : ℤ) (f : ι → ℤ⟦X⟧) :
    rescale a (ssum f) = ssum fun i => rescale a (f i) := by
  ext m
  simp only [coeff_rescale, coeff_ssum, mul_finsum]

private theorem rescale_Pp (n : ℕ) : rescale (-1 : ℤ) (Pp n) = Pm n := by
  rw [Pp, Pm, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [map_add, map_one, map_pow, rescale_neg_one_X, Odd.neg_pow ⟨k, rfl⟩, sub_eq_add_neg]

private theorem rescale_Pm (n : ℕ) : rescale (-1 : ℤ) (Pm n) = Pp n := by
  rw [Pp, Pm, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [map_sub, map_one, map_pow, rescale_neg_one_X, Odd.neg_pow ⟨k, rfl⟩, sub_neg_eq_add]

private theorem rescale_inv_Pm (n : ℕ) :
    rescale (-1 : ℤ) (invOfUnit (Pm n) 1) = invOfUnit (Pp n) 1 := by
  have h1 : rescale (-1 : ℤ) (invOfUnit (Pm n) 1) * Pp n = 1 := by
    rw [← rescale_Pm, ← map_mul, mul_comm, Pm_mul_inv, map_one]
  have h2 : invOfUnit (Pp n) 1 * Pp n = 1 := by rw [mul_comm, Pp_mul_inv]
  have hne : Pp n ≠ 0 := by
    intro h
    have := constantCoeff_Pp n
    rw [h, map_zero] at this
    exact zero_ne_one this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private theorem rescale_Tp (n : ℕ) : rescale (-1 : ℤ) (X * Tp n) = -(X * Tm n) := by
  simp only [Tp, Tm, map_mul]
  have hsign : (-1 : ℤ⟦X⟧) ^ (n * n + 2 * n) = (-1) ^ n := by
    rw [pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    rcases neg_one_pow_eq_or ℤ⟦X⟧ n with h | h <;> simp [h]
  rw [rescale_Pp, rescale_inv_Pm, map_pow, rescale_neg_one_X, neg_pow X, hsign]
  ring

private theorem rescale_mockThetaV : rescale (-1 : ℤ) mockThetaV = -(X * ssum Tm) := by
  rw [mockThetaV_eq, mul_ssum _ cf_Tp, rescale_ssum, mul_ssum _ cf_Tm]
  rw [ssum_congr rescale_Tp]
  ext m
  simp only [coeff_ssum, map_neg]
  rw [← finsum_neg_distrib]

private theorem two_mul_coeff_odd (m : ℕ) :
    2 * coeff (2 * m + 1) mockThetaV = coeff (2 * m) (ssum Tp + ssum Tm) := by
  have h1 : coeff (2 * m + 1) mockThetaV = coeff (2 * m) (ssum Tp) := by
    rw [mockThetaV_eq, coeff_succ_X_mul]
  have h2 := congrArg (coeff (2 * m + 1)) rescale_mockThetaV
  rw [coeff_rescale, map_neg, coeff_succ_X_mul, pow_succ, pow_mul] at h2
  simp only [neg_one_sq, one_pow, one_mul, neg_mul, neg_inj] at h2
  rw [map_add, ← h1, ← h2]
  ring

private theorem S_eq : ssum Tp + ssum Tm = G 1 4 4 ^ 3 * ramanujanThetaMonomial 1 2 0 := by
  have hA : A1 = G (-1) 2 4 := by
    rw [A1, mul_comm]
    exact G_mul_neg (by norm_num : 1 ≤ 2) 1 le_rfl
  have hP1 : ramanujanThetaMonomial 1 2 0 * A1 = 2 * G (-1) 4 4 := by
    rw [psi_eq (le_refl 1), hA]
    have h1 := G_odd_distinct (by norm_num : 1 ≤ 2)
    have h2 := G_mul_neg (by norm_num : 1 ≤ 2) 2 (by norm_num)
    simp only [show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl] at h1 h2 ⊢
    linear_combination (2 * G 1 2 2 * G (-1) 2 2) * h1 + 2 * h2
  have hmain := main_identity
  rw [psi_eq (by norm_num : 1 ≤ 2)] at hmain
  simp only [show 2 * 2 = 4 by rfl] at hmain
  have hAne : A1 ≠ 0 := by rw [hA]; exact G_ne_zero (-1) (by norm_num) 4
  apply mul_right_cancel₀ hAne
  rw [hmain, mul_assoc (G 1 4 4 ^ 3), hP1]
  ring

private theorem tri_mod_six (B : ℤ) : (B * (B + 1)) % 6 ≠ 4 := by
  have h : ∀ x : ZMod 6, x * (x + 1) ≠ 4 := by decide
  intro hB
  apply h B
  have : ((B * (B + 1) : ℤ) : ZMod 6) = ((4 : ℤ) : ZMod 6) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa using hB
  push_cast at this
  exact this

private theorem coeff_Psi_one (b : ℕ) (hb : b % 6 = 4) :
    coeff b (ramanujanThetaMonomial 1 2 0) = 0 := by
  rw [theta_eq_ssum (le_refl 1), coeff_ssum]
  apply finsum_eq_zero_of_forall_eq_zero
  intro B
  rw [one_mul, coeff_X_pow]
  split_ifs with h
  · exfalso
    have hnn : 0 ≤ B * (B + 1) := by nlinarith [sq_nonneg (2 * B + 1)]
    have : B * (B + 1) = b := by rw [h, Int.toNat_of_nonneg hnn]
    apply tri_mod_six B
    rw [this]
    omega
  · rfl

private theorem coeff_S_mod_three (n : ℕ) : coeff (6 * n + 4) (ssum Tp + ssum Tm) ≡ 0 [ZMOD 3] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set φ : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  have hG : G 1 4 4 = expand 2 two_ne_zero (G 1 2 2) := by
    have := G_expand 1 (m := 2) two_ne_zero (c := 2) (by norm_num) 2 (by norm_num)
    simpa using this
  have hfrob : ∀ f : (ZMod 3)⟦X⟧, f ^ 3 = expand 3 (by norm_num) f := by
    intro f
    rw [← map_frobenius_expand (p := 3), ZMod.frobenius_zmod, PowerSeries.map_id]
    rfl
  have hmap : map φ (ssum Tp + ssum Tm) =
      expand 3 (by norm_num) (expand 2 two_ne_zero (map φ (G 1 2 2))) *
        map φ (ramanujanThetaMonomial 1 2 0) := by
    rw [S_eq, map_mul, map_pow, hG, map_expand, hfrob]
  have hc : coeff (6 * n + 4) (map φ (ssum Tp + ssum Tm)) = 0 := by
    rw [hmap, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_expand]
    split_ifs with h3
    · rw [coeff_expand]
      split_ifs with h2
      · rw [show coeff p.2 (map φ (ramanujanThetaMonomial 1 2 0)) =
            φ (coeff p.2 (ramanujanThetaMonomial 1 2 0)) from coeff_map _ _ _,
          coeff_Psi_one p.2 (by omega), map_zero, mul_zero]
      · rw [zero_mul]
    · rw [zero_mul]
  rw [coeff_map] at hc
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc
  exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast this)

private theorem G_neg_diagonal {k : ℕ} (hk : 1 ≤ k) : G (-1) k k = qEulerProduct k := by
  have hone : G (-1) 1 1 = pentagonalSeries ℤ := by
    ext m
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    let r := N + m
    have hp := hs (Finset.range r) (hN.trans (Finset.range_subset_range.mpr (by unfold r; omega)))
    rw [← hp, G_prefix (-1) 1 le_rfl r]
    simp only [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg, add_comm 1]
    rw [← sub_eq_zero, ← map_sub]
    apply X_pow_dvd_iff.mp _ m (show m < r + 1 by unfold r; omega)
    rw [← mul_sub_one]
    exact dvd_mul_of_dvd_right (X_pow_dvd_G_sub_one _ _ _) _
  have h := G_expand (-1) (Nat.ne_of_gt hk) le_rfl 1 le_rfl
  simpa only [mul_one, hone, qEulerProduct_eq_expand k (Nat.ne_of_gt hk)] using h

/-- If an integer power series `F` satisfies `f₁ f₂ F = f₄³` for the Euler products `fₖ`,
then its coefficient at `3n+2` is the coefficient of `v` at `6n+5`. -/
public theorem coeff_six_mul_add_five_of_euler_product (F : ℤ⟦X⟧)
    (hF : qEulerProduct 1 * qEulerProduct 2 * F = qEulerProduct 4 ^ 3) (n : ℕ) :
    coeff (6 * n + 5) mockThetaV = coeff (3 * n + 2) F := by
  have h2 := G_mul_neg (by decide : 1 ≤ 2) 2 (by decide)
  have h4 := G_mul_neg (by decide : 1 ≤ 4) 4 (by decide)
  have hex := congrArg (expand 2 two_ne_zero) hF
  rw [map_mul, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
    expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
    expand_qEulerProduct 2 4 two_ne_zero (by decide), ← G_neg_diagonal (by decide : 1 ≤ 2 * 1),
    ← G_neg_diagonal (by decide : 1 ≤ 2 * 2), ← G_neg_diagonal (by decide : 1 ≤ 2 * 4)] at hex
  have hS : ssum Tp + ssum Tm = 2 * expand 2 two_ne_zero F := by
    rw [S_eq, psi_eq le_rfl]
    apply mul_left_cancel₀ (mul_ne_zero (G_ne_zero (-1) (by decide : 1 ≤ 2) 2)
      (G_ne_zero (-1) (by decide : 1 ≤ 4) 4))
    change G 1 2 2 * G (-1) 2 2 = G (-1) 4 4 at h2
    change G 1 4 4 * G (-1) 4 4 = G (-1) 8 8 at h4
    change G (-1) 2 2 * G (-1) 4 4 * expand 2 two_ne_zero F = G (-1) 8 8 ^ 3 at hex
    rw [mul_left_comm _ (2 : ℤ⟦X⟧) (expand _ _ F), hex, ← h4]
    change G (-1) 2 2 * G (-1) 4 4 *
      (G 1 4 4 ^ 3 * (2 * G 1 2 2 ^ 2 * G (-1) 2 2)) = _
    rw [← h2]
    ring
  have hc := two_mul_coeff_odd (3 * n + 2)
  rw [hS, coeff_ofNat_mul, coeff_expand_mul, show 2 * (3 * n + 2) + 1 = 6 * n + 5 by omega] at hc
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hc

private theorem plus_mul_euler {d : ℕ} (hd : 1 ≤ d) :
    G 1 d d * qEulerProduct d = qEulerProduct (2 * d) := by
  rw [← G_neg_diagonal hd, ← G_neg_diagonal (by omega : 1 ≤ 2 * d)]
  exact G_mul_neg hd d hd

end mockThetaV_coeff_six_mul_add_five_mod_three

open mockThetaV_coeff_six_mul_add_five_mod_three in
/-- **The coefficients of $q^{6n+5}$ in $v(q)$ are divisible by 3.** Let $P_v(n)$ be the
coefficient of $q^n$ in the eighth-order mock theta function $v(q)$. Then
$P_v(6n+5) \equiv 0 \pmod 3$ for every $n \ge 0$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 2 (i) (`integers-2025-A72-thm-2`). -/
public theorem mockThetaV_coeff_six_mul_add_five_mod_three (n : ℕ) :
    coeff (6 * n + 5) mockThetaV ≡ 0 [ZMOD 3] := by
  have h := two_mul_coeff_odd (3 * n + 2)
  rw [show 2 * (3 * n + 2) + 1 = 6 * n + 5 by ring, show 2 * (3 * n + 2) = 6 * n + 4 by ring] at h
  have h3 := Int.modEq_zero_iff_dvd.mp (coeff_S_mod_three n)
  rw [← h] at h3
  exact Int.modEq_zero_iff_dvd.mpr (by omega)

open mockThetaV_coeff_six_mul_add_five_mod_three in
/-- **Sign difference of the eighth-order mock theta function $v$.** Let $v(q)$ be the
eighth-order mock theta function and let $f_k = \prod_{j \ge 1} (1 - q^{kj})$. Then
$f_2 f_4 (v(q) - v(-q)) = 2 q f_8^3$.

Sources:
- R. J. McIntosh, *Second Order Mock Theta Functions*,
  [§2, (7), p. 286](https://doi.org/10.4153/cmb-2007-028-9),
  gives the sign difference for $V_1 = v$ and attributes it to Gordon and McIntosh,
  [*Some Eighth Order Mock Theta Functions*, p. 323](https://doi.org/10.1112/S0024610700008735).
  Writing $(-q^d; q^d)_\infty = f_{2d} / f_d$ gives the displayed form after clearing denominators.
- Biswas and Saikia, *Arithmetic Properties of the Coefficients of Some Mock Theta Functions*,
  [Theorem 1, (18), p. 6](https://math.colgate.edu/~integers/z72/z72.pdf#page=6), give the
  equivalent generating function for the odd coefficients. -/
public theorem qEulerProduct_mul_mockThetaV_sub_rescale :
    qEulerProduct 2 * qEulerProduct 4 * (mockThetaV - rescale (-1 : ℤ) mockThetaV) =
      2 * X * qEulerProduct 8 ^ 3 := by
  have diff : mockThetaV - rescale (-1 : ℤ) mockThetaV = X * (ssum Tp + ssum Tm) := by
    rw [rescale_mockThetaV, mockThetaV_eq, sub_neg_eq_add, mul_add]
  have h₂ : G 1 2 2 * qEulerProduct 2 = qEulerProduct 4 := plus_mul_euler (by decide : 1 ≤ 2)
  have h₄ : G 1 4 4 * qEulerProduct 4 = qEulerProduct 8 := plus_mul_euler (by decide : 1 ≤ 4)
  rw [diff, S_eq, psi_eq (by decide : 1 ≤ 1)]
  change qEulerProduct 2 * qEulerProduct 4 *
    (X * (G 1 4 4 ^ 3 * (2 * G 1 2 2 ^ 2 * G (-1) 2 2))) = _
  rw [G_neg_diagonal (by decide : 1 ≤ 2), ← h₄]
  linear_combination 2 * X * G 1 4 4 ^ 3 * qEulerProduct 4 *
    (G 1 2 2 * qEulerProduct 2 + qEulerProduct 4) * h₂

end

end MetaMathlibExt
