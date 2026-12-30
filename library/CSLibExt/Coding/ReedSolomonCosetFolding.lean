/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import CSLibExt.Coding.ReedSolomonCosetDefs
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum

/-!
# Reed–Solomon folding over multiplicative cosets

## Main statements

* `Cslib.CodingTheory.ReedSolomon.coset_folding_of_field`.
* `Cslib.CodingTheory.ReedSolomon.coset_folding`.
-/

namespace Cslib.CodingTheory.ReedSolomon

open Polynomial

section Components

variable {F : Type*} [Field F]

/-- The polynomial `∑ r, X ^ r * q r (X ^ a)` of a family `q` of `a` polynomials. -/
private noncomputable def assemble (a : ℕ) (q : Fin a → F[X]) : F[X] :=
  ∑ r : Fin a, X ^ r.val * expand F a (q r)

/-- Dividing by `X ^ r` shifts the coefficients down by `r`. -/
private theorem coeff_divByMonic_X_pow (p : F[X]) (r j : ℕ) :
    (p /ₘ X ^ r).coeff j = p.coeff (j + r) := by
  have h : (p %ₘ X ^ r).coeff (j + r) = 0 := by
    refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ (monic_X_pow r)).trans_le ?_)
    rw [degree_X_pow]
    exact_mod_cast Nat.le_add_left r j
  conv_rhs => rw [← modByMonic_add_div p (X ^ r)]
  rw [coeff_add, h, zero_add, coeff_X_pow_mul]

/-- Coefficient `a * m + r` of the assembled polynomial is coefficient `m` of `q r`. -/
private theorem coeff_assemble {a : ℕ} (q : Fin a → F[X]) (m : ℕ) (r : Fin a) :
    (assemble a q).coeff (a * m + r) = (q r).coeff m := by
  have ha : 0 < a := r.pos
  rw [assemble, finsetSum_coeff, Finset.sum_eq_single r]
  · rw [coeff_X_pow_mul', ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel,
      coeff_expand_mul' ha]
  · intro s _ hs
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_expand ha, ite_eq_right]
      rintro ⟨c, hc⟩
      have h1 : (r.val + a * m) % a = (s.val + a * c) % a := by congr 1; omega
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt,
        Nat.mod_eq_of_lt s.isLt] at h1
      exact hs (Fin.ext h1.symm)
    · rfl
  · simp

private theorem coeff_assemble' {a : ℕ} (ha : 0 < a) (q : Fin a → F[X]) (t : ℕ) :
    (assemble a q).coeff t = (q ⟨t % a, Nat.mod_lt t ha⟩).coeff (t / a) := by
  conv_lhs => rw [← Nat.div_add_mod t a]
  exact coeff_assemble q (t / a) ⟨t % a, Nat.mod_lt t ha⟩

/-- The components of an assembled polynomial are the assembled family. -/
private theorem components_assemble {a : ℕ} (q : Fin a → F[X]) (r : Fin a) :
    contract a (assemble a q /ₘ X ^ r.val) = q r := by
  ext m
  rw [coeff_contract r.pos.ne', coeff_divByMonic_X_pow, mul_comm m a, coeff_assemble]

/-- Every polynomial is assembled from its components. -/
private theorem assemble_components {a : ℕ} (ha : 0 < a) (P : F[X]) :
    assemble a (fun r : Fin a => contract a (P /ₘ X ^ r.val)) = P := by
  ext t
  rw [coeff_assemble' ha, coeff_contract ha.ne', coeff_divByMonic_X_pow, mul_comm (t / a) a,
    Nat.div_add_mod]

private theorem eval_assemble {a : ℕ} (q : Fin a → F[X]) (x : F) :
    (assemble a q).eval x = ∑ r : Fin a, x ^ r.val * (q r).eval (x ^ a) := by
  simp [assemble, eval_finsetSum, expand_eval]

private theorem degree_assemble_lt {a N : ℕ} (ha : 0 < a) {q : Fin a → F[X]}
    (hq : ∀ r, (q r).degree < N) : (assemble a q).degree < (a * N : ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro t ht
  rw [coeff_assemble' ha]
  refine coeff_eq_zero_of_degree_lt ((hq _).trans_le ?_)
  have : N ≤ t / a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact ht)
  exact_mod_cast this

/-- Orthogonality: for a primitive `a`-th root `ζ` and `y ≠ 0`, the sum over the fiber
`y * ζ ^ j` of `x ^ s / x ^ r` is `a` when `s = r` and `0` otherwise. -/
private theorem sum_fiber_pow {a : ℕ} {ζ : F} (hζ : IsPrimitiveRoot ζ a) {y : F} (hy : y ≠ 0)
    (r s : Fin a) :
    ∑ j : Fin a, ((y * ζ ^ j.val) ^ r.val)⁻¹ * (y * ζ ^ j.val) ^ s.val =
      if s = r then (a : F) else 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero r.pos.ne'
  have hterm (j : ℕ) : ((y * ζ ^ j) ^ r.val)⁻¹ * (y * ζ ^ j) ^ s.val =
      (y ^ r.val)⁻¹ * y ^ s.val * ((ζ ^ r.val)⁻¹ * ζ ^ s.val) ^ j := by
    rw [mul_pow, mul_pow, mul_inv, mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm j r.val, mul_comm j s.val]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((ζ ^ r.val)⁻¹ * ζ ^ s.val) ^ j) a]
  split_ifs with hsr
  · subst hsr
    simp [inv_mul_cancel₀ (pow_ne_zero _ hy), inv_mul_cancel₀ (pow_ne_zero _ hζ0)]
  · have hw : (ζ ^ r.val)⁻¹ * ζ ^ s.val ≠ 1 := by
      rw [Ne, inv_mul_eq_one₀ (pow_ne_zero _ hζ0)]
      exact fun h => hsr (Fin.ext (hζ.pow_inj r.isLt s.isLt h).symm)
    have hwa : ((ζ ^ r.val)⁻¹ * ζ ^ s.val) ^ a = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm r.val a, mul_comm s.val a, pow_mul,
        pow_mul, hζ.pow_eq_one, one_pow, one_pow, inv_one, one_mul]
    rw [geom_sum_eq hw, hwa, sub_self, zero_div, mul_zero]

end Components

/-- **Reed–Solomon folding over multiplicative cosets, over any field.** Let $F$ be a field, let
$a$ and $N$ be positive integers, let $g \in F$ be nonzero and let $\omega \in F$ be a primitive
$aN$-th root of unity. Write $\alpha_i = g \omega^i$ for $i < aN$ (`cosetPoints`) and
$\beta_i = (g \omega^i)^a$ for $i < N$ (`poweredCosetPoints`). Then $\alpha$ and $\beta$ are
injective, so they take $aN$ and $N$ distinct values, and the values of $\beta$ are the $a$-th
powers of the values of $\alpha$. For each value $y$ of $\alpha$, the $a$ points $y \omega^{jN}$
with $j < a$ are distinct, and they are exactly the values $x$ of $\alpha$ with $x^a = y^a$. For
$k \le N$, the Reed–Solomon codes on the points $\alpha$ with parameter $ak$ and on the points
$\beta$ with parameter $k$ have dimensions $ak$ and $k$.

Let $f \in F^{aN}$ be a word, with components $c_0, \dots, c_{a-1}$ (`cosetComponents`). They
have degree less than $N$, they satisfy $f_i = \sum_{r < a} \alpha_i^r c_r(\alpha_i^a)$ for every
$i < aN$, every family of $a$ polynomials of degree less than $N$ with this property is the
family of components, and for $i < N$ and $r < a$

$$c_r(\beta_i) = a^{-1} \sum_{j < a} (\alpha_{jN + i}^r)^{-1} f_{jN + i}.$$

If moreover $f$ lies in the Reed–Solomon code on the points $\alpha$ with parameter $ak$ for some
$k \le N$, then its components have degree less than $k$, and for every $z \in F$ its fold with
challenge $z$ (`cosetFold`), the word whose entry $i < N$ is $\sum_{r < a} z^r c_r(\beta_i)$, lies
in the Reed–Solomon code on the points $\beta$ with parameter $k$.

Unlike `coset_folding`, this statement does not assume $F$ finite.

Source: derived here. -/
public theorem coset_folding_of_field {F : Type*} [Field F] (a N : ℕ)
    (ha : 0 < a) (hN : 0 < N) (g ω : F) (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) :
    let α := cosetPoints a N g ω
    let β := poweredCosetPoints a N g ω
    Function.Injective α ∧
    (Set.range α).ncard = a * N ∧
    Function.Injective β ∧
    Set.range β = (fun x : F ↦ x ^ a) '' Set.range α ∧
    (Set.range β).ncard = N ∧
    (∀ y ∈ Set.range α,
      Function.Injective (fun j : Fin a ↦ y * ω ^ (j.val * N)) ∧
      {x : F | x ∈ Set.range α ∧ x ^ a = y ^ a} =
        Set.range (fun j : Fin a ↦ y * ω ^ (j.val * N))) ∧
    (∀ k : ℕ, k ≤ N →
      Module.finrank F (code α (a * k)) = a * k ∧
      Module.finrank F (code β k) = k) ∧
    ∀ f : Fin (a * N) → F,
      let c := cosetComponents a N g ω f
      (∀ r, (c r).degree < N) ∧
      (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (c r).eval (α i ^ a)) ∧
      (∀ (i : Fin N) (r : Fin a),
        (c r).eval (β i) = (a : F)⁻¹ * ∑ j : Fin a,
          (α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * f (finProdFinEquiv (j, i))) ∧
      (∀ q : Fin a → Polynomial F,
        (∀ r, (q r).degree < N) →
        (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (q r).eval (α i ^ a)) → q = c) ∧
      (∀ k : ℕ, k ≤ N → f ∈ code α (a * k) →
        (∀ r, (c r).degree < k) ∧
        ∀ z : F, cosetFold a N g ω f z ∈ code β k) := by
  intro α β
  have hα : ∀ i, α i = g * ω ^ i.val := cosetPoints_apply a N g ω
  have hβ : ∀ i, β i = (g * ω ^ i.val) ^ a := poweredCosetPoints_apply a N g ω
  have haN : 0 < a * N := Nat.mul_pos ha hN
  have hω0 : ω ≠ 0 := hω.ne_zero haN.ne'
  have hωa : IsPrimitiveRoot (ω ^ a) N := hω.pow haN rfl
  have hωN : IsPrimitiveRoot (ω ^ N) a := hω.pow haN (mul_comm a N)
  have hωaN : ω ^ (a * N) = 1 := hω.pow_eq_one
  have hmodN (n : ℕ) : (ω ^ a) ^ n = (ω ^ a) ^ (n % N) := by
    conv_lhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hωa.pow_eq_one, one_pow, one_mul]
  have hmoda (n : ℕ) : (ω ^ N) ^ n = (ω ^ N) ^ (n % a) := by
    conv_lhs => rw [← Nat.div_add_mod n a, pow_add, pow_mul, hωN.pow_eq_one, one_pow, one_mul]
  have hmodaN (n : ℕ) : ω ^ n = ω ^ (n % (a * N)) := by
    conv_lhs => rw [← Nat.div_add_mod n (a * N), pow_add, pow_mul, hωaN, one_pow, one_mul]
  have hβ' (i : Fin N) : β i = g ^ a * (ω ^ a) ^ i.val := by
    rw [hβ, mul_pow, ← pow_mul, ← pow_mul, mul_comm a i.val]
  have hαa (i : Fin (a * N)) : α i ^ a = g ^ a * (ω ^ a) ^ i.val := by
    rw [hα, mul_pow, ← pow_mul, ← pow_mul, mul_comm a i.val]
  have hpowN (j : ℕ) : ω ^ (j * N) = (ω ^ N) ^ j := by rw [← pow_mul, mul_comm]
  have h1 : Function.Injective α := by
    intro i j h
    rw [hα, hα] at h
    exact Fin.ext (hω.pow_inj i.isLt j.isLt (mul_left_cancel₀ hg h))
  have h3 : Function.Injective β := by
    intro i j h
    rw [hβ', hβ'] at h
    exact Fin.ext (hωa.pow_inj i.isLt j.isLt (mul_left_cancel₀ (pow_ne_zero a hg) h))
  have h4 : Set.range β = (fun x : F ↦ x ^ a) '' Set.range α := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨α ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left N ha)⟩, ⟨_, rfl⟩, ?_⟩
      simp only [hα, hβ]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨⟨i.val % N, Nat.mod_lt _ hN⟩, ?_⟩
      simp only [hβ', hαa]
      rw [← hmodN]
  refine ⟨h1, ?_, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective h1, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Set.ncard_range_of_injective h3, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro y ⟨i₀, rfl⟩
    have hy : α i₀ ≠ 0 := by rw [hα]; exact mul_ne_zero hg (pow_ne_zero _ hω0)
    refine ⟨fun j j' h => ?_, ?_⟩
    · simp only [hpowN] at h
      exact Fin.ext (hωN.pow_inj j.isLt j'.isLt (mul_left_cancel₀ hy h))
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hx⟩
      have hi₀ : i₀.val ≤ i.val + a * N := by have := i₀.isLt; omega
      obtain ⟨e, he⟩ : ∃ e, e = i.val + a * N - i₀.val := ⟨_, rfl⟩
      have hsplit : ω ^ i.val = ω ^ i₀.val * ω ^ e := by
        rw [← pow_add, he, Nat.add_sub_cancel' hi₀, pow_add, hωaN, mul_one]
      have hea : (ω ^ e) ^ a = 1 := by
        have hx' : (ω ^ i.val) ^ a = (ω ^ i₀.val) ^ a := by
          rw [hα, hα, mul_pow, mul_pow] at hx
          exact mul_left_cancel₀ (pow_ne_zero a hg) hx
        have h' : (ω ^ i₀.val) ^ a * (ω ^ e) ^ a = (ω ^ i₀.val) ^ a * 1 := by
          rw [← mul_pow, ← hsplit, mul_one, hx']
        exact mul_left_cancel₀ (pow_ne_zero a (pow_ne_zero _ hω0)) h'
      rw [← pow_mul, hω.pow_eq_one_iff_dvd, mul_comm e a] at hea
      obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left ha hea
      refine ⟨⟨t % a, Nat.mod_lt _ ha⟩, ?_⟩
      change α i₀ * ω ^ ((t % a) * N) = α i
      rw [hpowN, ← hmoda, ← pow_mul, ← ht, hα, hα, hsplit, mul_assoc]
    · rintro ⟨j, rfl⟩
      refine ⟨⟨⟨(i₀.val + j.val * N) % (a * N), Nat.mod_lt _ haN⟩, ?_⟩, ?_⟩
      · change α ⟨_, _⟩ = α i₀ * ω ^ (j.val * N)
        simp only [hα]
        rw [← hmodaN, pow_add, mul_assoc]
      · change (α i₀ * ω ^ (j.val * N)) ^ a = α i₀ ^ a
        rw [mul_pow, ← pow_mul, show j.val * N * a = a * N * j.val by ring, pow_mul, hωaN,
          one_pow, mul_one]
  · intro k hk
    exact ⟨finrank_code h1 (Nat.mul_le_mul_left a hk), finrank_code h3 hk⟩
  · intro f c
    have hinj : Set.InjOn α (Finset.univ : Finset (Fin (a * N))) := h1.injOn
    have hc (r : Fin a) :
        c r = contract a (Lagrange.interpolate Finset.univ α f /ₘ X ^ r.val) :=
      cosetComponents_eq a N g ω f r
    have hPeval (i : Fin (a * N)) : (Lagrange.interpolate Finset.univ α f).eval (α i) = f i :=
      Lagrange.eval_interpolate_at_node f hinj (Finset.mem_univ i)
    have hPdeg : (Lagrange.interpolate Finset.univ α f).degree < (a * N : ℕ) := by
      have := Lagrange.degree_interpolate_lt f hinj
      rwa [Finset.card_univ, Fintype.card_fin] at this
    -- The interpolating polynomial `P` of `f` is `∑ r, X ^ r * c r (X ^ a)`: its coefficient at
    -- `a * m + r` is coefficient `m` of component `r`.
    have hPc : Lagrange.interpolate Finset.univ α f = assemble a c := by
      rw [show c = fun r : Fin a => contract a (Lagrange.interpolate Finset.univ α f /ₘ
        X ^ r.val) from funext hc]
      exact (assemble_components ha _).symm
    have hdecomp (i : Fin (a * N)) : f i = ∑ r : Fin a, α i ^ r.val * (c r).eval (α i ^ a) := by
      rw [← hPeval, hPc, eval_assemble]
    have ha0 : (a : F) ≠ 0 := by
      have : NeZero a := ⟨ha.ne'⟩
      exact hωN.neZero'.out
    refine ⟨fun r => ?_, hdecomp, fun i r => ?_, fun q hq hfq => ?_, fun k hk hf => ?_⟩
    · rw [hc, degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_contract ha.ne', coeff_divByMonic_X_pow]
      refine coeff_eq_zero_of_degree_lt (hPdeg.trans_le ?_)
      have : a * N ≤ m * a + r.val :=
        Nat.le_add_right_of_le (by rw [mul_comm m a]; exact Nat.mul_le_mul_left a hm)
      exact_mod_cast this
    · -- The inverse DFT: expand `f` on the fiber `g * ω ^ i * (ω ^ N) ^ j` by the decomposition
      -- and sum over `j`, using the orthogonality of the powers of the primitive `a`-th root
      -- `ω ^ N`.
      have hx (j : Fin a) : α (finProdFinEquiv (j, i)) = (g * ω ^ i.val) * (ω ^ N) ^ j.val := by
        rw [hα, finProdFinEquiv_apply_val, pow_add, ← hpowN, mul_comm N j.val, mul_assoc]
      have hxa (j : Fin a) : α (finProdFinEquiv (j, i)) ^ a = β i := by
        rw [hx, mul_pow, ← pow_mul, mul_comm j.val a, pow_mul, hωN.pow_eq_one, one_pow, mul_one,
          hβ]
      have hrw (j : Fin a) :
          (α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * f (finProdFinEquiv (j, i)) =
            ∑ s : Fin a, (c s).eval (β i) *
              ((α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * α (finProdFinEquiv (j, i)) ^ s.val) := by
        rw [hdecomp, hxa, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      have hy : g * ω ^ i.val ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hω0)
      simp_rw [hrw]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hx, sum_fiber_pow hωN hy r]
      rw [Finset.sum_eq_single r (fun s _ hs => by rw [ite_eq_right hs, mul_zero]) (by simp),
        ite_eq_left rfl, mul_comm, mul_inv_cancel_right₀ ha0]
    · have hQ : assemble a q = Lagrange.interpolate Finset.univ α f := by
        refine Lagrange.eq_interpolate_of_eval_eq f hinj ?_ fun i _ => ?_
        · rw [Finset.card_univ, Fintype.card_fin]
          exact degree_assemble_lt ha hq
        · rw [eval_assemble, ← hfq]
      funext r
      rw [hc, ← hQ, components_assemble]
    · obtain ⟨p, hp, hpf⟩ := mem_code.mp hf
      have hpP : p = Lagrange.interpolate Finset.univ α f := by
        refine Lagrange.eq_interpolate_of_eval_eq f hinj ?_ fun i _ => ?_
        · rw [Finset.card_univ, Fintype.card_fin]
          exact hp.trans_le (by exact_mod_cast Nat.mul_le_mul_left a hk)
        · rw [← hpf]
          rfl
      have hck (r : Fin a) : (c r).degree < k := by
        rw [hc, ← hpP, degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_contract ha.ne', coeff_divByMonic_X_pow]
        refine coeff_eq_zero_of_degree_lt (hp.trans_le ?_)
        have : a * k ≤ m * a + r.val :=
          Nat.le_add_right_of_le (by rw [mul_comm m a]; exact Nat.mul_le_mul_left a hm)
        exact_mod_cast this
      refine ⟨hck, fun z => mem_code.mpr ⟨∑ r : Fin a, C (z ^ r.val) * c r, ?_, ?_⟩⟩
      · have hmem : ∑ r : Fin a, C (z ^ r.val) * c r ∈ degreeLT F k :=
          Submodule.sum_mem _ fun r _ => by
            rw [← smul_eq_C_mul]
            exact Submodule.smul_mem _ _ (mem_degreeLT.mpr (hck r))
        exact mem_degreeLT.mp hmem
      · funext i
        rw [cosetFold_apply]
        simp only [encode, eval_finsetSum, eval_mul, eval_C]
        rfl

-- `coset_folding_of_field` proves this statement without assuming `F` finite.
/-- **Reed–Solomon folding over multiplicative cosets.** Over a finite field, let `a` and `N`
be positive, `g` nonzero, and `ω` a primitive `(a * N)`-th root. The coset `D = g⟨ω⟩` has
`a * N` points and its powered coset `Dᵃ` has `N` points. Each fiber above `y ^ a` consists
of the `a` distinct points `y * ω ^ (j * N)`.

Every word on `D` has unique component polynomials of degree `< N` satisfying
`f(x) = ∑ r, x ^ r * fᵣ(x ^ a)`. Their values are the inverse DFT on each fiber, and this
identity recovers the original word. The degree bound specifies the unique polynomial
representatives of the component words. Folding combines them as `∑ r, z ^ r * fᵣ`.
For `k ≤ N`, the Reed–Solomon codes have dimensions `a * k` and `k`, respectively;
every codeword in the former has components of degree `< k` and folds into the latter
for every challenge `z`.

Source: E. Ben-Sasson, I. Bentov, Y. Horesh and M. Riabzev,
"Fast Reed–Solomon Interactive Oracle Proofs of Proximity", ICALP 2018. -/
@[nolint unusedArguments]
public theorem coset_folding {F : Type*} [Field F] [Finite F] (a N : ℕ)
    (ha : 0 < a) (hN : 0 < N) (g ω : F) (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) :
    let α := cosetPoints a N g ω
    let β := poweredCosetPoints a N g ω
    Function.Injective α ∧
    (Set.range α).ncard = a * N ∧
    Function.Injective β ∧
    Set.range β = (fun x : F ↦ x ^ a) '' Set.range α ∧
    (Set.range β).ncard = N ∧
    (∀ y ∈ Set.range α,
      Function.Injective (fun j : Fin a ↦ y * ω ^ (j.val * N)) ∧
      {x : F | x ∈ Set.range α ∧ x ^ a = y ^ a} =
        Set.range (fun j : Fin a ↦ y * ω ^ (j.val * N))) ∧
    (∀ k : ℕ, k ≤ N →
      Module.finrank F (code α (a * k)) = a * k ∧
      Module.finrank F (code β k) = k) ∧
    ∀ f : Fin (a * N) → F,
      let c := cosetComponents a N g ω f
      (∀ r, (c r).degree < N) ∧
      (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (c r).eval (α i ^ a)) ∧
      (∀ (i : Fin N) (r : Fin a),
        (c r).eval (β i) = (a : F)⁻¹ * ∑ j : Fin a,
          (α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * f (finProdFinEquiv (j, i))) ∧
      (∀ q : Fin a → Polynomial F,
        (∀ r, (q r).degree < N) →
        (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (q r).eval (α i ^ a)) → q = c) ∧
      (∀ k : ℕ, k ≤ N → f ∈ code α (a * k) →
        (∀ r, (c r).degree < k) ∧
        ∀ z : F, cosetFold a N g ω f z ∈ code β k) :=
  coset_folding_of_field a N ha hN g ω hg hω

end Cslib.CodingTheory.ReedSolomon
