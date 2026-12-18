/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CSLibExt.Crypto.Protocols.BGW.ShareAlgebra
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Linearity, multiplicativity and privacy of Shamir sharing

For Shamir sharing with threshold `t` over a field `F`, in the form
`Cslib.Crypto.Protocols.SecretSharing.Shamir.share` gives it (party `i` receives
`f(α i)` with `f(X) = z + X * q(X)` and `q` of degree less than `t` built from the
randomness):

- `share_add`, `share_smul`: shares are additive and homogeneous in the pair
  (randomness, secret);
- `reconstruct_eq_sum`: reconstruction from a coalition `S` is the linear functional
  with the Lagrange weights at zero;
- `exists_share_eq_linear_combination`: for every coalition `L` with at least `t`
  parties, each share is a fixed linear combination of the secret and the shares of `L`;
- `exists_product_polynomial`, `reconstruct_univ_mul`: pointwise products of shares
  lie on a polynomial of degree at most `2 * t` with constant term the product of the
  secrets, which full reconstruction recovers when `2 * t` is below the number of parties;
- `viewDistOf_uniformOfFintype_eq`, `map_uniformOfFintype_jointView_eq`: under uniform
  randomness, every coalition of at most `t` parties sees a uniform vector of shares,
  and for several secrets shared with independent randomness a uniform matrix.

`shamir_sharing_properties` collects all of them.

## References

* [A. Shamir, *How to Share a Secret*, Comm. ACM 22(11) (1979), 612–613][shamir1979share]
  (not read; unverified).
* [M. Ben-Or, S. Goldwasser, A. Wigderson, *Completeness Theorems for Non-Cryptographic
  Fault-Tolerant Distributed Computation*, STOC 1988, 1–10][benor1988completeness]
  (not read; unverified).
* [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure
  Multiparty Computation* (§3.1–§3.2, pp. 68–70; §4.1, p. 72; §6.7, p. 135)][asharov2017fullproof].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
  (§22.1, pp. 926–929)][boneh2023graduate].
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Shamir shares are additive in the pair (randomness, secret): sharing `z + z'` with
randomness `r + r'` gives each party the sum of its shares of `z` with `r` and of `z'`
with `r'`.

Source: [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure
Multiparty Computation* (§4.1, addition gate, p. 72)][asharov2017fullproof], stated there
for the sharing polynomials. -/
theorem share_add (params : Params F Party) (r r' : Randomness params) (z z' : F)
    (i : Party) :
    share params (r + r') (z + z') i = share params r z i + share params r' z' i := by
  simp only [share, Polynomial.sharingPolynomial_eval, Polynomial.tailPolynomial_add,
    _root_.Polynomial.eval_add]
  ring

/-- Shamir shares are homogeneous in the pair (randomness, secret): sharing `c * z` with
randomness `c • r` gives each party `c` times its share of `z` with `r`, for every `c`,
`c = 0` included.

Source: [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure
Multiparty Computation* (§4.1, multiplication-by-a-constant gate,
p. 72)][asharov2017fullproof], stated there for the sharing polynomials. -/
theorem share_smul (params : Params F Party) (c : F) (r : Randomness params) (z : F)
    (i : Party) :
    share params (c • r) (c * z) i = c * share params r z i := by
  have htail : Polynomial.tailPolynomial params.threshold (c • r) =
      c • Polynomial.tailPolynomial params.threshold r := by
    simp [Polynomial.tailPolynomial]
  simp only [share, Polynomial.sharingPolynomial_eval, htail, _root_.Polynomial.eval_smul,
    smul_eq_mul]
  ring

private theorem eval_zero_basisDivisor (x y : F) :
    (_root_.Lagrange.basisDivisor x y).eval 0 = y / (y - x) := by
  rw [_root_.Lagrange.basisDivisor, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
    _root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C,
    div_eq_mul_inv, ← neg_sub x y, inv_neg]
  ring

/-- Reconstruction from a coalition `S` is the linear functional with the Lagrange weights
at zero: for every coalition `S` and every vector `σ` of values indexed by `S`,
`reconstruct params S σ = ∑ i ∈ S, (∏ j ∈ S.erase i, α j / (α j - α i)) * σ i`.
No size condition on `S` is needed for this identity.

Source: [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§22.1.1, Lemma 22.1 and the combining algorithm after it, p. 928)][boneh2023graduate],
stated there for `t`-element sets over `ℤ_q`; the form for every coalition is derived here. -/
theorem reconstruct_eq_sum [DecidableEq Party] (params : Params F Party) (S : Finset Party)
    (σ : S → F) :
    reconstruct params S σ =
      ∑ i : S, (∏ j ∈ S.erase i, params.point j / (params.point j - params.point i)) *
        σ i := by
  have hprod : ∀ i : S,
      ∏ j ∈ (Finset.univ : Finset S).erase i,
          params.point j / (params.point j - params.point i) =
        ∏ j ∈ S.erase i, params.point j / (params.point j - params.point i) := by
    intro i
    have himage : ((Finset.univ : Finset S).erase i).image Subtype.val = S.erase i := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨fun h => hy (Subtype.ext h), y.2⟩
      · rintro ⟨hx, hS⟩
        exact ⟨⟨x, hS⟩, fun h => hx (congrArg Subtype.val h), rfl⟩
    rw [← himage, Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
  have hrec : reconstruct params S σ =
      (_root_.Lagrange.interpolate Finset.univ (fun i : S => params.point i) σ).constantCoeff := by
    unfold reconstruct Polynomial.reconstruct
    congr
    funext a b
    exact Subsingleton.elim _ _
  rw [hrec, _root_.Lagrange.interpolate_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.Polynomial.constantCoeff_apply, _root_.Polynomial.coeff_zero_eq_eval_zero,
    _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, _root_.Lagrange.basis,
    _root_.Polynomial.eval_prod, mul_comm, ← hprod i]
  congr 1
  exact Finset.prod_congr (by ext x; simp) fun j _ => eval_zero_basisDivisor _ _

/-- For every coalition `L` with at least `t` parties and every party `j`, the share of
`j` is a fixed linear combination of the secret and the shares of `L`: there are `a` and
`b`, depending only on the parameters, `L` and `j`, with
`share r z j = a * z + ∑ i ∈ L, b i * share r z i` for all randomness `r` and secrets `z`.

Source: [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§22.1.1, Lemma 22.1, p. 928)][boneh2023graduate], stated there over `ℤ_q`; the instance
with the nodes `0` and `α i` for `i ∈ L` is derived here. -/
theorem exists_share_eq_linear_combination (params : Params F Party) (L : Finset Party)
    (hL : params.threshold ≤ L.card) (j : Party) :
    ∃ (a : F) (b : L → F), ∀ (r : Randomness params) (z : F),
      share params r z j = a * z + ∑ i : L, b i * share params r z i := by
  classical
  let v : Option L → F := fun o => o.elim 0 fun i => params.point i
  have hv : Set.InjOn v (Finset.univ : Finset (Option L)) := by
    intro x _ y _ hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact absurd hxy.symm (params.point_nonzero y)
    | some x =>
      cases y with
      | none => exact absurd hxy (params.point_nonzero x)
      | some y => exact congrArg some (Subtype.ext (params.point_injective hxy))
  refine ⟨(_root_.Lagrange.basis Finset.univ v none).eval (params.point j),
    fun i => (_root_.Lagrange.basis Finset.univ v (some i)).eval (params.point j),
    fun r z => ?_⟩
  set f := Polynomial.sharingPolynomial z (Polynomial.tailPolynomial params.threshold r)
  have hdeg : f.degree < (Finset.univ : Finset (Option L)).card := by
    refine lt_of_lt_of_le
      (Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ z params.threshold r) ?_
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_coe]
    exact_mod_cast Nat.succ_le_succ hL
  have hf := _root_.Lagrange.eq_interpolate hv hdeg
  have heval : ∀ x : F, f.eval x =
      ∑ k : Option L, f.eval (v k) * (_root_.Lagrange.basis Finset.univ v k).eval x := by
    intro x
    conv_lhs => rw [hf]
    rw [_root_.Lagrange.interpolate_apply, _root_.Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_C]
  have hz : f.eval 0 = z := by simp [f]
  change f.eval (params.point j) = _
  rw [heval, Fintype.sum_option]
  simp only [v, Option.elim, hz]
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  rfl

/-- Pointwise products of Shamir shares lie on a polynomial of degree at most `2 * t`
whose constant term is the product of the secrets: for all randomness `r`, `r'` and
secrets `a`, `b` there is `h` with `h.natDegree ≤ 2 * t`, `h.eval 0 = a * b` and
`share r a i * share r' b i = h.eval (α i)` for every party `i`.

Source: [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure
Multiparty Computation* (§4.1, multiplication gate, p. 72)][asharov2017fullproof]. -/
theorem exists_product_polynomial (params : Params F Party) (r r' : Randomness params)
    (a b : F) :
    ∃ h : _root_.Polynomial F, h.natDegree ≤ 2 * params.threshold ∧ h.eval 0 = a * b ∧
      ∀ i, share params r a i * share params r' b i = h.eval (params.point i) := by
  refine ⟨Polynomial.sharingPolynomial a (Polynomial.tailPolynomial params.threshold r) *
    Polynomial.sharingPolynomial b (Polynomial.tailPolynomial params.threshold r'),
    ?_, ?_, fun i => ?_⟩
  · exact CSLibExt.Crypto.Protocols.BGW.natDegree_mul_le_two_mul _ _ _
      (Polynomial.natDegree_sharingPolynomial_le _ _
        (Polynomial.tailPolynomial_degree_lt _ _))
      (Polynomial.natDegree_sharingPolynomial_le _ _
        (Polynomial.tailPolynomial_degree_lt _ _))
  · simp
  · simp only [share, _root_.Polynomial.eval_mul]

/-- When `2 * t` is below the number of parties, Lagrange reconstruction from all parties
applied to the pointwise products of two Shamir sharings returns the product of the
secrets. The case `n ≤ 2 * t` is excluded by the hypothesis.

Source: [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure
Multiparty Computation* (§6.7, the observation before Protocol 6.17, (6.9),
p. 135)][asharov2017fullproof], phrased there with the first row of the inverse
Vandermonde matrix. -/
theorem reconstruct_univ_mul (params : Params F Party)
    (hcard : 2 * params.threshold < Fintype.card Party) (r r' : Randomness params)
    (a b : F) :
    reconstruct params Finset.univ
        (fun i => share params r a i * share params r' b i) = a * b := by
  obtain ⟨h, hdeg, h0, hmul⟩ := exists_product_polynomial params r r' a b
  have hx : Function.Injective (fun i : (Finset.univ : Finset Party) => params.point i) :=
    fun i j hij => Subtype.ext (params.point_injective hij)
  have hdeg' : h.degree < Fintype.card (Finset.univ : Finset Party) := by
    rw [Fintype.card_coe, Finset.card_univ]
    exact lt_of_le_of_lt (_root_.Polynomial.degree_le_natDegree)
      (by exact_mod_cast lt_of_le_of_lt hdeg hcard)
  have hσ : (fun i : (Finset.univ : Finset Party) =>
      share params r a i * share params r' b i) =
        fun i : (Finset.univ : Finset Party) => h.eval (params.point i) :=
    funext fun i => hmul i
  unfold reconstruct
  rw [hσ, Polynomial.reconstruct_eq_constantCoeff_of_eval_eq hx hdeg',
    _root_.Polynomial.constantCoeff_apply, _root_.Polynomial.coeff_zero_eq_eval_zero, h0]

/-- A coalition of at most `t` parties can shift its shares by any vector by a shift of
the randomness. -/
private theorem exists_shift (params : Params F Party) (I : Finset Party)
    (hI : I.card ≤ params.threshold) (d : I → F) :
    ∃ δ : Randomness params, ∀ (r : Randomness params) (z : F) (i : I),
      share params (r + δ) z i = share params r z i + d i := by
  classical
  set q := _root_.Lagrange.interpolate I.attach (fun i : I => params.point i)
    (fun i => d i / params.point i)
  have hinj : Set.InjOn (fun i : I => params.point i) (I.attach : Finset I) :=
    fun i _ j _ hij => Subtype.ext (params.point_injective hij)
  have hdeg : q.degree < params.threshold := by
    refine lt_of_lt_of_le (_root_.Lagrange.degree_interpolate_lt _ hinj) ?_
    rw [Finset.card_attach]
    exact_mod_cast hI
  refine ⟨_root_.Polynomial.degreeLTEquiv F params.threshold
    ⟨q, _root_.Polynomial.mem_degreeLT.2 hdeg⟩, fun r z i => ?_⟩
  have htail : Polynomial.tailPolynomial params.threshold
      (_root_.Polynomial.degreeLTEquiv F params.threshold
        ⟨q, _root_.Polynomial.mem_degreeLT.2 hdeg⟩) = q := by
    simp [Polynomial.tailPolynomial]
  have hq : q.eval (params.point i) = d i / params.point i :=
    _root_.Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_attach _ i)
  simp only [share, Polynomial.sharingPolynomial_eval, Polynomial.tailPolynomial_add,
    _root_.Polynomial.eval_add, htail, hq]
  field_simp [params.point_nonzero i]
  ring

/-- A translation-invariant distribution on a finite additive group is uniform. -/
private theorem eq_uniformOfFintype_of_map_add {H : Type*} [AddGroup H] [Fintype H]
    [Nonempty H] (μ : PMF H) (hμ : ∀ d : H, μ.map (· + d) = μ) :
    μ = uniformOfFintype H := by
  have hconst : ∀ h : H, μ h = μ 0 := by
    intro h
    have hmap : (μ.map (· + h)) h = μ 0 := by
      rw [PMF.map_apply, tsum_eq_single 0]
      · simp
      · intro a ha
        split_ifs with hh
        · exact absurd (by simpa using (congrArg (· - h) hh).symm) ha
        · rfl
    rw [← hmap, hμ h]
  have hsum : ∑ h : H, μ h = 1 := by
    have h1 := μ.tsum_coe
    rwa [tsum_fintype] at h1
  have hcard : μ 0 * (Fintype.card H : ENNReal) = 1 := by
    rw [← hsum, Finset.sum_congr rfl fun h _ => hconst h, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm]
  ext h
  rw [hconst h, uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left hcard

/-- Perfect privacy in its uniform form: under uniformly random coefficients, the shares
of every coalition `I` with at most `t` parties are uniformly distributed on `F^I`, for
every secret. For `t = 0` only the empty coalition qualifies.

Source: [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure
Multiparty Computation* (§3.2, Claim 3.1 and Corollary 3.2, p. 69)][asharov2017fullproof];
[D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§22.1.2, Theorem 22.3, p. 929)][boneh2023graduate], stated there over `ℤ_q`. -/
theorem viewDistOf_uniformOfFintype_eq [Fintype F] [DecidableEq Party]
    (params : Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold) (z : F) :
    viewDistOf (uniformOfFintype (Randomness params)) (share params) I z =
      uniformOfFintype (I → F) := by
  apply eq_uniformOfFintype_of_map_add
  intro d
  obtain ⟨δ, hδ⟩ := exists_shift params I hI d
  unfold viewDistOf
  rw [PMF.map_comp]
  have hcomp : ((· + d) ∘ fun r : Randomness params => fun i : I => share params r z i) =
      (fun r : Randomness params => fun i : I => share params r z i) ∘ (· + δ) := by
    funext r i
    simp [hδ]
  rw [hcomp, ← PMF.map_comp]
  exact congrArg _ ((uniformTailSampler params).map_add_eq_self δ)

/-- Perfect privacy for several secrets: if `κ` secrets `z k` are shared with independent
uniformly random coefficients (one uniform draw from `(Randomness params)^κ`), the joint
shares of every coalition `I` with at most `t` parties are uniformly distributed on
`(F^I)^κ`. The case `κ = 0` is included.

Source: [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure
Multiparty Computation* (§3.2, Claim 3.3, p. 70)][asharov2017fullproof], which states that
this joint distribution is the same for every two vectors of secrets; its uniformity is
derived here. -/
theorem map_uniformOfFintype_jointView_eq [Fintype F] [DecidableEq Party]
    (params : Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold) (κ : ℕ)
    (z : Fin κ → F) :
    (uniformOfFintype (Fin κ → Randomness params)).map
        (fun R => fun k (i : I) => share params (R k) (z k) i) =
      uniformOfFintype (Fin κ → I → F) := by
  apply eq_uniformOfFintype_of_map_add
  intro d
  choose δ hδ using fun k => exists_shift params I hI (d k)
  rw [PMF.map_comp]
  have hcomp : ((· + d) ∘ fun R : Fin κ → Randomness params =>
        fun k (i : I) => share params (R k) (z k) i) =
      (fun R : Fin κ → Randomness params => fun k (i : I) => share params (R k) (z k) i) ∘
        (· + δ) := by
    funext R k i
    simp [hδ]
  rw [hcomp, ← PMF.map_comp]
  congr 1
  simpa using Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.addRight δ : (Fin κ → Randomness params) ≃ (Fin κ → Randomness params))

/-- **Linearity, multiplicativity and privacy of Shamir sharing.** Let `F` be a finite field
and let `params : Params F Party` give a threshold `t` below the number `n` of parties and
pairwise distinct, nonzero evaluation points `α i`. Party `i` receives
`share params r z i = f(α i)` with `f(X) = z + X * q(X)`, where `q` is the polynomial of
degree less than `t` whose coefficients are the randomness `r`; `t = 0` and `n = t + 1` are
allowed.

(i) *Linearity.* `share (r + r') (z + z') i = share r z i + share r' z' i` and
`share (c • r) (c * z) i = c * share r z i`; for every coalition `S` and every vector `σ`
indexed by `S`, `reconstruct params S σ = ∑ i ∈ S, λ i * σ i` with the Lagrange weights at
zero `λ i = ∏ j ∈ S.erase i, α j / (α j - α i)`; and for every coalition `L` with at least
`t` parties and every party `j` there are `a` and `b`, independent of `r` and `z`, with
`share r z j = a * z + ∑ i ∈ L, b i * share r z i`.

(ii) *Multiplicativity.* For all `r`, `r'`, `a`, `b`, the products
`share r a i * share r' b i` are the values at the `α i` of a polynomial of degree at most
`2 * t` with constant term `a * b`, and when `2 * t < n`, reconstruction from all parties
applied to these products returns `a * b`.

(iii) *Privacy.* Under uniformly random coefficients, for every coalition `I` with at most
`t` parties and every secret, the shares of `I` are uniformly distributed on `F^I`; and for
`κ` secrets shared with independent uniform coefficients, the joint shares of `I` are
uniformly distributed on `(F^I)^κ`.

Source: [A. Shamir, *How to Share a Secret*, Comm. ACM 22(11) (1979),
612–613][shamir1979share] (not read; unverified), for the scheme.
[M. Ben-Or, S. Goldwasser, A. Wigderson, *Completeness Theorems for Non-Cryptographic
Fault-Tolerant Distributed Computation*, STOC 1988, 1–10][benor1988completeness]
(not read; unverified), for the use of (i) and (ii) in multiparty computation.
[G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure Multiparty
Computation*, J. Cryptology 30 (2017)][asharov2017fullproof]: the additivity, homogeneity
and degree-`2 * t` product (§4.1, p. 72); reconstruction of the product from all `n`
products (§6.7, (6.9), p. 135); privacy of at most `t` shares (§3.2, Claim 3.1 and
Corollary 3.2, p. 69); the joint view of several secrets is the same for every two vectors
of secrets (§3.2, Claim 3.3, p. 70), and its uniformity is derived here.
[D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§22.1, pp. 926–929)][boneh2023graduate], over `ℤ_q`: reconstruction as a Lagrange
combination and the linear combination of the secret and the shares of `L`, as instances of
Lemma 22.1 (p. 928), and uniformity of at most `t` shares (Theorem 22.3, p. 929). -/
theorem shamir_sharing_properties [Fintype F] [DecidableEq Party] (params : Params F Party) :
    (∀ (r r' : Randomness params) (z z' : F) (i : Party),
      share params (r + r') (z + z') i = share params r z i + share params r' z' i) ∧
    (∀ (c : F) (r : Randomness params) (z : F) (i : Party),
      share params (c • r) (c * z) i = c * share params r z i) ∧
    (∀ (S : Finset Party) (σ : S → F), reconstruct params S σ =
      ∑ i : S, (∏ j ∈ S.erase i, params.point j / (params.point j - params.point i)) *
        σ i) ∧
    (∀ L : Finset Party, params.threshold ≤ L.card → ∀ j : Party,
      ∃ (a : F) (b : L → F), ∀ (r : Randomness params) (z : F),
        share params r z j = a * z + ∑ i : L, b i * share params r z i) ∧
    (∀ (r r' : Randomness params) (a b : F),
      ∃ h : _root_.Polynomial F, h.natDegree ≤ 2 * params.threshold ∧ h.eval 0 = a * b ∧
        ∀ i, share params r a i * share params r' b i = h.eval (params.point i)) ∧
    (2 * params.threshold < Fintype.card Party → ∀ (r r' : Randomness params) (a b : F),
      reconstruct params Finset.univ
        (fun i => share params r a i * share params r' b i) = a * b) ∧
    (∀ I : Finset Party, I.card ≤ params.threshold → ∀ z : F,
      viewDistOf (uniformOfFintype (Randomness params)) (share params) I z =
        uniformOfFintype (I → F)) ∧
    (∀ I : Finset Party, I.card ≤ params.threshold → ∀ (κ : ℕ) (z : Fin κ → F),
      (uniformOfFintype (Fin κ → Randomness params)).map
          (fun R => fun k (i : I) => share params (R k) (z k) i) =
        uniformOfFintype (Fin κ → I → F)) :=
  ⟨share_add params, share_smul params, reconstruct_eq_sum params,
    exists_share_eq_linear_combination params,
    exists_product_polynomial params, reconstruct_univ_mul params,
    viewDistOf_uniformOfFintype_eq params, map_uniformOfFintype_jointView_eq params⟩

end Cslib.Crypto.Protocols.SecretSharing.Shamir
