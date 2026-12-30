/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.CRC
public import CSLibExt.Coding.Hadamard
public import CSLibExt.Coding.Hamming74
public import CSLibExt.Coding.LinearCode
public import CSLibExt.Coding.ReedSolomon
public import MathlibExt.Combinatorics.Coding.HammingSpherePacking
public import MathlibExt.Combinatorics.Coding.Plotkin
public import MathlibExt.Combinatorics.Coding.PlotkinBound
public import MathlibExt.Combinatorics.Coding.SingletonBound

/-!
# Classical codes and bounds: where they are and what they assume

This file is documentation: it adds no declarations. It lists the declarations for linear codes,
the Hamming, Singleton and Plotkin bounds, and the Reed-Solomon, Hadamard, Hamming (7,4) and CRC
codes, each with the hypotheses it takes and the tests that exercise it; importing this file
imports all of them. `CSLibExtTest/Coding/ClassicalCodingAuditTests.lean` restates each statement
below with the provider's hypotheses passed by name, so a provider change that adds or renames
a hypothesis or instance, or changes a conclusion or definition, breaks that file; dropping an
instance does not.

Conventions: `LinearCode F ι` is `Submodule F (ι → F)` for a field `F` and any type `ι`. Minimum
distances are infima in `ℕ∞` and are `⊤` for a code with at most one codeword. In the bounds a
code is `C : Finset (Fin n → α)` over an alphabet with `[Fintype α] [DecidableEq α]` and
`q = Fintype.card α` letters, and "distance at least `d`" is the hypothesis
`∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂`.

## Linear codes

`Cslib.CodingTheory.LinearCode`, in `CSLibExt/Coding/LinearCode.lean`, tested in
`CSLibExtTest/Coding/LinearCodeTests.lean`:

* `ofGenerator G`, for `G : Matrix κ ι F` with `[Fintype κ]`: the span of the rows of `G`
  (`mem_ofGenerator`, `mem_ofGenerator_iff_mem_span_rows`), with no rank condition on `G`.
* `ofParityCheck H`, for `H : Matrix ρ ι F` with `[Fintype ι]`: the words `c` whose syndrome
  `syndrome H c = H *ᵥ c` is zero (`mem_ofParityCheck`).
* `dual C`, with `[Fintype ι]`: the words orthogonal to every codeword for the dot product
  (`mem_dual`). With no further hypothesis, `dual_dual C : dual (dual C) = C` and
  `finrank_add_finrank_dual C : finrank F C + finrank F (dual C) = Fintype.card ι`; with
  `[Fintype ρ]`, `dual_ofParityCheck H : dual (ofParityCheck H) = ofGenerator H`.
* `minDist C`, with `[Fintype ι] [DecidableEq F]`, characterized by `le_minDist_iff`; under the
  same instances, `minDist_eq_minWeight C : C.minDist = C.minWeight`.
* `syndromeDecode H table y = y - table (syndrome H y)`, with `[Fintype ι]` and no
  `[DecidableEq F]`. `syndromeDecode_add_of_hammingNorm_le`, with `[Fintype ι]`
  `[DecidableEq F]`, gives `syndromeDecode H table (c + e) = c` from
  `hT : IsSyndromeTable H t table`, `ht : 2 * t < (ofParityCheck H).minDist`,
  `hc : c ∈ ofParityCheck H` and `he : hammingNorm e ≤ t`.

## Bounds on the size of a code

* Hamming bound, in `MathlibExt.Combinatorics.Coding.HammingSpherePacking`:
  `hamming_sphere_packing_bound C hDist`, for any finite alphabet of size `q` and distance at least
  `2 * t + 1` (`hDist`), gives
  `C.card * ∑ i ∈ Finset.range (t + 1), n.choose i * (q - 1) ^ i ≤ q ^ n`. Its proof does not
  use `hα`, but callers must supply it. For a linear code `C` of length `n` over a field with
  `[Fintype F] [DecidableEq F]`, `LinearCode.pow_finrank_mul_sum_le_of_lt_minDist` states the
  bound with `q ^ finrank F C` in place of `C.card`, from `ht : 2 * t < C.minDist`, and
  `Hamming74.pow_finrank_mul_sum_eq` is a case of equality.
* Singleton bound, in `MathlibExt.Combinatorics.Coding.SingletonBound`:
  `singleton_bound C hd1 hd2 hDist`, from `[Fintype α]`, `[DecidableEq α]` (no `[Nonempty α]`
  needed), `hd1 : 1 ≤ d`, `hd2 : d ≤ n` and distance at least `d`, gives
  `C.card ≤ q ^ (n - d + 1)`. For a linear code over a field with
  `[Finite F] [DecidableEq F]`, `LinearCode.finrank_add_le_of_le_minDist` gives
  `finrank F C + d ≤ n + 1` from `hdn : d ≤ n` and `hd : d ≤ C.minDist`, and
  `LinearCode.minDist_le_of_ne_bot` gives `C.minDist ≤ n - finrank F C + 1` from `hC : C ≠ ⊥`.
* Plotkin bound for binary codes, in `MathlibExt.Combinatorics.Coding.Plotkin`:
  `plotkin_bound hd C hC`, for `C : Finset (Fin n → Fin 2)`, from `hd : n < 2 * d` and distance
  at least `d` (`hC`), gives `(C.card : ℝ) ≤ 2 * d / (2 * d - n)`.

These are tested in `MathlibExtTest/Combinatorics/Coding/` (`HammingSpherePacking.lean`,
`SingletonBound.lean`, `Plotkin.lean`, `PlotkinBound.lean`), the linear-code forms in
`CSLibExtTest/Coding/LinearCodeTests.lean`, and both Plotkin bounds on concrete codes in the
audit tests.

### The Plotkin bound for every finite alphabet

The Plotkin bound is available for `q`-ary codes, not only for binary ones:
`MathlibExt.Combinatorics.Coding.PlotkinBound.card_mul_le C hdist hd`, from distance at least `d`
(`hdist`) and `hd : (q - 1) * n < q * d`, gives `C.card * (q * d - (q - 1) * n) ≤ q * d` in `ℕ`,
that is `|C| ≤ q d / (q d - (q - 1) n)` whenever `d > (1 - 1/q) n`. For `q = 2` it has the
content of `plotkin_bound`. Not supplied: a bound for the boundary case `d = (1 - 1/q) n`.

## Reed-Solomon, Hadamard, Hamming (7,4) and CRC codes

`Cslib.CodingTheory.ReedSolomon`, in `CSLibExt/Coding/ReedSolomon.lean`, tested in
`CSLibExtTest/Coding/ReedSolomonTests.lean`: for a field `F` and points `α : Fin n → F`,
`code α k` is the set of evaluations at the points of the polynomials of degree less than `k`
(`mem_code`); the definition needs neither a finite field nor distinct points.

* `finrank_code hα hkn`: dimension `k`, from `hα : Function.Injective α` and `hkn : k ≤ n`.
* `minDist_code hα hk hkn`: minimum distance `n - k + 1` over any field, from `[DecidableEq F]`,
  `hα`, `hk : 1 ≤ k` and `hkn`; `minDist_code_eq_singleton hα hk hkn` adds `[Finite F]` and
  writes it as `n - finrank F (code α k) + 1`, equality in the Singleton bound.
* `decode_encode_add hα hkn S hp herr` (Berlekamp-Welch): from `[DecidableEq F]`, `hα`, `hkn`,
  a key-equation solver `S : KeySolver α k ((n - k) / 2)`, `hp : p.degree < k` and
  `herr : hammingNorm err ≤ (n - k) / 2`, `decode S (encode α p + err) = some p`. The decoder is
  stated for any solver; the one supplied, `KeySolver.ofChoice`, is noncomputable.

`Cslib.CodingTheory.Hadamard`, in `CSLibExt/Coding/Hadamard.lean`, tested in
`CSLibExtTest/Coding/HadamardTests.lean`: `code m` is the binary code generated by `generator m`,
whose `2 ^ m` columns are all the vectors of `Fin m → ZMod 2`. `finrank_code m` gives dimension
`m`, `minDist_code hm` gives minimum distance `2 ^ (m - 1)` from `hm : 1 ≤ m`, and
`minDist_code_zero` gives `⊤` for `m = 0`. The names in `MathlibExt.Combinatorics.Coding.Hadamard`
at the end of that file are deprecated.

`Cslib.CodingTheory.Hamming74`, in `CSLibExt/Coding/Hamming74.lean`, tested in
`CSLibExtTest/Coding/Hamming74Tests.lean`: `code` is the binary code with parity-check matrix `H`,
whose column `j` is the binary expansion of `j + 1`. `finrank_code` gives dimension `4` and
`minDist_code` minimum distance `3`. `decode_add hc he` gives `decode (c + e) = c` from
`hc : c ∈ code` and `he : hammingNorm e ≤ 1`, and `decode_encode_add_single m i` is its case
`decode (encode m + Pi.single i 1) = encode m`.

`Cslib.CodingTheory.CRC`, in `CSLibExt/Coding/CRC.lean`, tested in
`CSLibExtTest/Coding/CRCTests.lean`: over a field `F`,
`encode g m = m * X ^ g.natDegree - m * X ^ g.natDegree % g`, a polynomial-level specification.
`dvd_encode g m : g ∣ encode g m` holds for all `g` and `m`.
`not_dvd_of_isBurstLE hX he hL` gives `¬g ∣ e` from `hX : ¬X ∣ g`, `he : IsBurstLE e L` and
`hL : L ≤ g.natDegree`, for linear (not cyclic) bursts. `detects hg hX m`, from
`hg : 2 ≤ g.support.card` and `hX`, gives that `g` divides neither `encode g m + C a * X ^ i` for
`a ≠ 0` nor `encode g m + e` for any `e` with `IsBurstLE e g.natDegree`.

## Sources

V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*, draft dated April 19, 2026, which
states these results for codes over finite fields or finite alphabets (the linear-code
definitions and `ReedSolomon.code`, `finrank_code`, `minDist_code` and `decode_encode_add`
hold over any field, while the linear-code bound forms and `minDist_code_eq_singleton` need
a finite field):

* Definitions 2.3.1 and 2.3.2 (linear codes, generator and parity-check matrices) and
  Proposition 2.3.6 (the minimum distance of a linear code is its minimum weight);
* Definition 2.6.1, the dual as the code generated by a parity-check matrix
  (`dual_ofParityCheck`);
* Definition 2.6.2 and Proposition 2.6.3 (the Hadamard code has distance `2 ^ (r - 1)`, `r ≥ 1`);
* Proposition 2.4.2 and Theorem 2.5.1 for `r = 3` (the `[7, 4, 3]` Hamming code has distance 3
  and corrects one error);
* Theorem 1.7.2 (Hamming bound), Theorem 4.3.1 (Singleton bound) and Theorem 4.4.1 (Plotkin
  bound), whose second part is `PlotkinBound.card_mul_le` and whose first part is not supplied;
* Theorem 5.2.4 (Reed-Solomon codes are `[n, k, n - k + 1]` codes).

CRCs are only named in Chapter 1, and Berlekamp-Welch decoding (Section 8.1) is not mapped
here; `ReedSolomon.lean` and `CRC.lean` cite their sources.
-/
