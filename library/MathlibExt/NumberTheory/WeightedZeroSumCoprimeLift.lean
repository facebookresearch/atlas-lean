/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum

/-!
# Lifting a weighted zero sum across a coprime factor

Lemma 15 of Mondal, Paul and Paul is stated for a proper divisor in the paper's setting of
odd moduli. The Chinese remainder argument applies to any two coprime natural factors,
including a zero factor paired with one; `ZMod 0` is the ring of integers.
-/

namespace MetaMathlibExt

/-- Write $R_m=\mathbb{Z}/m\mathbb{Z}$ (so $R_0=\mathbb{Z}$). Let $d,n'$ be coprime natural numbers,
$n=dn'$, and $f : R_n \to R_{n'}$ the reduction map. Let $x_1,\ldots,x_k$ be a sequence in $R_n$,
each term divisible by $d$ in that ring. Let $A$ and $A'$ be arbitrary
sets of residues modulo $n$ and $n'$, respectively, with $A'\subseteq f(A)$. If there are
coefficients $b_i\in A'$ with $\sum_{i=1}^k b_i f(x_i)=0$ modulo $n'$, then there are
coefficients $a_i\in A$ with $\sum_{i=1}^k a_i x_i=0$ modulo $n$. The length $k$ may be zero.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Lemma 15, pp. 5–6
(`jis-2024-24.1.7-lem-15`); the coprime-factor formulation also covers the degenerate moduli. -/
public theorem weighted_zero_sum_of_image (d n' k : ℕ) (hcop : Nat.Coprime d n')
    (x : Fin k → ZMod (d * n')) (hx : ∀ i, (d : ZMod (d * n')) ∣ x i)
    (A : Set (ZMod (d * n'))) (A' : Set (ZMod n'))
    (hA : A' ⊆ ZMod.castHom (dvd_mul_left n' d) (ZMod n') '' A)
    (h : HasWeightedZeroSum A' (fun i => ZMod.castHom (dvd_mul_left n' d) (ZMod n') (x i))) :
    HasWeightedZeroSum A x := by
  obtain ⟨b, hb, hsum⟩ := h
  choose a ha hab using fun i => hA (hb i)
  let f := ZMod.castHom (dvd_mul_right d n') (ZMod d)
  let g := ZMod.castHom (dvd_mul_left n' d) (ZMod n')
  have hcrt : (ZMod.chineseRemainder hcop).toRingHom = f.prod g := Subsingleton.elim _ _
  refine ⟨a, ha, (ZMod.chineseRemainder hcop).injective ?_⟩
  rw [map_zero]
  change (ZMod.chineseRemainder hcop).toRingHom (∑ i, a i * x i) = 0
  rw [hcrt]
  apply Prod.ext
  · change f (∑ i, a i * x i) = 0
    have hfx (i : Fin k) : f (x i) = 0 := by
      obtain ⟨y, hy⟩ := hx i
      rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    simp only [map_sum, map_mul, hfx, mul_zero, Finset.sum_const_zero]
  · change g (∑ i, a i * x i) = 0
    simpa only [map_sum, map_mul, g, hab] using hsum

end MetaMathlibExt
