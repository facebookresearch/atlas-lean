/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.SecretSharing.MonotoneSpanProgram

/-!
# Change of basis preserves monotone span programs

Let `P` be a monotone span program over a finite field `F` whose party matrices have `d + 1`
columns, and let `R` be an invertible `(d + 1) × (d + 1)` matrix whose first row is the first
coordinate vector. `shareLawEquivalent_mul_right` states that the program with party matrices
`P.matrix p * R` is equivalent to `P` (`MonotoneSpanProgram.ShareLawEquivalent`): for every secret,
the two derived secret-sharing schemes give the same joint law of shares.

## Implementation notes

* For a secret `z` and coins `r`, the new program gives party `p` the shares
  `P.matrix p *ᵥ (R *ᵥ (z, r))`. As the first row of `R` is the first coordinate vector, `R`
  keeps the first coordinate `z`, so `R *ᵥ (z, r) = (z, r')`. The map `r ↦ r'` is a bijection,
  with inverse given by `R⁻¹` in the same way, so it preserves the uniform law of the coins.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
  (Lemma 22.15, p. 982)][boneh2023graduate]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing.MonotoneSpanProgram

open Matrix
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

variable {F Party : Type*} {d : ℕ} [Field F] [Fintype F] (P : MonotoneSpanProgram F Party d)

/-- **Change of basis preserves monotone span programs.** Let $F$ be a finite field and let
$P$ be a monotone span program over $F$: each party $p$ has a matrix $M_p$ over $F$ with $d + 1$
columns, and for a secret $z \in F$ the derived linear secret-sharing scheme draws
$r \in F^d$ uniformly and gives party $p$ the entries of $M_p (z, r)^{\mathsf T}$, in row order.
Let $R$ be an invertible $(d + 1) \times (d + 1)$ matrix over $F$ whose first row is the first
coordinate vector $e_1 = (1, 0, \dots, 0)$. Then the program whose party matrices are $M_p R$
is equivalent to $P$: for every secret $z \in F$, the two schemes give the same joint
distribution of all parties' shares.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Lemma 22.15,
p. 982)][boneh2023graduate], stated there over $\mathbb{Z}_q$ for a prime $q$. -/
theorem shareLawEquivalent_mul_right (R : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (hR : IsUnit R)
    (hR₀ : R 0 = Pi.single 0 1) :
    P.ShareLawEquivalent ⟨P.rows, fun p => P.matrix p * R⟩ := by
  intro z
  obtain ⟨u, rfl⟩ := hR
  -- `u` keeps the first coordinate, and so does its inverse.
  have hrow (v : Fin (d + 1) → F) : ((u : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ v) 0 = v 0 := by
    change ((u : Matrix (Fin (d + 1)) (Fin (d + 1)) F) 0) ⬝ᵥ v = v 0
    rw [hR₀, single_one_dotProduct]
  have hrow' (v : Fin (d + 1) → F) :
      ((↑u⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ v) 0 = v 0 := by
    have h := hrow ((↑u⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ v)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
    exact h.symm
  -- A vector with first coordinate `z` is `z` followed by its tail.
  have hcons (v : Fin (d + 1) → F) (hv : v 0 = z) : Fin.cons z (Fin.tail v) = v := by
    rw [← hv]
    exact Fin.cons_self_tail v
  have hu (r : Fin d → F) :
      Fin.cons z (Fin.tail ((u : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ Fin.cons z r)) =
        (u : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ Fin.cons z r :=
    hcons _ (by rw [hrow, Fin.cons_zero])
  have hu' (r : Fin d → F) :
      Fin.cons z (Fin.tail ((↑u⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ Fin.cons z r)) =
        (↑u⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ Fin.cons z r :=
    hcons _ (by rw [hrow', Fin.cons_zero])
  let e : (Fin d → F) ≃ (Fin d → F) :=
    { toFun := fun r => Fin.tail ((u : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ Fin.cons z r)
      invFun := fun r => Fin.tail ((↑u⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ Fin.cons z r)
      left_inv := fun r => by
        simp only
        rw [hu, mulVec_mulVec, Units.inv_mul, one_mulVec, Fin.tail_cons]
      right_inv := fun r => by
        simp only
        rw [hu', mulVec_mulVec, Units.mul_inv, one_mulVec, Fin.tail_cons] }
  have he (r : Fin d → F) :
      Fin.cons z (e r) = (u : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *ᵥ Fin.cons z r :=
    hu r
  simp only [Scheme.shareDist, toScheme_gen]
  conv_lhs => rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext r p
  simp only [Function.comp_apply, toScheme_share, he, mulVec_mulVec]

end Cslib.Crypto.Protocols.SecretSharing.MonotoneSpanProgram
