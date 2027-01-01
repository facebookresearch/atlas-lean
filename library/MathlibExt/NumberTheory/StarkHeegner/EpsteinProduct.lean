/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.TwistedProduct

/-!
# The character-twisted Epstein lattice series in its half-plane of absolute convergence

Partition all lattice vectors, not just primitive vectors, by their represented integer. The
factor of two comes from the representation formula; the origin contributes zero.
-/

namespace MetaMathlibExt.StarkHeegner

private theorem finite_fiber_hasSum {α : Type*} (v : α → ℕ) (hfin : ∀ n, Finite {a // v a = n})
    (w : ℕ → ℂ) {A : ℂ} (h : HasSum (fun n ↦ (Nat.card {a // v a = n} : ℂ) * w n) A) :
    HasSum (fun a ↦ w (v a)) A := by
  classical
  let e := Equiv.sigmaFiberEquiv v
  let f := fun z : Σ n, {a // v a = n} ↦ w z.1
  have hnorm : Summable (fun z ↦ ‖f z‖) := by
    apply (summable_sigma_of_nonneg (fun z ↦ norm_nonneg (f z))).mpr
    constructor
    · intro n
      let ft : Fintype {a // v a = n} := Fintype.ofFinite _
      exact (hasSum_fintype (fun _ : {a // v a = n} ↦ ‖w n‖)).summable
    · apply h.summable.norm.congr
      intro n
      simp [f, tsum_const, nsmul_eq_mul]
  have ht : ∑' z, f z = A := by
    rw [hnorm.of_norm.tsum_sigma, ← h.tsum_eq]
    apply tsum_congr
    intro n
    simp [f, tsum_const, nsmul_eq_mul]
  apply e.hasSum_iff.mp
  apply (ht ▸ hnorm.of_norm.hasSum).congr_fun
  intro z
  exact congrArg w z.2.prop

/-- **Principal twisted Epstein product.** Write $Q(x,y)=x^2+xy+cy^2$. Suppose $D=1-4c<-4$
is fundamental with $h(D)=1$, and $k$ is $21$ or $33$. For $\Re(s)>1$, summing
$\chi_k(Q(x,y))/(2Q(x,y)^s)$ over the integer lattice gives $L(s,\chi_k)L(s,\chi_{kD})$.
The origin is omitted, equivalently given summand zero.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§3, Theorem 17.3)][openmaths2026classnumbersi]. -/
public theorem principal_twisted_epstein_product {c k : ℕ} (hc : 1 < c) (hk : k = 21 ∨ k = 33)
    (hf : IsFundamentalDiscriminant (1 - 4 * (c : ℤ)))
    (hone : gaussClassNumber (1 - 4 * (c : ℤ)) = 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : ℤ × ℤ ↦ let Q := z.1 ^ 2 + z.1 * z.2 + c * z.2 ^ 2
      if Q = 0 then 0 else (jacobiSym Q k : ℂ) / 2 / (Q : ℂ) ^ s)
      (LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ)) s *
        LSeries (fun n ↦ (kroneckerSym ((k : ℤ) * (1 - 4 * (c : ℤ))) n : ℂ)) s) := by
  let Q := fun z : ℤ × ℤ ↦ z.1 ^ 2 + z.1 * z.2 + c * z.2 ^ 2
  let v := fun z ↦ (Q z).toNat
  let χ := fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ) / 2
  have hQ (z : ℤ × ℤ) : 0 ≤ Q z := by
    dsimp only [Q]
    nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2,
      mul_nonneg (by omega : 0 ≤ (c : ℤ) - 1) (sq_nonneg z.2)]
  have he (n : ℕ) : {z // v z = n} ≃ {z // Q z = n} := Equiv.subtypeEquivRight fun z ↦ by
    change (Q z).toNat = n ↔ Q z = n
    have hn := hQ z
    omega
  have hfin (n : ℕ) : Finite {z // v z = n} := by
    have hr : Finite {z // Q z = n} := finite_representations hc n
    exact Finite.of_equiv _ (he n).symm
  have hsum := twisted_product_coefficients hc hk hf hone hs
  have hlift := finite_fiber_hasSum v hfin (LSeries.term χ s) (hsum.congr_fun fun n ↦ by
    rw [Nat.card_congr (he n)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      dsimp only [χ, Q]
      ring)
  apply hlift.congr_fun
  intro z
  have hz : ((v z : ℕ) : ℤ) = Q z := Int.toNat_of_nonneg (hQ z)
  change (if Q z = 0 then 0 else _) = _
  by_cases heq : Q z = 0
  · have hn : v z = 0 := by omega
    rw [ite_eq_left heq, hn, LSeries.term_zero]
  · rw [ite_eq_right heq, LSeries.term_of_ne_zero (by omega : v z ≠ 0)]
    dsimp only [χ]
    rw [hz]
    congr 2
    exact_mod_cast hz.symm

end MetaMathlibExt.StarkHeegner
