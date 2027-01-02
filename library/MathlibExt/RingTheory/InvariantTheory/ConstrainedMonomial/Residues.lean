/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Invariants
import Mathlib.Tactic

/-!
# Disjoint exponent blocks for product-constrained phases
-/

@[expose] public noncomputable section
open MvPolynomial
namespace ConstrainedMonomial
variable {I F : Type*} [Fintype I] [Field F] {d q k : ℕ}

def uniform (I : Type*) [Fintype I] (r : ℕ) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => r
lemma uniform_apply (r : ℕ) (i : I) : uniform I r i = r := rfl

def encode (d r : ℕ) (v : I →₀ ℕ) : I →₀ ℕ := uniform I r + d • v
lemma encode_apply (d r : ℕ) (v : I →₀ ℕ) (i : I) : encode d r v i = r + d * v i := rfl
lemma encode_inj (hd : 0 < d) (r : ℕ) : Function.Injective (encode (I := I) d r) := by
  intro u v h; ext i; have e := DFunLike.congr_fun h i
  simp only [encode_apply, Nat.add_right_inj, Nat.mul_right_inj hd.ne'] at e; exact e

-- A block reads coefficients only on exponents of the form r + d * vᵢ.
private def slice (hd : 0 < d) (r : ℕ) (f : MvPolynomial I F) : MvPolynomial I F :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (encode d r) f.coeff (encode_inj hd r).injOn)
private lemma slice_coeff (hd : 0 < d) (r : ℕ) (f : MvPolynomial I F) (m : I →₀ ℕ) :
    (slice hd r f).coeff m = f.coeff (encode d r m) := rfl

private lemma slice_symmetric (hd : 0 < d) (r : ℕ) {f : MvPolynomial I F} (hf : f.IsSymmetric) :
    (slice hd r f).IsSymmetric := by
  intro π; ext m
  obtain ⟨t, rfl⟩ : ∃ t : I →₀ ℕ, t.mapDomain π = m :=
    ⟨m.mapDomain π.symm, by ext i; simp [Finsupp.mapDomain_equiv_apply]⟩
  rw [coeff_rename_mapDomain _ π.injective, slice_coeff, slice_coeff]
  have he : encode d r (t.mapDomain π) = (encode d r t).mapDomain π := by
    ext i; simp [encode_apply, Finsupp.mapDomain_equiv_apply]
  rw [he, ← coeff_rename_mapDomain π π.injective f (encode d r t), hf π]

private def insertBlock (d r : ℕ) : MvPolynomial I F →ₗ[F] MvPolynomial I F :=
  (LinearMap.mulLeft F (monomial (uniform I r) 1)).comp (expand d).toLinearMap
private lemma insert_monomial (d r : ℕ) (t : I →₀ ℕ) (c : F) :
    insertBlock d r (monomial t c) = monomial (encode d r t) c := by
  change monomial _ 1 * expand d (monomial t c) = _
  rw [expand_monomial, monomial_mul_monomial, one_mul]; rfl

private lemma disjoint_residues [Nonempty I] {r s : ℕ} (hr : r < d) (hs : s < d)
    (v w : I →₀ ℕ) (h : encode d r v = encode d s w) : r = s := by
  let i : I := Classical.choice inferInstance
  have e := congrArg (fun t : I →₀ ℕ => t i % d) h
  simpa [encode_apply, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using e

private lemma split_index [Nonempty I] (hq : 0 < q) (hk : 0 < k) (m : I →₀ ℕ)
    (hm : (∀ i j, m i % (q * k) = m j % (q * k)) ∧ ∀ i, q ∣ m i) :
    ∃ (j : Fin k) (v : I →₀ ℕ), m = encode (q * k) (q * j.val) v := by
  let i : I := Classical.choice inferInstance
  obtain ⟨j, hj⟩ := (Nat.dvd_mod_iff (Nat.dvd_mul_right q k)).mpr (hm.2 i)
  have hjlt : j < k :=
    Nat.lt_of_mul_lt_mul_left (by rw [← hj]; exact Nat.mod_lt _ (Nat.mul_pos hq hk))
  refine ⟨⟨j, hjlt⟩, m.mapRange (· / (q * k)) (Nat.zero_div _), ?_⟩
  ext t; rw [encode_apply]; change m t = q * j + (q * k) * (m t / (q * k))
  rw [← hj, ← hm.1 t i, Nat.mod_add_div]

private lemma basis_recover [Nonempty I] (hq : 0 < q) (hk : 0 < k) (j : Fin k) (v : I →₀ ℕ)
    (c : F) : let hd := Nat.mul_pos hq hk; let m := encode (q * k) (q * j.val) v
    ∑ t : Fin k, insertBlock (q * k) (q * t.val) (slice hd (q * t.val) (monomial m c)) =
      monomial m c := by
  classical
  let hd := Nat.mul_pos hq hk
  let m := encode (q * k) (q * j.val) v
  change ∑ t : Fin k, insertBlock _ _ (slice hd _ (monomial m c)) = _
  rw [Finset.sum_eq_single j]
  · have e : slice hd (q * j.val) (monomial m c) = monomial v c := by
      ext w; rw [slice_coeff, coeff_monomial, coeff_monomial]; simp [m, (encode_inj hd _).eq_iff]
    rw [e, insert_monomial]
  · intro t _ h
    suffices slice hd (q * t.val) (monomial m c) = 0 by rw [this, map_zero]
    ext w; rw [slice_coeff, coeff_monomial]
    apply ite_eq_right; intro he; apply h; apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hq
    exact (disjoint_residues (Nat.mul_lt_mul_of_pos_left j.isLt hq)
      (Nat.mul_lt_mul_of_pos_left t.isLt hq) v w he).symm
  · simp

private lemma recover [Nonempty I] (hq : 0 < q) (hk : 0 < k) (p : MvPolynomial I F)
    (hp : ∀ m ∈ p.support, (∀ i j, m i % (q * k) = m j % (q * k)) ∧ ∀ i, q ∣ m i) :
    ∑ t : Fin k, insertBlock (q * k) (q * t.val) (slice (Nat.mul_pos hq hk) (q * t.val) p) = p := by
  classical
  let hd := Nat.mul_pos hq hk
  have split (t : Fin k) : slice hd (q * t.val) p =
      ∑ m ∈ p.support, slice hd (q * t.val) (monomial m (p.coeff m)) := by
    ext w; rw [slice_coeff, coeff_sum]; simp only [slice_coeff]
    let s := encode (q * k) (q * t.val) w
    exact (congrArg (fun z : MvPolynomial I F => z.coeff s) p.as_sum).trans (coeff_sum ..)
  change ∑ t : Fin k, insertBlock _ _ (slice hd _ p) = _
  simp_rw [split, map_sum]; rw [Finset.sum_comm]; conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl; intro m hm
  obtain ⟨j, v, he⟩ := split_index hq hk m (hp m hm); rw [he]
  exact basis_recover hq hk j v _

/-- **Every constrained invariant splits by the common residue of its exponents.**
For $d=qk$ with $q,k>0$, a nonempty finite set of variables and a field containing a
primitive $d$th root of unity, a fixed polynomial has a sum expression with one term for each
$j=0,\ldots,k-1$. The term is the product of all variables to power $qj$ times a symmetric
polynomial in the $d$th powers. The symmetric factors are read from disjoint coefficient blocks.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.7, printed pp. 325–326, for the polynomial
invariants. The residue decomposition is derived here. -/
theorem residue_form [Nonempty I] (hq : 0 < q) (hk : 0 < k) {u : rootsOfUnity (q * k) F}
    (hu : IsPrimitiveRoot u (q * k)) {p : MvPolynomial I F} (hp : p ∈ fixed I F (q * k) q) :
    ∃ v : Fin k → symmetricSubalgebra I F,
      p = ∑ t, monomial (uniform I (q * t.val)) 1 * expand (q * k) (v t).val := by
  have h := (fixed_iff hk hu p).mp hp
  refine ⟨fun t => ⟨_, slice_symmetric (Nat.mul_pos hq hk) (q * t.val) h.1⟩, ?_⟩
  exact (recover hq hk p h.2).symm

end ConstrainedMonomial
