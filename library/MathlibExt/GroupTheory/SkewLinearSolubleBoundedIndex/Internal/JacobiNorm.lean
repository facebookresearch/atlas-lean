/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.JacobiProduct

/-!
# Norms made of Jacobi sums

Let `F` be a finite field, `L` a field of characteristic zero and `σ` an automorphism of `L`; it
acts on the multiplicative characters of `F` with values in `L`. Let `q` be a prime and
`n * e = q - 1` with `e > 0`. Let `β` be a character of order `q`, and `α ≠ 1` a character with
`α ^ e = 1` that the powers of `σ` fix. Suppose that there are characters `δ j`, `j < e`, such that
the `β ^ r`, `1 ≤ r < q`, are the characters `σ ^ i (δ j)`, `i < n`, each obtained once. Then some
`x ∈ L` has norm `x * σ x * ⋯ * σ ^ (n - 1) x = (α q)⁻¹` (`norm_of_character_orbits`).

The element `x` is a quotient of products of Jacobi sums. In a cyclotomic extension of `L`, where a
primitive additive character exists, its conjugates are products of quotients
`G(α * β ^ r) / G(β ^ r)` of Gauss sums, and `gauss_product_prime` gives their product.
-/

noncomputable section
namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
open Finset MulChar

variable {F L M : Type} [Field F] [Fintype F] [Field L] [Field M]

private def chain (α β : MulChar F L) (e : ℕ) :=
  ∏ j ∈ range e, jacobiSum α (α ^ j * β)

private lemma chain_map (α β : MulChar F L) (e : ℕ) (f : L →+* M) :
    f (chain α β e) = chain (α.ringHomComp f) (β.ringHomComp f) e := by
  simp only [chain, map_prod, ← jacobiSum_ringHomComp, ringHomComp_mul, ringHomComp_pow]

private lemma chain_gauss [CharZero L] (α β : MulChar F L) (ψ : AddChar F L)
    (hψ : ψ.IsPrimitive) {e : ℕ} (ha : α ^ e = 1) (hb : β ^ e ≠ 1) :
    chain α β e = gaussSum α ψ ^ e := by
  have h (j : ℕ) : α ^ j * β ≠ 1 := by
    intro he
    have := congrArg (· ^ e) he
    rw [mul_pow, ← pow_mul, mul_comm j e, pow_mul, ha, one_pow, one_mul, one_pow] at this
    exact hb this
  have hs (j : ℕ) : chain α β j * gaussSum (α ^ j * β) ψ =
      gaussSum α ψ ^ j * gaussSum β ψ := by
    induction j with
    | zero => simp [chain]
    | succ j ih =>
      have H : α * (α ^ j * β) ≠ 1 := by rw [← mul_assoc, ← pow_succ']; exact h _
      rw [show chain α β (j+1) = chain α β j * jacobiSum α (α ^ j * β) from prod_range_succ ..,
        pow_succ' α, mul_assoc α, mul_assoc, mul_comm (jacobiSum _ _),
        jacobiSum_mul_nontrivial H ψ, mul_left_comm, ih, pow_succ', mul_assoc]
  have hb' : β ≠ 1 := fun h1 => hb (by rw [h1, one_pow])
  have hh := hs e
  rw [ha, one_mul] at hh
  exact mul_right_cancel₀ (gaussSum_ne_zero_of_nontrivial (NeZero.ne _) hb' hψ) hh

private lemma ratio [CharZero L] (α β : MulChar F L) (ψ : AddChar F L)
    (hψ : ψ.IsPrimitive) {e : ℕ} (ha : α ^ e = 1) (hb : β ^ e ≠ 1) (hne : α ≠ 1) :
    gaussSum α ψ / jacobiSum α β = gaussSum (α * β) ψ / gaussSum β ψ := by
  have hf : (Fintype.card F : L) ≠ 0 := NeZero.ne _
  have ha' := gaussSum_ne_zero_of_nontrivial hf hne hψ
  have hb' := gaussSum_ne_zero_of_nontrivial hf (show β ≠ 1 from
    fun h => hb (by rw [h, one_pow])) hψ
  have hne' : α * β ≠ 1 := by
    intro h
    have he := congrArg (· ^ e) h
    rw [mul_pow, ha, one_mul, one_pow] at he
    exact hb he
  have h := jacobiSum_mul_nontrivial hne' ψ
  have hj : jacobiSum α β ≠ 0 := fun hj => (mul_ne_zero ha' hb')
    (h.symm.trans (by rw [hj, mul_zero]))
  exact (div_eq_div_iff hj hb').mpr h.symm

omit [Fintype F] in
private lemma order_map {q : ℕ} (hq : 0 < q) (β : MulChar F L)
    (hb : orderOf β = q) (f : L →+* M) : orderOf (β.ringHomComp f) = q := by
  rw [orderOf_eq_iff hq] at hb ⊢
  refine ⟨by rw [ringHomComp_pow, hb.1, ringHomComp_one], fun j hj hj' => ?_⟩
  rw [ringHomComp_pow]
  exact (ringHomComp_ne_one_iff f.injective).mpr (hb.2 j hj hj')

omit [Fintype F] in
-- If the `β ^ r`, `1 ≤ r < q`, are the characters `σ ^ i (δ j)`, each once, then `(α q)⁻¹` is a
-- norm for `σ`.
public theorem norm_of_character_orbits [Finite F] [CharZero L] {q e n : ℕ} [Fact q.Prime]
    (α β : MulChar F L) (σ : L ≃+* L) (ha : α ^ e = 1) (hne : α ≠ 1) (hb : orderOf β = q)
    (he : 0 < e) (hc : n * e = q - 1)
    (hfix : ∀ i : ℕ, α.ringHomComp (σ ^ i).toRingHom = α)
    (δ : Fin e → MulChar F L) (r : Fin n × Fin e ≃ (ZMod q)ˣ)
    (hr : ∀ (i : Fin n) (j : Fin e), (δ j).ringHomComp (σ ^ i.val).toRingHom =
      β ^ (r (i, j)).val.val) :
    ∃ x : L, ∏ i ∈ range n, (σ ^ i) x = (α q)⁻¹ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq : q.Prime := Fact.out
  have hp : ringChar L ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime F (ringChar F)).ne_zero.symm
  let ψ := AddChar.FiniteField.primitiveChar F L hp
  let E := CyclotomicField ψ.n L
  let f := algebraMap L E
  let a := α.ringHomComp f
  let b := β.ringHomComp f
  have hab : a ^ e = 1 := by rw [show a = _ from rfl, ringHomComp_pow, ha, ringHomComp_one]
  have har : a ^ (q-1) = 1 := by rw [← hc, mul_comm, pow_mul, hab, one_pow]
  have hbo : orderOf b = q := order_map hq.pos β hb f
  have hneq : a ≠ 1 := (ringHomComp_ne_one_iff f.injective).mpr hne
  have hel : e < q := lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt)
    (hc ▸ dvd_mul_left e n)) (Nat.sub_lt hq.pos Nat.one_pos)
  have hpw (i : (ZMod q)ˣ) : (b ^ i.val.val) ^ e ≠ 1 := by
    intro hx
    rw [← pow_mul] at hx
    have hd := orderOf_dvd_of_pow_eq_one hx
    rw [hbo] at hd
    have hi : i.val.val ≠ 0 := by simp [ZMod.val_eq_zero]
    exact (hq.dvd_mul.mp hd).elim
      (fun h => (ZMod.val_lt i.val).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h))
      (fun h => hel.not_ge (Nat.le_of_dvd he h))
  let j₀ : Fin e := ⟨0, he⟩
  let x := chain α (δ j₀) e / ∏ j, jacobiSum α (δ j)
  have hx (i : Fin n) : f ((σ ^ i.val) x) =
      ∏ j, gaussSum (a * b ^ (r (i,j)).val.val) ψ.char /
        gaussSum (b ^ (r (i,j)).val.val) ψ.char := by
    change f ((σ ^ i.val).toRingHom x) = _
    simp only [x, map_div₀, chain_map, map_prod, ← jacobiSum_ringHomComp, hfix, hr,
      ← ringHomComp_pow]
    rw [chain_gauss a _ ψ.char ψ.prim hab (hpw _)]
    simp_rw [← ratio a _ ψ.char ψ.prim hab (hpw _) hneq]
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  refine ⟨x, f.injective ?_⟩
  rw [map_inv₀, map_prod, ← Fin.prod_univ_eq_prod_range]
  change _ = (a q)⁻¹
  rw [← gauss_product_prime q a b ψ.char ψ.prim hbo har, ← r.prod_comp, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => hx i

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
