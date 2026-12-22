/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Count residue classes giving cyclotomic values divisible by a prime

## References

* K. Conrad, [*Cyclotomic extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf), Theorem 1.1, pp. 1–2, and §5, identity (7), p. 9.
-/

namespace Polynomial

open Finset

private lemma dvd_at {p d : ℕ} [Fact p.Prime] (hd : ¬p ∣ d) (j : ℕ) (a : ℤ) :
    (p : ℤ) ∣ (cyclotomic (p ^ j * d) ℤ).eval a ↔ IsPrimitiveRoot (a : ZMod p) d := by
  have : NeZero (d : ZMod p) := NeZero.of_not_dvd _ hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod p)) _ = 0 ↔ _
  rw [← cyclotomic.eval_apply]
  exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP

/-- **Primes occurring in cyclotomic values.** Let $p$ be a prime, let $j\ge 0$ and $d\ge 1$ be
integers with $p\nmid d$, and let $m=p^j d$. Write $\Phi_m$ for the $m$th cyclotomic polynomial
and $\varphi$ for Euler's totient function. Exactly $\varphi(d)$ residue classes $a$ modulo $p$
satisfy $p\mid\Phi_m(a)$ if $d\mid p-1$; otherwise there are none. In particular $p$ divides
$\Phi_m(a)$ for some integer $a$ if and only if $d\mid p-1$.

Source: K. Conrad, [*Cyclotomic
extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf), Theorem 1.1, pp.
1–2, and §5, identity (7), p. 9. The count is derived here from those results in characteristic
$p$ and the number of generators of a cyclic group. -/
public theorem card_residues_dvd_cyclotomic {p d : ℕ} [Fact p.Prime] (hd : ¬p ∣ d) (j : ℕ) :
    ((range p).filter (fun a : ℕ ↦ (p : ℤ) ∣ (cyclotomic (p ^ j * d) ℤ).eval (a : ℤ))).card =
        (if d ∣ p - 1 then d.totient else 0) ∧
      ((∃ a : ℤ, (p : ℤ) ∣ (cyclotomic (p ^ j * d) ℤ).eval a) ↔ d ∣ p - 1) := by
  have hd₀ : d ≠ 0 := fun h ↦ hd (h ▸ dvd_zero p)
  have hpos := Nat.pos_of_ne_zero hd₀
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have fixed (a : ℕ) : (p : ℤ) ∣ (cyclotomic (p ^ j * d) ℤ).eval a ↔
      IsPrimitiveRoot (a : ZMod p) d := by
    simpa only [Int.cast_natCast] using dvd_at hd j (a : ℤ)
  have he : ((range p).filter (fun a : ℕ ↦ (p : ℤ) ∣ (cyclotomic (p^j*d) ℤ).eval a)).card =
      (primitiveRoots d (ZMod p)).card := by
    refine card_nbij' (fun a : ℕ ↦ (a : ZMod p)) ZMod.val ?_ ?_ ?_ ?_
    · intro a ha; exact (mem_primitiveRoots hpos).mpr ((fixed a).mp (mem_filter.mp ha).2)
    · intro a ha; refine mem_filter.mpr ⟨mem_range.mpr a.val_lt, (fixed _).mpr ?_⟩
      simpa only [ZMod.natCast_zmod_val] using (mem_primitiveRoots hpos).mp ha
    · intro a ha; exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)
    · intro a _; exact ZMod.natCast_zmod_val a
  rw [he]
  by_cases h : d ∣ p-1
  · obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    rw [hcard] at hg
    let w := g^(orderOf g/d)
    have ho : orderOf w = d := orderOf_pow_orderOf_div (hg ▸ Nat.sub_ne_zero_of_lt
      (Fact.out : p.Prime).one_lt) (hg ▸ h)
    have hr : IsPrimitiveRoot (w.val) d := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans ho)
    refine ⟨by rw [ite_eq_left h, hr.card_primitiveRoots], iff_of_true ?_ h⟩
    refine ⟨w.val.val, (dvd_at hd j _).mpr ?_⟩
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hr
  · have no (x : ZMod p) : ¬ IsPrimitiveRoot x d := fun hr ↦
      h (hr.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one (hr.ne_zero hd₀))
    refine ⟨?_, iff_of_false (fun ⟨a,ha⟩ ↦ no _ ((dvd_at hd j _).mp ha)) h⟩
    rw [ite_eq_right h, card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun a ha ↦ no a ((mem_primitiveRoots hpos).mp ha)

end Polynomial
