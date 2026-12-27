/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Bounded failure of congruences to determine the splitting of a cubic

Away from the discriminant prime, a cubic's number of roots determines its factorization
pattern. A finite family of witness pairs separates these patterns in every modulus up to
one hundred for the polynomial defining the Selmer cubic.

## References

* K. Kedlaya, UC San Diego Math 204A, fall 2022, problem set 4, problem 6, p. 1,
  <https://kskedlaya.org/math204a-fall22/ps4.pdf>.
-/

namespace MathlibExt.NumberTheory

private def count (p : ℕ) := ((Finset.range p).filter fun x ↦ x^3 % p = (x+1) % p).card

private lemma actual (p : ℕ) [NeZero p] :
    (Finset.univ.filter (fun x : ZMod p ↦ x^3 = x+1)).card = count p := by
  classical
  apply Finset.card_bij (fun (x : ZMod p) _ ↦ x.val)
  · intro x hx; obtain ⟨_,h⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_range.mpr x.val_lt,?_⟩
    change x.val^3 ≡ x.val+1 [MOD p]
    apply (ZMod.natCast_eq_natCast_iff ..).mp; simpa using h
  · intro _ _ _ _ h; exact ZMod.val_injective p h
  · intro x hx; obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · have he := (ZMod.natCast_eq_natCast_iff ..).2 (show x^3 ≡ x+1 [MOD p] from h)
      simpa using he
    · simp [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]

private def pairs : List (ℕ × ℕ) := [
  (17,197), (5,173), (5,197), (7,139), (7,163), (7,211), (11,211), (3,79), (5,167),
  (5,179), (7,193), (29,167), (3,89), (3,97), (3,101), (3,167), (11,151), (19,167),
  (2,59), (2,61), (2,67), (2,79), (2,97), (2,101), (2,167), (2,191), (3,83), (3,109),
  (3,137), (3,149), (3,173), (3,181), (5,127), (5,163), (7,151), (7,173), (11,193),
  (13,101), (17,167), (17,211), (31,173), (59,151)]

set_option maxRecDepth 2000 in
private lemma checked : ∀ v ∈ pairs, v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ v.2 ≤ 211 ∧
    v.1 ≠ 23 ∧ v.2 ≠ 23 ∧ count v.1 ≠ count v.2 := by decide +kernel

private lemma cover : ∀ m : Fin 100, ∃ v ∈ pairs, v.1 % (m.val+1) = v.2 % (m.val+1) := by
  decide +kernel

/-- **No modulus up to one hundred determines the Selmer cubic's root count.**
For each integer $m$ from $1$ to $100$, there are primes $p<q\le211$, both different from
$23$, that are congruent modulo $m$ while $X^3-X-1$ has different numbers of roots in
$\mathbb F_p$ and $\mathbb F_q$. The declaration certifies these root counts only: the
source's conclusion about the splitting of $p$ and $q$ in $\mathbb Q(\alpha)$, where
$\alpha^3=\alpha+1$, additionally needs the Dedekind–Kummer theorem, which this declaration
does not prove.

Source: posed as an exercise in K. Kedlaya, Math 204A, fall 2022, problem set 4, problem 6, p. 1,
<https://kskedlaya.org/math204a-fall22/ps4.pdf>. The bounded prime certificates are derived here. -/
public theorem selmer_cubic_no_small_modulus (m : ℕ) (hm : 1 ≤ m) (ht : m ≤ 100) :
    ∃ (p q : ℕ) (_ : NeZero p) (_ : NeZero q), p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ 211 ∧
      p ≠ 23 ∧ q ≠ 23 ∧ p ≡ q [MOD m] ∧
      (Finset.univ.filter (fun x : ZMod p ↦ x^3 = x+1)).card ≠
        (Finset.univ.filter (fun x : ZMod q ↦ x^3 = x+1)).card := by
  obtain ⟨⟨p,q⟩,hv,h⟩ := cover ⟨m-1,by omega⟩
  obtain ⟨hp,hq,hlt,h211,hp23,hq23,hc⟩ := checked _ hv
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero q := ⟨hq.ne_zero⟩
  refine ⟨p,q,inferInstance,inferInstance,hp,hq,hlt,h211,hp23,hq23,?_,?_⟩
  · change p % m = q % m; simpa [Nat.sub_add_cancel hm] using h
  · simpa only [actual] using hc

end MathlibExt.NumberTheory
