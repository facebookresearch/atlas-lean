/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.Ring

/-!
# Almost regular automorphisms and subgroups of class two

We refute Kourovka Problem 8.81(a) using semidirect products over the rings
`R = (ℤ/5^kℤ)[X]/(Φ₅)`. Translation by `a` acts on the coefficients of a quadratic
`b T² + 2 c T + d`. Dilation by the class of `X`, with weights `1, 1, 2, 3`, has order
five and fixes only tuples killed coordinatewise by five. On the other hand the triple
commutator of suitable powers of the first two coordinate elements detects the cube of
the exponent. This rules out subgroups of bounded index and class at most two.
-/

namespace MathlibExt.GroupTheory.AlmostRegularAutomorphismPGroupKourovka8Problem81Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.81 (B.
Hartley). UnsolvedMath record UM-00700529 (`KOU-8.81`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Groups are finite types; `α : MulAut G` has order `q` (`orderOf α`), and `C_G(α)` is the set of
fixed points. "Nilpotent of class at most `c`" is `Subgroup.upperCentralSeries H c = ⊤`. A bound "by
a function of `n`" is a function `f : ℕ → ℕ` independent of the group, the automorphism and the
prime; in (a), `|C_G(α)| ≥ p` for a non-trivial `G`, so allowing `f` to depend on `p` as well would
not change the question. One target per part.
-/

@[expose] public section

/-- Kourovka 8.81(a) (B. Hartley): there is a function `f` such that every finite `p`-group `G` with
an automorphism `α` of order `p` having at most `n` fixed points has a subgroup of nilpotency class
at most `2` and index at most `f n`. -/
def classTwoSubgroupBoundedIndex : Prop :=
  ∃ f : ℕ → ℕ, ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ α : MulAut G, orderOf α = p → ∀ n : ℕ, Nat.card {g : G // α g = g} ≤ n →
      ∃ H : Subgroup G, Subgroup.upperCentralSeries H 2 = ⊤ ∧ H.index ≤ f n

end

open Polynomial commutatorElement

private structure Quad (R : Type) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type}

private def coords : Quad R ≃ R × R × R × R where
  toFun x := (x.a, x.b, x.c, x.d)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFiniteQuad [Finite R] : Finite (Quad R) :=
  Finite.of_equiv _ coords.symm

private lemma card_quad : Nat.card (Quad R) = Nat.card R ^ 4 := by
  rw [Nat.card_congr coords, Nat.card_prod, Nat.card_prod, Nat.card_prod]
  ring

variable [CommRing R]

private instance instOneQuad : One (Quad R) := ⟨⟨0, 0, 0, 0⟩⟩

private instance instMulQuad : Mul (Quad R) where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b,
    x.d + y.d + 2 * x.a * y.c + x.a ^ 2 * y.b⟩

private instance instInvQuad : Inv (Quad R) where
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b, -x.d + 2 * x.a * x.c - x.a ^ 2 * x.b⟩

private lemma quad_mul (x y : Quad R) : x * y =
    ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b, x.d + y.d + 2 * x.a * y.c + x.a ^ 2 * y.b⟩ :=
  rfl

private lemma quad_inv (x : Quad R) : x⁻¹ =
    ⟨-x.a, -x.b, -x.c + x.a * x.b, -x.d + 2 * x.a * x.c - x.a ^ 2 * x.b⟩ := rfl

private lemma quad_one : (1 : Quad R) = ⟨0, 0, 0, 0⟩ := rfl

private instance instGroupQuad : Group (Quad R) where
  one_mul x := by simp [quad_one, quad_mul]
  mul_one x := by simp [quad_one, quad_mul]
  mul_assoc x y z := by
    simp only [quad_mul, Quad.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  inv_mul_cancel x := by
    simp only [quad_one, quad_mul, quad_inv, Quad.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

private def scale (z : R) (x : Quad R) : Quad R :=
  ⟨z * x.a, z * x.b, z ^ 2 * x.c, z ^ 3 * x.d⟩

private lemma scale_mul (z w : R) (x : Quad R) : scale z (scale w x) = scale (z * w) x := by
  simp [scale, mul_pow, mul_assoc]

private lemma scale_one (x : Quad R) : scale 1 x = x := by simp [scale]

private def dilation (z : R) (hz : z ^ 5 = 1) : MulAut (Quad R) where
  toFun := scale z
  invFun := scale (z ^ 4)
  left_inv x := by rw [scale_mul, ← pow_succ, hz, scale_one]
  right_inv x := by rw [scale_mul, ← pow_succ', hz, scale_one]
  map_mul' x y := by
    simp only [scale, quad_mul, Quad.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

private lemma dilation_order {z : R} (hz : z ^ 5 = 1) (hne : z ≠ 1) :
    orderOf (dilation z hz) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · have h (n : ℕ) (x : Quad R) : (dilation z hz ^ n) x = scale (z ^ n) x := by
      induction n with
      | zero => rw [pow_zero, pow_zero, scale_one]; rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', MulAut.mul_apply, ih]
        exact scale_mul _ _ _
    apply MulEquiv.ext
    intro x
    rw [h, hz, scale_one]
    rfl
  · intro h
    have he := congrArg (fun α : MulAut (Quad R) => (α ⟨1, 0, 0, 0⟩).a) h
    change z * 1 = 1 at he
    exact hne ((mul_one z).symm.trans he)

private lemma pow_fixes {z x : R} (h : z * x = x) (n : ℕ) : z ^ n * x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, h, ih]

-- Each of z, z² and z³ generates the same cyclic group, so each fixed coordinate
-- is killed by the sum of the five powers of z acting as the identity.
private lemma fixed_bound [Finite R] {z : R} (hz : z ^ 5 = 1)
    (hs : ∑ i ∈ Finset.range 5, z ^ i = 0)
    (ht : Nat.card {x : R // (5 : ℕ) • x = 0} ≤ 5 ^ 4) :
    Nat.card {g : Quad R // dilation z hz g = g} ≤ (5 ^ 4) ^ 4 := by
  have kill {x : R} (h : z * x = x) : (5 : ℕ) • x = 0 := by
    have he := congrArg (· * x) hs
    simpa [Finset.sum_mul, pow_fixes h] using he
  have h6 : z ^ 6 = z := by rw [pow_succ, hz, one_mul]
  let encode (g : {g : Quad R // dilation z hz g = g}) : Quad {x : R // (5 : ℕ) • x = 0} :=
    ⟨⟨g.val.a, kill (congrArg Quad.a g.property)⟩,
     ⟨g.val.b, kill (congrArg Quad.b g.property)⟩,
     ⟨g.val.c, kill (by
       have hc : z ^ 2 * g.val.c = g.val.c := congrArg Quad.c g.property
       simpa only [← pow_mul, show 2 * 3 = 6 by decide, h6] using pow_fixes hc 3)⟩,
     ⟨g.val.d, kill (by
       have hd : z ^ 3 * g.val.d = g.val.d := congrArg Quad.d g.property
       simpa only [← pow_mul, show 3 * 2 = 6 by decide, h6] using pow_fixes hd 2)⟩⟩
  have hinj : Function.Injective encode := fun _ _ he =>
    Subtype.ext (congrArg (fun t => Quad.mk t.a.val t.b.val t.c.val t.d.val) he)
  refine (Nat.card_le_card_of_injective encode hinj).trans ?_
  rw [card_quad]
  exact Nat.pow_le_pow_left ht 4

-- An index bound m puts both m!-th powers in the subgroup, without normality.
-- The last coordinate of their iterated commutator is twice the cube of m!.
private lemma index_obstruction [Finite R] {m : ℕ} (H : Subgroup (Quad R))
    (hc : Subgroup.upperCentralSeries H 2 = ⊤) (hi : H.index ≤ m) :
    (↑(2 * m.factorial ^ 3 : ℕ) : R) = 0 := by
  have powers (g : Quad R) : g ^ m.factorial ∈ H :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd H.index_ne_zero g fun _ h h' =>
      Nat.dvd_factorial h (h'.trans hi)
  have hx (n : ℕ) : (⟨1, 0, 0, 0⟩ : Quad R) ^ n = ⟨n, 0, 0, 0⟩ := by
    induction n with
    | zero => simp [quad_one]
    | succ n ih => rw [pow_succ, ih]; simp [quad_mul]
  have hy (n : ℕ) : (⟨0, 1, 0, 0⟩ : Quad R) ^ n = ⟨0, n, 0, 0⟩ := by
    induction n with
    | zero => simp [quad_one]
    | succ n ih => rw [pow_succ, ih]; simp [quad_mul]
  let x : H := ⟨⟨m.factorial, 0, 0, 0⟩, hx m.factorial ▸ powers ⟨1, 0, 0, 0⟩⟩
  let y : H := ⟨⟨0, m.factorial, 0, 0⟩, hy m.factorial ▸ powers ⟨0, 1, 0, 0⟩⟩
  have h₂ : y ∈ Subgroup.upperCentralSeries H 2 := by rw [hc]; trivial
  have h₁ := Subgroup.mem_upperCentralSeries_succ_iff.mp h₂ x
  have he : ⁅⁅y, x⁆, x⁆ = 1 := Subgroup.mem_bot.mp
    (Subgroup.mem_upperCentralSeries_succ_iff.mp h₁ x)
  have hd := congrArg (fun u : H => u.val.d) he
  change (⁅⁅y.val, x.val⁆, x.val⁆ : Quad R).d = 0 at hd
  simp [x, y, commutatorElement_def, quad_mul, quad_inv] at hd
  push_cast
  ring_nf at hd ⊢
  exact hd

private lemma torsion_bound {A : Type} [AddMonoid A] {N d : ℕ} [NeZero N]
    (e : A ≃+ (Fin d → ZMod N)) : Nat.card {x : A // (5 : ℕ) • x = 0} ≤ 5 ^ d := by
  let f (x : {x : A // (5 : ℕ) • x = 0}) (i : Fin d) : {y : ZMod N // (5 : ℕ) • y = 0} :=
    ⟨e x.val i, by
      have h := congrArg e x.property
      rw [map_nsmul, map_zero] at h
      exact congrFun h i⟩
  have hinj : Function.Injective f := fun _ _ h =>
    Subtype.ext (e.injective (funext fun i => congrArg Subtype.val (congrFun h i)))
  refine (Nat.card_le_card_of_injective f hinj).trans ?_
  rw [Nat.card_fun, Nat.card_fin]
  apply Nat.pow_le_pow_left
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsAddCyclic.card_nsmul_eq_zero_le (by decide)

-- Adjoining a root of the fifth cyclotomic polynomial gives four free coordinates
-- over the base ring and does not change the characteristic.
private lemma coefficients (m : ℕ) :
    ∃ (S : Type) (_ : CommRing S) (_ : Finite S) (z : S),
      (∃ k : ℕ, Nat.card S = 5 ^ k) ∧ z ^ 5 = 1 ∧ z ≠ 1 ∧
      (∑ i ∈ Finset.range 5, z ^ i = 0) ∧
      Nat.card {x : S // (5 : ℕ) • x = 0} ≤ 5 ^ 4 ∧ (↑(2 * m.factorial ^ 3 : ℕ) : S) ≠ 0 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * m.factorial ^ 3 + 5) (show 1 < (5 : ℕ) by decide)
  have : Fact (1 < 5 ^ k) := ⟨by omega⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P := cyclotomic 5 (ZMod (5 ^ k))
  let S := AdjoinRoot P
  let z := AdjoinRoot.root P
  have hm : P.Monic := cyclotomic.monic _ _
  have hd : P.natDegree = 4 := by rw [natDegree_cyclotomic, Nat.totient_prime (by decide)]
  let e := (AdjoinRoot.powerBasisAux' hm).equivFun
  have : Finite S := Finite.of_equiv _ e.toEquiv.symm
  have ne (n : ℕ) (h : 0 < n) (hlt : n < 5 ^ k) : (n : S) ≠ 0 := by
    intro hn
    have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos hm
      (degree_cyclotomic_pos 5 _ (by decide))
    have hzero : (n : ZMod (5 ^ k)) = 0 := hinj (by rwa [map_natCast, map_zero])
    exact hlt.not_ge (Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff _ _).mp hzero))
  have hs : ∑ i ∈ Finset.range 5, z ^ i = 0 := by
    calc
      _ = aeval z (∑ i ∈ Finset.range 5, (X : (ZMod (5 ^ k))[X]) ^ i) := by
        rw [map_sum]; simp only [map_pow, aeval_X]
      _ = aeval z P := congrArg (aeval z) (cyclotomic_prime _ _).symm
      _ = 0 := (AdjoinRoot.aeval_eq P).trans AdjoinRoot.mk_self
  refine ⟨S, inferInstance, inferInstance, z, ⟨k * 4, ?_⟩, ?_, ?_, hs, ?_,
    ne _ (by positivity) (by omega)⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod, hd, pow_mul]
  · exact sub_eq_zero.mp (by rw [← geom_sum_mul, hs, zero_mul])
  · intro h
    apply ne 5 (by decide) (by omega)
    simpa [h] using hs
  · simpa only [hd] using torsion_bound e.toAddEquiv

/--
Resolved false: the Kourovka Archive answers 8.81(a) "Not necessarily", citing Khukhro (Math. Notes
38, 1985), who shows (zbMATH review Zbl 0598.20024) that there are no function `k(p, m)` and
constant `c` such that every finite metabelian `p`-group with an automorphism of order `p` having
`p^m` fixed points has a subgroup of index at most `k(p, m)` and class at most `c`; in particular no
function `f` bounds by `f(n)` the index of a subgroup of class at most `2` when there are at most
`n` fixed points. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory:
The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem
8.81 (B. Hartley); resolution: (a) E. I. Khukhro, Finite p-groups admitting an automorphism of order
p with a small number of fixed points, Math. Notes 38 (1985), 867-870,
https://doi.org/10.1007/BF01157528; (b) E. I. Khukhro, Lie rings and Lie groups admitting an almost
regular automorphism of prime order, Math. USSR-Sb. 71 (1992), 51-63, (a) zbMATH review Zbl
0598.20024: there are no function k(p, m) and constant c such that every finite metabelian p-group
with an automorphism of order p having p^m fixed points has a subgroup of index at most k(p, m) and
class at most c, which solves 8.81(a) in the negative; (b) abstract: a nilpotent periodic group with
an automorphism of prime order p having m fixed points has a nilpotent subgroup of index bounded in
terms of m and p and of class bounded in terms of p, a positive answer to Hartley's Question 8.81b;
Kourovka Archive of Solved Problems, Problem 8.81: a) Not necessarily; b) Yes, it does,
https://doi.org/10.1070/SM1992v071n01ABEH001390.
-/
public theorem classTwoSubgroupBoundedIndex_refuted : ¬ classTwoSubgroupBoundedIndex := by
  rintro ⟨f, hf⟩
  obtain ⟨S, _, _, z, ⟨k, hk⟩, hz, hne, hs, ht, hcast⟩ := coefficients (f ((5 ^ 4) ^ 4))
  have hp : IsPGroup 5 (Quad S) :=
    IsPGroup.of_card (n := k * 4) (by rw [card_quad, hk, pow_mul])
  obtain ⟨H, hc, hi⟩ := hf 5 (by decide) (Quad S) hp (dilation z hz)
    (dilation_order hz hne) _ (fixed_bound hz hs ht)
  exact hcast (index_obstruction H hc hi)

end MathlibExt.GroupTheory.AlmostRegularAutomorphismPGroupKourovka8Problem81Wanted
