/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RepresentationTheory.Basic

/-!
# Prime divisors of soluble groups and of element orders (Kourovka Notebook Problem 14.66)

For a finite soluble group `G` let `π(G)` be the set of primes dividing `|G|` and `ν(G)` the largest
number of primes dividing the order of one element. The problem, posed by A. Moretó, asks whether
`|π(G)|` is bounded linearly in `ν(G)`. This file proves `|π(G)| ≤ 25 ν(G) + 195`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.66 (A.
Moretó) (not read; unverified). UnsolvedMath record UM-00701051 (`KOU-14.66`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A linear bound is `|π(G)| ≤ a ν(G) + b` with absolute constants `a`, `b`; it is stated with any `m`
bounding the number of prime divisors of every element order, which is equivalent.

## The proof

The argument is self-contained. Apart from the Schur–Zassenhaus theorem it uses only coprime action
on elementary abelian subgroups.

* **Levels.** Let `X` be a set of primes dividing `|G|`. There are nontrivial elementary abelian
  `p`-subgroups `P p`, one for each `p ∈ X`, and a level for each `p ∈ X`, such that `P q`
  normalizes `P p` when the level of `q` is at most that of `p`, and each `p` of positive level has
  a parent `q ∈ X` one level lower with `⁅P p, P q⁆ = P p` (`exists_isLevelled`). This is an
  induction on `|G|`: take a normal elementary abelian `p`-subgroup `N` and a family in a subgroup
  of order prime to `p` that keeps all other primes. If the last level that acts nontrivially on `N`
  does so through `P q`, put `P p = ⁅N, P q⁆` one level higher. Subgroups of equal level commute.
* **Large primes.** Let `n = |π(G)|`. At most `39 + 8 ⌊n / 10⌋` primes are at most `3 n`, so it
  suffices to bound `|X|` by `5 ν(G)` for the set `X` of the primes in `π(G)` above `3 n`.
* **Dimension.** Let `w` of prime order `b` normalize an abelian group `A`, and let both act on an
  elementary abelian `p`-group `V`, where `p` does not divide `|A|`. If some `⁅u, w⁆` with `u ∈ A`
  acts nontrivially on `V`, then `|V| ≥ p ^ b` (`pow_le_card_of_commutator`). Otherwise the
  characteristic polynomial of `w` on `V` has degree less than `b`. Average it over the conjugates
  of `w` by `A` and multiply by `⁅u, w⁆ - 1`: only the constant term survives, and it is not zero.
* **Few conditions.** Let an abelian group `U` act on an abelian group `V`. Outside every proper
  subgroup of `V` there is an element whose centralizer has index at most `p` in every subgroup of
  `U` of exponent `p`, for every prime `p` not dividing `|V|` (`exists_almostCentral`).
* **Sweep.** Fix a residue modulo `3` and go through the levels `≥ 2` with this residue, starting
  with the lowest. For each `p` of the current level choose `x p ≠ 1` in `P p` that commutes with
  all earlier choices and with one triple of elements for each later prime `q`, taken from `P q` and
  from the subgroups of its parent and of the parent of its parent. The triple of `q` keeps the
  subgroup of `P q` that commutes with all choices so far large, by the dimension bound: it has
  order at least `q ^ b` with `b > 3 |X|`. As there are at most `3 |X|` conditions of index at most
  `p` on `x p`, they can be met (`IsLevelled.exists_next`). All chosen elements commute.
* **Count.** So `X` is covered by five classes: level `0`, level `1` and the three residues modulo
  `3` for the levels `≥ 2`. The product of the elements chosen for one class has an order divisible
  by all primes of the class, so each class has at most `ν(G)` primes (`IsLevelled.card_le`).
-/

namespace MathlibExt.GroupTheory.SolublePrimeDivisorsLinearBoundKourovka14Problem66Wanted

@[expose] public section

/-- **Linear bound on the prime divisors of a finite soluble group (Kourovka 14.66).** The
statement, posed by A. Moretó, that there are natural numbers $a$ and $b$ such that for every
finite soluble group $G$ and every natural number $m$, if the order of every element of $G$ has at
most $m$ distinct prime divisors, then $|G|$ has at most $am + b$ distinct prime divisors.

Equivalently, $|\pi(G)| \le a\,\nu(G) + b$ for every finite soluble group $G$, where $\pi(G)$ is
the set of primes dividing $|G|$ and $\nu(G)$ is the largest number of distinct primes dividing
the order of a single element of $G$. -/
def solublePrimeCountLinearInElementPrimeCount : Prop :=
  ∃ a b : ℕ, ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ∀ m : ℕ,
    (∀ g : G, (orderOf g).primeFactors.card ≤ m) → (Nat.card G).primeFactors.card ≤ a * m + b

end

open Finset
open scoped IsMulCommutative commutatorElement

/-! ### Actions on a finite abelian group -/

section Action

variable {U V : Type*} [Group U] [AddCommGroup V]

private lemma mem_of_nsmul_mem {K : AddSubgroup V} {n : ℕ} (hn : n.Coprime (Nat.card V)) {v : V}
    (h : n • v ∈ K) : v ∈ K := by
  obtain ⟨m, hm⟩ := exists_nsmul_eq_self_of_coprime
    (hn.coprime_dvd_right (addOrderOf_dvd_natCard v))
  exact hm ▸ K.nsmul_mem h m

/-- Let `U` act on `V` with `|U|` prime to `|V|`, and let the subgroup `W₁` of `V` contain all
`v - x v`. A subgroup of `V` that contains `w - x w` for all `w ∈ W₁` then contains all `v - x v`.
-/
private lemma sub_apply_mem_of_coprime [Finite U] (ρ : Representation ℤ U V)
    (hcop : (Nat.card U).Coprime (Nat.card V)) {W₁ W₂ : AddSubgroup V}
    (h₁ : ∀ x v, v - ρ x v ∈ W₁) (h₂ : ∀ x, ∀ w ∈ W₁, w - ρ x w ∈ W₂) (x : U) (v : V) :
    v - ρ x v ∈ W₂ := by
  have := Fintype.ofFinite U
  refine mem_of_nsmul_mem hcop ?_
  have hsum : Nat.card U • v = ∑ y : U, (v - ρ y v) + ∑ y : U, ρ y v := by
    rw [← sum_add_distrib]; simp [Nat.card_eq_fintype_card]
  have hfix : ρ x (∑ y : U, ρ y v) = ∑ y : U, ρ y v := by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => by rw [Equiv.coe_mulLeft, map_mul]; rfl
  have : Nat.card U • (v - ρ x v) = ∑ y : U, (v - ρ y v) - ρ x (∑ y : U, (v - ρ y v)) := by
    rw [smul_sub, ← map_nsmul, hsum, map_add, hfix]; abel
  rw [this]
  exact h₂ x _ (W₁.sum_mem fun y _ => h₁ y v)

private lemma sum_range_pow_mul {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime) {Y : R}
    (hY : Y ^ p = 1) {j : ℕ} (hj : j ∈ range p) (hj0 : j ≠ 0) :
    ∑ i ∈ range p, Y ^ (i * j) = ∑ i ∈ range p, Y ^ i := by
  have hmaps : Set.MapsTo (fun i => i * j % p) (range p : Set ℕ) (range p) := fun i _ => by
    simpa using Nat.mod_lt _ hp.pos
  have hinj : Set.InjOn (fun i => i * j % p) (range p : Set ℕ) := by
    intro a ha b hb hab
    have h := Nat.ModEq.cancel_right_of_coprime
      (Nat.coprime_of_lt_prime hj0 (mem_range.1 hj) hp) (show a * j ≡ b * j [MOD p] from hab)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hb)] at h
  exact sum_nbij (fun i => i * j % p) (fun i hi => hmaps hi) hinj
    (surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl) fun i _ => pow_eq_pow_mod _ hY

/-- For commuting `X` and `Y` with `Y ^ p = 1`, the sums of the first `p` powers of the elements
`X * Y ^ i` and of `Y` add up to `p` plus the product of these sums for `Y` and `X`. -/
private lemma sum_cyclic_identity {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime) {X Y : R}
    (hXY : Commute X Y) (hY : Y ^ p = 1) :
    ∑ i ∈ range p, ∑ j ∈ range p, (X * Y ^ i) ^ j + ∑ j ∈ range p, Y ^ j =
      (p : R) + (∑ j ∈ range p, Y ^ j) * ∑ j ∈ range p, X ^ j := by
  have h0 : (0 : ℕ) ∈ range p := mem_range.2 hp.pos
  have hterm : ∀ j ∈ (range p).erase 0,
      ∑ i ∈ range p, (X * Y ^ i) ^ j = (∑ i ∈ range p, Y ^ i) * X ^ j := by
    intro j hj
    rw [← sum_range_pow_mul hp hY (mem_of_mem_erase hj) (ne_of_mem_erase hj), sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [(hXY.pow_right i).mul_pow, ← pow_mul, ((hXY.pow_right _).pow_left _).eq]
  rw [sum_comm, ← add_sum_erase _ _ h0, sum_congr rfl hterm, ← mul_sum,
    ← add_sum_erase (range p) (fun j => X ^ j) h0]
  simp only [pow_zero, sum_const, card_range, nsmul_eq_mul, mul_one, mul_add]
  abel

/-- If a commutative group `U` acts on `V`, then outside every proper subgroup of `V` there is a
vector `v` such that, for every prime `p` not dividing `|V|`, any two elements `x`, `y` of `U` with
`x ^ p = y ^ p = 1` and `x v ≠ v` have a product `y * x ^ k` that fixes `v`. -/
private lemma exists_notMem_cyclic_stabilizer [IsMulCommutative U] [Finite U] [Finite V]
    (ρ : Representation ℤ U V) {K : AddSubgroup V} (hK : K ≠ ⊤) :
    ∃ v, v ∉ K ∧ ∀ p : ℕ, p.Prime → p.Coprime (Nat.card V) → ∀ x y : U, x ^ p = 1 → y ^ p = 1 →
      ρ x v ≠ v → ∃ k : ℕ, ρ (y * x ^ k) v = v := by
  -- take `v` outside `K` with the largest stabilizer
  have hne : ∃ v, v ∉ K := by simpa [AddSubgroup.eq_top_iff'] using hK
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image {v | v ∉ K} (fun v => {u | ρ u v = v}.ncard)
    (Set.toFinite _) hne
  refine ⟨v, hv, fun p hp hcop x y hx hy hxv => ?_⟩
  by_contra! hcon
  -- averages over a cyclic group outside the stabilizer lie in `K`
  have key : ∀ g : U, g ^ p = 1 → ρ g v ≠ v → ∀ w : V, (∀ u, ρ u v = v → ρ u w = w) →
      (∑ j ∈ range p, ρ g ^ j) w ∈ K := by
    intro g hg hgv w hw
    by_contra hK'
    refine absurd (hmax _ hK') (not_le.2 (Set.ncard_lt_ncard ⟨fun u hu => ?_, fun h => hgv
      (h ?_)⟩ (Set.toFinite _)))
    · have hc : ρ u * ∑ j ∈ range p, ρ g ^ j = (∑ j ∈ range p, ρ g ^ j) * ρ u := by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun j _ => by rw [← map_pow, ← map_mul, ← map_mul, mul_comm']
      have h := congrArg (fun T : Module.End ℤ V => T w) hc
      simp only [mul_apply_eq_comp, hw u hu] at h
      exact h
    · have h := mul_geom_sum (ρ g) p
      rw [← map_pow, hg, map_one, sub_self, sub_mul, one_mul, sub_eq_zero] at h
      exact congrArg (fun T : Module.End ℤ V => T w) h
  have hid := congrArg (fun T : Module.End ℤ V => T v) (sum_cyclic_identity (X := ρ y) (Y := ρ x) hp
    ((show Commute y x from mul_comm' y x).map ρ) (by rw [← map_pow, hx, map_one]))
  have hyx : ∀ i, ρ y * ρ x ^ i = ρ (y * x ^ i) := fun i => by rw [map_mul, map_pow]
  simp only [hyx, LinearMap.add_apply, LinearMap.sum_apply _ _ v, mul_apply_eq_comp,
    natCast_apply_eq_smul] at hid
  refine hv (mem_of_nsmul_mem hcop ?_)
  rw [← sub_eq_iff_eq_add.2 hid]
  refine K.sub_mem (K.add_mem (K.sum_mem fun i _ => ?_) ?_) (key x hx hxv _ fun u hu => ?_)
  · rw [← LinearMap.sum_apply]
    refine key _ ?_ (hcon i) v fun u hu => hu
    rw [(show Commute y (x ^ i) from mul_comm' _ _).mul_pow, hy, ← pow_mul, mul_comm i, pow_mul, hx,
      one_pow, one_mul]
  · simpa only [LinearMap.sum_apply] using key x hx hxv v fun u hu => hu
  · rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← map_pow, ← mul_apply_eq_comp, ← map_mul, mul_comm', map_mul, mul_apply_eq_comp, hu]

end Action

/-! ### The dimension of a nontrivial action -/

section Dimension

/-- If `z` normalizes a commutative subgroup `A`, then `⁅a, z ^ k⁆` is a commutator `⁅c, z⁆`. -/
private lemma exists_commutator_pow_eq {Γ : Type*} [Group Γ] {A : Subgroup Γ} [IsMulCommutative A]
    {z : Γ} (hz : ∀ a ∈ A, z * a * z⁻¹ ∈ A) {a : Γ} (ha : a ∈ A) (k : ℕ) :
    ∃ c ∈ A, ⁅a, z ^ k⁆ = ⁅c, z⁆ := by
  induction k with
  | zero => exact ⟨1, A.one_mem, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨a * (z * c * z⁻¹), A.mul_mem ha (hz c hc), ?_⟩
    have h₁ : z * ⁅c, z⁆ * z⁻¹ ∈ A := hz _ (by
      simpa [commutatorElement_def, mul_assoc] using A.mul_mem hc (hz _ (A.inv_mem hc)))
    have h₂ : ⁅a, z ^ (k + 1)⁆ = a * ((z * a⁻¹ * z⁻¹) * (z * ⁅c, z⁆ * z⁻¹)) := by
      rw [← h]; simp [commutatorElement_def, pow_succ', mul_assoc]
    rw [h₂, setLike_mul_comm (hz _ (A.inv_mem ha)) h₁]
    simp [commutatorElement_def, mul_assoc]

/-- Let `b` be prime and let `y` with `y ^ b = 1` normalize a finite commutative subgroup `A` whose
order is not zero in the field. If a commutator `⁅a, y⁆` with `a ∈ A` acts nontrivially on a vector
space, then the space has dimension at least `b`. -/
private lemma le_finrank_of_commutator {F V Γ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Group Γ] (ρ : Representation F Γ V) {A : Subgroup Γ} [Finite A]
    [IsMulCommutative A] (hcard : (Nat.card A : F) ≠ 0) {y : Γ} {b : ℕ} (hb : b.Prime)
    (hy : y ^ b = 1) (hyA : ∀ a ∈ A, y * a * y⁻¹ ∈ A) {a : Γ} (ha : a ∈ A)
    (h : ρ ⁅a, y⁆ ≠ 1) : b ≤ Module.finrank F V := by
  by_contra! hlt
  have := Fintype.ofFinite A
  have hyn : ∀ n : ℕ, ∀ c ∈ A, y ^ n * c * (y ^ n)⁻¹ ∈ A := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact fun c hc => by simpa [pow_succ', mul_assoc] using hyA _ (ih c hc)
  have hhA : ⁅a, y⁆ ∈ A := by
    simpa [commutatorElement_def, mul_assoc] using A.mul_mem ha (hyA _ (A.inv_mem ha))
  -- the sums of the conjugates of the powers of `y`
  let S : ℕ → Module.End F V := fun i => ∑ w : A, ρ (w * y ^ i * (w : Γ)⁻¹)
  have hS : ∀ i, i ≠ 0 → i < b → ρ ⁅a, y⁆ * S i = S i := by
    intro i hi0 hib
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime
      ((Nat.coprime_of_lt_prime hi0 hib hb).symm.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hy))
    obtain ⟨c, hc, hce⟩ := exists_commutator_pow_eq (hyn i) ha k
    rw [hk] at hce
    simp only [S, mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (⟨c, hc⟩ : A)) _ _ fun w => ?_
    rw [← map_mul]
    congr 1
    calc ⁅a, y⁆ * (w * y ^ i * (w : Γ)⁻¹) = w * (⁅a, y⁆ * y ^ i) * (w : Γ)⁻¹ := by
          simp only [← mul_assoc, setLike_mul_comm hhA w.2]
      _ = w * (c * y ^ i * c⁻¹) * (w : Γ)⁻¹ := by rw [hce, commutatorElement_def]; simp
      _ = _ := by simp [mul_assoc]
  -- average the characteristic polynomial of `y`
  set f : Module.End F V := ρ y
  have hsum : ∑ i ∈ range (Module.finrank F V + 1), f.charpoly.coeff i • S i = 0 := by
    have hch := f.aeval_self_charpoly
    rw [Polynomial.aeval_eq_sum_range, f.charpoly_natDegree] at hch
    simp only [S, smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun w _ => ?_
    calc _ = ρ w * (∑ i ∈ range (Module.finrank F V + 1), f.charpoly.coeff i • f ^ i) *
          ρ (w : Γ)⁻¹ := by
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun i _ => by
            rw [map_mul, map_mul, map_pow, mul_smul_comm, smul_mul_assoc]
      _ = 0 := by rw [hch, mul_zero, zero_mul]
  -- only the constant term survives
  have hzero : f.charpoly.coeff 0 • (Nat.card A : F) • (ρ ⁅a, y⁆ - 1) = 0 := by
    have h₁ := congrArg (fun T : Module.End F V => (ρ ⁅a, y⁆ - 1) * T) hsum
    simp only [mul_zero, mul_sum, mul_smul_comm, sub_mul, one_mul] at h₁
    rw [sum_eq_single 0 (fun i hi hi0 => by
      rw [hS i hi0 (by have := mem_range.1 hi; omega), sub_self, smul_zero]) (by simp)] at h₁
    have h₂ : S 0 = (Nat.card A : F) • 1 := by
      simp [S, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul, -map_mul]
    rwa [h₂, mul_smul_comm, mul_one, ← smul_sub] at h₁
  have hdet : f.charpoly.coeff 0 ≠ 0 := fun h0 => by
    have h₁ := f.det_eq_sign_charpoly_coeff
    rw [h0, mul_zero] at h₁
    exact (f.isUnit_iff_isUnit_det.1 ((Group.isUnit y).map ρ)).ne_zero h₁
  exact h (sub_eq_zero.1 ((smul_eq_zero.1 ((smul_eq_zero.1 hzero).resolve_left hdet)).resolve_left
    hcard))

/-- Additive endomorphisms are linear over `ZMod q`. -/
private def endToZMod {V : Type*} [AddCommGroup V] (q : ℕ) [Module (ZMod q) V] :
    Module.End ℤ V →* Module.End (ZMod q) V where
  toFun f := f.toAddMonoidHom.toZModLinearMap q
  map_one' := by ext x; simp
  map_mul' f g := by ext x; simp

private lemma pow_le_card_of_ne_one {V Γ : Type*} [AddCommGroup V] [Finite V] [Group Γ] {q b : ℕ}
    [Fact q.Prime] [Module (ZMod q) V] (ρ : Representation ℤ Γ V) {A : Subgroup Γ} [Finite A]
    [IsMulCommutative A] (hqA : ¬ q ∣ Nat.card A) {y : Γ} (hb : b.Prime) (hy : y ^ b = 1)
    (hyA : ∀ a ∈ A, y * a * y⁻¹ ∈ A) {a : Γ} (ha : a ∈ A) (h : ρ ⁅a, y⁆ ≠ 1) :
    q ^ b ≤ Nat.card V := by
  have hfin := le_finrank_of_commutator (F := ZMod q) ((endToZMod q).comp ρ)
    (fun h0 => hqA ((ZMod.natCast_eq_zero_iff _ _).1 h0)) hb hy hyA ha fun h' => h
      (LinearMap.ext fun v => congrArg (fun T : Module.End (ZMod q) V => T v) h')
  rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod]
  exact Nat.pow_le_pow_right (Fact.out : q.Prime).pos hfin

end Dimension

/-! ### Conjugation on commutative subgroups -/

section Conjugation

variable {G : Type*} [Group G]

/-- The normalizer of a commutative subgroup `V` acts on `V` by conjugation. -/
private def conjRep (V : Subgroup G) [IsMulCommutative V] :
    Representation ℤ (Subgroup.normalizer (V : Set G)) (Additive V) :=
  letI := MulDistribMulAction.compHom V V.normalizerMonoidHom
  Representation.ofMulDistribMulAction (Subgroup.normalizer (V : Set G)) V

private lemma coe_conjRep {V : Subgroup G} [IsMulCommutative V]
    (g : Subgroup.normalizer (V : Set G)) (v : V) :
    ((conjRep V g (Additive.ofMul v)).toMul : G) = g * v * (g : G)⁻¹ := rfl

private lemma conjRep_eq_self_iff {V : Subgroup G} [IsMulCommutative V]
    (g : Subgroup.normalizer (V : Set G)) (v : V) :
    conjRep V g (Additive.ofMul v) = Additive.ofMul v ↔ Commute (g : G) v := by
  rw [← Additive.toMul.injective.eq_iff, ← Subtype.coe_inj, coe_conjRep, toMul_ofMul,
    mul_inv_eq_iff_eq_mul]
  rfl

private lemma commutator_commutator_eq_of_coprime [Finite G] {N Q : Subgroup G}
    [IsMulCommutative N] (hQN : Q ≤ Subgroup.normalizer (N : Set G))
    (hcop : (Nat.card Q).Coprime (Nat.card N)) : ⁅⁅N, Q⁆, Q⁆ = ⁅N, Q⁆ := by
  refine le_antisymm (Subgroup.commutator_mono_left
    (Subgroup.le_normalizer_iff_commutator_le_left.1 hQN))
    (Subgroup.commutator_le.2 fun n hn x hx => ?_)
  have key : ∀ (M : Subgroup G) (x : Q) (v : Additive N),
      v - conjRep N (Subgroup.inclusion hQN x) v ∈ (M.subgroupOf N).toAddSubgroup ↔
        ⁅(v.toMul : G), (x : G)⁆ ∈ M := by
    intro M x v
    have : ((v - conjRep N (Subgroup.inclusion hQN x) v).toMul : G) = ⁅(v.toMul : G), (x : G)⁆ := by
      change (v.toMul : G) / (x * v.toMul * (x : G)⁻¹) = _
      simp [commutatorElement_def, div_eq_mul_inv, mul_assoc]
    rw [← this]
    rfl
  exact (key _ ⟨x, hx⟩ (Additive.ofMul ⟨n, hn⟩)).1 (sub_apply_mem_of_coprime
    ((conjRep N).comp (Subgroup.inclusion hQN)) hcop
    (fun x v => (key ⁅N, Q⁆ x v).2 (Subgroup.commutator_mem_commutator v.toMul.2 x.2))
    (fun x w hw => (key _ x w).2 (Subgroup.commutator_mem_commutator hw x.2)) _ _)

/-- The centralizer of `v` has index at most `p` in every subgroup of `U` of exponent `p`. -/
private def AlmostCentral (U : Subgroup G) (p : ℕ) (v : G) : Prop :=
  ∀ S ≤ U, (∀ x ∈ S, x ^ p = 1) →
    Nat.card S ≤ p * Nat.card (S ⊓ Subgroup.centralizer {v} : Subgroup G)

/-- Let a commutative subgroup `U` normalize the commutative subgroup `V`. Outside every subgroup
not containing `V` there is an element of `V` that is almost central for `U` at all primes not
dividing `|V|`. -/
private lemma exists_almostCentral [Finite G] {U V K : Subgroup G} [IsMulCommutative U]
    [IsMulCommutative V] (hUV : U ≤ Subgroup.normalizer (V : Set G)) (hK : ¬ V ≤ K) :
    ∃ v ∈ V, v ∉ K ∧ ∀ p : ℕ, p.Prime → p.Coprime (Nat.card V) → AlmostCentral U p v := by
  obtain ⟨v, hv, h⟩ := exists_notMem_cyclic_stabilizer
    ((conjRep V).comp (Subgroup.inclusion hUV)) (K := (K.subgroupOf V).toAddSubgroup)
    fun htop => hK fun v hv => (htop ▸ AddSubgroup.mem_top _ :
      Additive.ofMul (⟨v, hv⟩ : V) ∈ (K.subgroupOf V).toAddSubgroup)
  refine ⟨v.toMul, v.toMul.2, hv, fun p hp hcop S hSU hS => ?_⟩
  by_cases hle : S ≤ Subgroup.centralizer {(v.toMul : G)}
  · rw [inf_eq_left.2 hle]
    exact Nat.le_mul_of_pos_left _ hp.pos
  obtain ⟨x, hx, hxv⟩ := IsConcreteLE.not_le_iff_exists.1 hle
  -- the powers of `x` represent all cosets of the centralizer
  have hsurj : Function.Surjective
      fun c : Fin p × (S ⊓ Subgroup.centralizer {(v.toMul : G)} : Subgroup G) =>
        (⟨c.2 * (x ^ (c.1 : ℕ))⁻¹, mul_mem c.2.2.1 (inv_mem (pow_mem hx _))⟩ : S) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := h p hp hcop ⟨x, hSU hx⟩ ⟨y, hSU hy⟩ (Subtype.ext (hS x hx))
      (Subtype.ext (hS y hy)) fun h => hxv
        (Subgroup.mem_centralizer_singleton_iff.2 ((conjRep_eq_self_iff _ _).1 h))
    refine ⟨(⟨k % p, Nat.mod_lt _ hp.pos⟩, ⟨y * x ^ k, mul_mem hy (pow_mem hx _),
      Subgroup.mem_centralizer_singleton_iff.2 ((conjRep_eq_self_iff _ _).1 hk)⟩), Subtype.ext ?_⟩
    change y * x ^ k * (x ^ (k % p))⁻¹ = y
    rw [← pow_eq_pow_mod k (hS x hx), mul_inv_cancel_right]
  simpa [Nat.card_prod] using Nat.card_le_card_of_surjective _ hsurj

/-- Let `b` be prime, let `y` with `y ^ b = 1` normalize the commutative subgroup `A`, and let both
normalize a commutative subgroup `V` whose elements satisfy `v ^ q = 1` for a prime `q` that does
not divide `|A|`. If a commutator `⁅a, y⁆` with `a ∈ A` does not centralize `V`, then `|V|` is at
least `q ^ b`. -/
private lemma pow_le_card_of_commutator [Finite G] {V A : Subgroup G} [IsMulCommutative V]
    [IsMulCommutative A] {q b : ℕ} (hq : q.Prime) (hVq : ∀ v ∈ V, v ^ q = 1)
    (hqA : ¬ q ∣ Nat.card A) (hAV : A ≤ Subgroup.normalizer (V : Set G)) {y : G} (hb : b.Prime)
    (hy : y ^ b = 1) (hyV : y ∈ Subgroup.normalizer (V : Set G)) (hyA : ∀ a ∈ A, y * a * y⁻¹ ∈ A)
    {a v : G} (ha : a ∈ A) (hv : v ∈ V) (h : ¬ Commute ⁅a, y⁆ v) : q ^ b ≤ Nat.card V := by
  have : Fact q.Prime := ⟨hq⟩
  let : Module (ZMod q) (Additive V) := AddCommGroup.zmodModule fun v =>
    Additive.toMul.injective (Subtype.ext (hVq _ v.toMul.2))
  rw [← Nat.card_congr (Additive.toMul (α := V))]
  refine pow_le_card_of_ne_one (conjRep V) (A := A.subgroupOf (Subgroup.normalizer (V : Set G))) ?_
    (y := ⟨y, hyV⟩) hb (Subtype.ext hy) (fun a ha => hyA _ ha) (a := ⟨a, hAV ha⟩) ha
    fun h' => h ((conjRep_eq_self_iff _ (⟨v, hv⟩ : V)).1
      (congrArg (fun T : Module.End ℤ (Additive V) => T (Additive.ofMul ⟨v, hv⟩)) h'))
  rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAV).toEquiv]

end Conjugation

/-! ### Levelled families of elementary abelian subgroups -/

section Levelled

universe u

/-- A nontrivial finite soluble group has a nontrivial normal elementary abelian subgroup. -/
private lemma exists_normal_elementary {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hG : Group.IsSolvable G) : ∃ p : ℕ, p.Prime ∧ ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
      IsMulCommutative N ∧ ∀ x ∈ N, x ^ p = 1 := by
  classical
  -- the last nontrivial term `A` of the derived series
  have hex : ∃ n, Subgroup.derivedSeries G n = ⊥ := hG.solvable
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec hex
    rw [h0, Subgroup.derivedSeries_zero] at this
    exact top_ne_bot this
  set A := Subgroup.derivedSeries G n
  have hA : A ≠ ⊥ := Nat.find_min hex (by omega)
  have hAcomm : IsMulCommutative A := by
    rw [← Subgroup.commutator_self_eq_bot_iff, ← Subgroup.derivedSeries_succ, ← hn]
    exact Nat.find_spec hex
  have hp := Nat.minFac_prime fun h => hA (Subgroup.card_eq_one.1 h)
  set p := (Nat.card A).minFac
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p (Nat.minFac_dvd (Nat.card A))
  have hAn : A.Normal := Subgroup.derivedSeries_normal G n
  let N : Subgroup G :=
    { carrier := {x | x ∈ A ∧ x ^ p = 1}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [(show Commute a b from setLike_mul_comm ha.1 hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨one_mem _, one_pow _⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hNA : N ≤ A := fun x hx => hx.1
  refine ⟨p, hp, N, ⟨fun x hx g => ⟨hAn.conj_mem x hx.1 g, by
    rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩, fun hbot => ?_, isMulCommutative_anti hNA,
    fun x hx => hx.2⟩
  have hxN : (x : G) ∈ N := ⟨x.2, by rw [← Subgroup.coe_pow, ← hx, pow_orderOf_eq_one]; rfl⟩
  rw [hbot, Subgroup.mem_bot, OneMemClass.coe_eq_one] at hxN
  rw [hxN, orderOf_one] at hx
  exact hp.one_lt.ne hx

private lemma not_dvd_card_of_pow_eq_one {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hN : ∀ x ∈ N, x ^ p = 1) :
    ¬ q ∣ Nat.card N := by
  intro h
  have := Fact.mk hq
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q h
  have : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (Subtype.ext (hN x x.2))
  exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hx ▸ this))

private lemma coprime_card_of_pow_eq_one {G : Type*} [Group G] [Finite G] {N M : Subgroup G}
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hN : ∀ x ∈ N, x ^ p = 1)
    (hM : ∀ x ∈ M, x ^ q = 1) : (Nat.card N).Coprime (Nat.card M) := by
  refine Nat.coprime_of_dvd fun r hr h₁ h₂ => ?_
  by_cases h : r = p
  · exact not_dvd_card_of_pow_eq_one hq hr (h ▸ hqp.symm) hM h₂
  · exact not_dvd_card_of_pow_eq_one hp hr h hN h₁

/-- A finite soluble group has, for every prime `p`, a subgroup of order prime to `p` whose order is
divisible by all other primes that divide the order of the group. -/
private lemma exists_primeComplement (n : ℕ) : ∀ {G : Type u} [Group G] [Finite G],
    Nat.card G = n → Group.IsSolvable G → ∀ p : ℕ, p.Prime → ∃ K : Subgroup G,
      ¬ p ∣ Nat.card K ∧ ∀ q : ℕ, q.Prime → q ≠ p → q ∣ Nat.card G → q ∣ Nat.card K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn hs p hp
  rcases subsingleton_or_nontrivial G with hG | hG
  · refine ⟨⊥, by simpa using hp.one_lt.ne', fun q hq _ h => ?_⟩
    rw [Nat.card_unique] at h
    exact absurd (Nat.dvd_one.1 h) hq.one_lt.ne'
  -- lift a subgroup `K` of the quotient by a normal elementary abelian `r`-subgroup `N`
  obtain ⟨r, hr, N, hNn, hN, -, hNr⟩ := exists_normal_elementary hs
  have hcardN : Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup N
  obtain ⟨K, hKp, hK⟩ := ih (Nat.card (G ⧸ N)) (by
    rw [← hn, hcardN]
    exact lt_mul_of_one_lt_right Nat.card_pos (Finite.one_lt_card_iff_nontrivial.2
      ((Subgroup.nontrivial_iff_ne_bot N).2 hN))) rfl inferInstance p hp
  set K₁ := K.comap (QuotientGroup.mk' N) with hK₁
  have hKcard : Nat.card K₁ = Nat.card N * Nat.card K := by
    have h₁ := K₁.card_mul_index
    rw [hK₁, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), hcardN,
      ← K.card_mul_index, ← hK₁] at h₁
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite) ?_
    rw [h₁]; ring
  have hdvd : ∀ q : ℕ, q.Prime → q ≠ p → q ∣ Nat.card G → q ∣ Nat.card N ∨ q ∣ Nat.card K :=
    fun q hq hqp h => ((hq.dvd_mul.1 (hcardN ▸ h)).imp_left (hK q hq hqp)).symm
  by_cases hrp : r = p
  · -- if `r = p`, then `N` has a complement in the preimage
    subst hrp
    have hNK : N ≤ K₁ := (QuotientGroup.ker_mk' N).symm.le.trans (Subgroup.comap_mono bot_le)
    have hcN : Nat.card (N.subgroupOf K₁) = Nat.card N :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv
    have hcancel : ∀ {k : ℕ}, Nat.card (N.subgroupOf K₁) * k = Nat.card K₁ → k = Nat.card K :=
      fun h => Nat.eq_of_mul_eq_mul_left Nat.card_pos (hcN ▸ h.trans hKcard)
    obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime (N := N.subgroupOf K₁) (by
      rw [hcN, hcancel (N.subgroupOf K₁).card_mul_index]
      refine Nat.Coprime.symm (Nat.coprime_of_dvd fun q hq h₁ h₂ => ?_)
      exact not_dvd_card_of_pow_eq_one hr hq (fun h => hKp (h ▸ h₁)) hNr h₂)
    have hHcard : Nat.card (H.map K₁.subtype) = Nat.card K := by
      rw [← Nat.card_congr (H.equivMapOfInjective _ K₁.subtype_injective).toEquiv]
      exact hcancel hH.card_mul_card
    exact ⟨H.map K₁.subtype, hHcard ▸ hKp, fun q hq hqr h => hHcard ▸
      (hdvd q hq hqr h).resolve_left (not_dvd_card_of_pow_eq_one hr hq hqr hNr)⟩
  · refine ⟨K₁, fun h => ?_, fun q hq hqp h => ?_⟩
    · exact (hp.dvd_mul.1 (hKcard ▸ h)).elim
        (not_dvd_card_of_pow_eq_one hr hp (Ne.symm hrp) hNr) hKp
    · rw [hKcard]
      exact (hdvd q hq hqp h).elim (fun h => h.mul_right _) fun h => h.mul_left _

/-- For each prime `p` in `X` a nontrivial elementary abelian `p`-subgroup `P p` and a level
`lev p`, such that `P q` normalizes `P p` when `lev q ≤ lev p`, and every `p` of positive level has
a parent `q` with `lev q + 1 = lev p` and `⁅P p, P q⁆ = P p`. -/
private structure IsLevelled {G : Type*} [Group G] (X : Finset ℕ) (lev : ℕ → ℕ)
    (P : ℕ → Subgroup G) : Prop where
  prime : ∀ p ∈ X, p.Prime
  ne_bot : ∀ p ∈ X, P p ≠ ⊥
  comm : ∀ p ∈ X, IsMulCommutative (P p)
  pow_eq_one : ∀ p ∈ X, ∀ x ∈ P p, x ^ p = 1
  le_normalizer : ∀ p ∈ X, ∀ q ∈ X, lev q ≤ lev p → P q ≤ Subgroup.normalizer (P p : Set G)
  exists_parent : ∀ p ∈ X, 0 < lev p → ∃ q ∈ X, lev q + 1 = lev p ∧ ⁅P p, P q⁆ = P p

private lemma le_normalizer_commutator {G : Type*} [Group G] {H N Q : Subgroup G}
    (hN : H ≤ Subgroup.normalizer (N : Set G)) (hQ : H ≤ Subgroup.normalizer (Q : Set G)) :
    H ≤ Subgroup.normalizer ((⁅N, Q⁆ : Subgroup G) : Set G) := by
  have key : ∀ h ∈ H, ∀ g ∈ ⁅N, Q⁆, h * g * h⁻¹ ∈ ⁅N, Q⁆ := fun h hh g hg =>
    (Subgroup.commutator_le.2 fun n hn q hq => by
      change h * ⁅n, q⁆ * h⁻¹ ∈ ⁅N, Q⁆
      rw [conjugate_commutatorElement]
      exact Subgroup.commutator_mem_commutator ((Subgroup.mem_normalizer_iff.1 (hN hh) n).1 hn)
        ((Subgroup.mem_normalizer_iff.1 (hQ hh) q).1 hq) :
      ⁅N, Q⁆ ≤ ⁅N, Q⁆.comap (MulAut.conj h).toMonoidHom) hg
  refine fun h hh => Subgroup.mem_normalizer_iff.2 fun g => ⟨key h hh g, fun hg => ?_⟩
  simpa [mul_assoc] using key h⁻¹ (H.inv_mem hh) _ hg

/-- A levelled family can be enlarged by a prime `p` with a normal elementary abelian
`p`-subgroup. -/
private lemma IsLevelled.exists_insert {G : Type*} [Group G] [Finite G] {X : Finset ℕ}
    {lev : ℕ → ℕ} {P : ℕ → Subgroup G} (h : IsLevelled X lev P) {p : ℕ} (hp : p.Prime)
    (hpX : p ∉ X) {N : Subgroup G} [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hNp : ∀ x ∈ N, x ^ p = 1) : ∃ lev' P', IsLevelled (G := G) (insert p X) lev' P' := by
  classical
  have hNle : ∀ H : Subgroup G, H ≤ Subgroup.normalizer (N : Set G) := fun H => by
    rw [Subgroup.normalizer_eq_top_iff.2 inferInstance]; exact le_top
  -- it suffices to choose the level and the subgroup of `p`
  suffices hR : ∃ (l : ℕ) (R : Subgroup G), R ≠ ⊥ ∧ R ≤ N ∧
      (∀ r ∈ X, lev r ≤ l → P r ≤ Subgroup.normalizer (R : Set G)) ∧
      (∀ r ∈ X, l ≤ lev r → R ≤ Subgroup.normalizer (P r : Set G)) ∧
      (0 < l → ∃ q ∈ X, lev q + 1 = l ∧ ⁅R, P q⁆ = R) by
    obtain ⟨l, R, hR, hRN, h₁, h₂, h₃⟩ := hR
    have hne : ∀ r ∈ X, r ≠ p := fun r hr h => hpX (h ▸ hr)
    obtain ⟨lev', hl₀, hl⟩ : ∃ lev' : ℕ → ℕ, lev' p = l ∧ ∀ r ∈ X, lev' r = lev r :=
      ⟨Function.update lev p l, by simp, fun r hr => Function.update_of_ne (hne r hr) _ _⟩
    obtain ⟨P', hP₀, hP⟩ : ∃ P' : ℕ → Subgroup G, P' p = R ∧ ∀ r ∈ X, P' r = P r :=
      ⟨Function.update P p R, by simp, fun r hr => Function.update_of_ne (hne r hr) _ _⟩
    refine ⟨lev', P',
      { prime := (forall_mem_insert _ _ _).2 ⟨hp, h.prime⟩
        ne_bot := (forall_mem_insert _ _ _).2 ⟨hP₀ ▸ hR, fun r hr => hP r hr ▸ h.ne_bot r hr⟩
        comm := (forall_mem_insert _ _ _).2
          ⟨hP₀ ▸ isMulCommutative_anti hRN, fun r hr => hP r hr ▸ h.comm r hr⟩
        pow_eq_one := (forall_mem_insert _ _ _).2
          ⟨hP₀ ▸ fun x hx => hNp x (hRN hx), fun r hr => hP r hr ▸ h.pow_eq_one r hr⟩
        le_normalizer := (forall_mem_insert _ _ _).2
          ⟨(forall_mem_insert _ _ _).2 ⟨fun _ => Subgroup.le_normalizer, fun s hs => ?_⟩,
            fun r hr => (forall_mem_insert _ _ _).2 ⟨?_, fun s hs => ?_⟩⟩
        exists_parent := (forall_mem_insert _ _ _).2 ⟨fun hl' => ?_, fun r hr hr0 => ?_⟩ }⟩
    · rw [hl₀, hP₀, hl s hs, hP s hs]; exact h₁ s hs
    · rw [hl₀, hP₀, hl r hr, hP r hr]; exact h₂ r hr
    · rw [hl r hr, hP r hr, hl s hs, hP s hs]; exact h.le_normalizer r hr s hs
    · obtain ⟨q, hq, h₄⟩ := h₃ (hl₀ ▸ hl')
      exact ⟨q, mem_insert_of_mem hq, by rwa [hl₀, hP₀, hl q hq, hP q hq]⟩
    · obtain ⟨q, hq, h₄⟩ := h.exists_parent r hr (hl r hr ▸ hr0)
      exact ⟨q, mem_insert_of_mem hq, by rwa [hl r hr, hP r hr, hl q hq, hP q hq]⟩
  -- the primes whose subgroups do not centralize `N`
  let C := X.filter fun q => ¬ N ≤ Subgroup.centralizer (P q : Set G)
  have hcent : ∀ r ∈ X, r ∉ C → N ≤ Subgroup.centralizer (P r : Set G) := fun r hr hrC => by
    by_contra h
    exact hrC (mem_filter.2 ⟨hr, h⟩)
  rcases C.eq_empty_or_nonempty with hC | hC
  · exact ⟨0, N, hN, le_rfl, fun r _ _ => hNle _, fun r hr _ => (hcent r hr (by simp [hC])).trans
      (Subgroup.centralizer_le_normalizer _), fun h => absurd h (lt_irrefl 0)⟩
  · obtain ⟨q, hq, hmax⟩ := C.exists_max_image lev hC
    obtain ⟨hqX, hqN⟩ := mem_filter.1 hq
    have hRN : ⁅N, P q⁆ ≤ N := Subgroup.commutator_le_left N _
    refine ⟨lev q + 1, ⁅N, P q⁆, fun h => hqN (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h),
      hRN, fun r hr _ => ?_, fun r hr hrl => ?_, fun _ => ⟨q, hqX, rfl, ?_⟩⟩
    · by_cases hrC : r ∈ C
      · exact le_normalizer_commutator (hNle _) (h.le_normalizer q hqX r hr (hmax r hrC))
      · exact (Subgroup.le_centralizer_iff.2 (hRN.trans (hcent r hr hrC))).trans
          (Subgroup.centralizer_le_normalizer _)
    · exact (hRN.trans (hcent r hr fun hrC => by have := hmax r hrC; omega)).trans
        (Subgroup.centralizer_le_normalizer _)
    · exact commutator_commutator_eq_of_coprime (hNle _) (coprime_card_of_pow_eq_one
        (h.prime q hqX) hp (fun h => hpX (h ▸ hqX)) (h.pow_eq_one q hqX) hNp)

private lemma IsLevelled.map_subtype {G : Type*} [Group G] {K : Subgroup G} {X : Finset ℕ}
    {lev : ℕ → ℕ} {P : ℕ → Subgroup K} (h : IsLevelled X lev P) :
    IsLevelled X lev fun p => (P p).map K.subtype where
  prime := h.prime
  ne_bot p hp h' := h.ne_bot p hp
    ((Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective).1 h')
  comm p hp := by have := h.comm p hp; infer_instance
  pow_eq_one p hp := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.pow_eq_one p hp x hx, map_one]
  le_normalizer p hp q hq hqp := by
    rw [Subgroup.le_normalizer_iff_commutator_le_right, ← Subgroup.map_commutator]
    exact Subgroup.map_mono
      (Subgroup.le_normalizer_iff_commutator_le_right.1 (h.le_normalizer p hp q hq hqp))
  exists_parent p hp hl := by
    obtain ⟨q, hq, hlq, hc⟩ := h.exists_parent p hp hl
    exact ⟨q, hq, hlq, by rw [← Subgroup.map_commutator, hc]⟩

/-- Every set of primes dividing the order of a finite soluble group has a levelled family. -/
private lemma exists_isLevelled (n : ℕ) : ∀ {G : Type u} [Group G] [Finite G], Nat.card G = n →
    Group.IsSolvable G → ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime ∧ p ∣ Nat.card G) →
    ∃ lev P, IsLevelled (G := G) X lev P := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn hs X hX
  rcases subsingleton_or_nontrivial G with hG | hG
  · obtain rfl : X = ∅ := eq_empty_of_forall_notMem fun p hp => by
      have h := (hX p hp).2
      rw [Nat.card_unique] at h
      exact (hX p hp).1.one_lt.ne' (Nat.dvd_one.1 h)
    exact ⟨0, fun _ => ⊥, by constructor <;> simp⟩
  -- split off a normal elementary abelian `p`-subgroup `N`
  obtain ⟨p, hp, N, _, hN, _, hNp⟩ := exists_normal_elementary hs
  obtain ⟨K, hKp, hK⟩ := exists_primeComplement _ rfl hs p hp
  have hpG : p ∣ Nat.card G := by
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hN
    have := Fact.mk hp
    rw [← orderOf_eq_prime (hNp x x.2) (by simpa using hx)]
    exact orderOf_dvd_natCard (x : G)
  obtain ⟨lev, P, h⟩ := ih (Nat.card K) (hn ▸ lt_of_le_of_ne (Subgroup.card_le_card_group K)
    fun h => hKp (h ▸ hpG)) (G := K) rfl inferInstance (X.erase p) fun q hq => by
      obtain ⟨hqp, hqX⟩ := mem_erase.1 hq
      exact ⟨(hX q hqX).1, hK q (hX q hqX).1 hqp (hX q hqX).2⟩
  by_cases hpX : p ∈ X
  · simpa only [insert_erase hpX] using
      h.map_subtype.exists_insert hp (notMem_erase p X) hN hNp
  · exact ⟨lev, _, erase_eq_of_notMem hpX ▸ h.map_subtype⟩

end Levelled

/-! ### Choosing commuting elements level by level -/

section Sweep

variable {G : Type*} [Group G]

private lemma conj_mem_centralizer {V : Subgroup G} {g z : G}
    (hg : g ∈ Subgroup.normalizer (V : Set G)) (hz : z ∈ Subgroup.centralizer (V : Set G)) :
    g * z * g⁻¹ ∈ Subgroup.centralizer (V : Set G) := by
  refine Subgroup.mem_centralizer_iff.2 fun v hv => ?_
  have h := Subgroup.mem_centralizer_iff.1 hz _ ((Subgroup.mem_normalizer_iff''.1 hg v).1 hv)
  calc v * (g * z * g⁻¹) = g * (g⁻¹ * v * g * z) * g⁻¹ := by simp [mul_assoc]
    _ = g * z * g⁻¹ * v := by rw [h]; simp [mul_assoc]

/-- Let `U` normalize commutative subgroups `V`, `A`, `B`, and let `A` and `B` normalize `V`. If
some `v ∈ V` does not commute with some `⁅a, b⁆`, where `a ∈ A` and `b ∈ B`, then `v`, `a` and `b`
can be chosen almost central for `U`. -/
private lemma exists_almostCentral_triple [Finite G] {U V A B : Subgroup G} [IsMulCommutative U]
    [IsMulCommutative V] [IsMulCommutative A] [IsMulCommutative B]
    (hUV : U ≤ Subgroup.normalizer (V : Set G)) (hUA : U ≤ Subgroup.normalizer (A : Set G))
    (hUB : U ≤ Subgroup.normalizer (B : Set G)) (hAV : A ≤ Subgroup.normalizer (V : Set G))
    (hBV : B ≤ Subgroup.normalizer (V : Set G))
    (h : ∃ v ∈ V, ∃ a ∈ A, ∃ b ∈ B, ¬ Commute v ⁅a, b⁆) :
    ∃ v ∈ V, ∃ a ∈ A, ∃ b ∈ B, ¬ Commute v ⁅a, b⁆ ∧
      ∀ p : ℕ, p.Prime → p.Coprime (Nat.card V) → p.Coprime (Nat.card A) → p.Coprime (Nat.card B) →
        AlmostCentral U p v ∧ AlmostCentral U p a ∧ AlmostCentral U p b := by
  obtain ⟨v₀, hv₀, a₀, ha₀, b₀, hb₀, h₀⟩ := h
  have hinv : ∀ {g z : G}, g ∈ Subgroup.normalizer (V : Set G) →
      z ∈ Subgroup.centralizer (V : Set G) → g⁻¹ * z * g ∈ Subgroup.centralizer (V : Set G) :=
    fun hg hz => by simpa using conj_mem_centralizer (inv_mem hg) hz
  -- the elements of `B` whose commutators with `A` centralize `V` form a proper subgroup
  let K : Subgroup G :=
    { carrier := {b | b ∈ B ∧ ∀ a ∈ A, ⁅a, b⁆ ∈ Subgroup.centralizer (V : Set G)}
      mul_mem' := fun {b c} hb hc => ⟨mul_mem hb.1 hc.1, fun a ha => by
        have h₁ := mul_mem (hb.2 a ha) (conj_mem_centralizer (hBV hb.1) (hc.2 a ha))
        rwa [← mul_assoc, ← mul_assoc, ← commutatorElement_mul_right_eq_mul_conj] at h₁⟩
      one_mem' := ⟨one_mem _, fun a _ => by rw [commutatorElement_one_right]; exact one_mem _⟩
      inv_mem' := fun {b} hb => ⟨inv_mem hb.1, fun a ha => by
        rw [commutatorElement_inv_right, ← commutatorElement_inv]
        exact hinv (hBV hb.1) (inv_mem (hb.2 a ha))⟩ }
  obtain ⟨b, hb, hbK, hbU⟩ := exists_almostCentral (V := B) (K := K) hUB fun hle =>
    h₀ (Subgroup.mem_centralizer_iff.1 ((hle hb₀).2 a₀ ha₀) v₀ hv₀)
  obtain ⟨a₁, ha₁, hab⟩ : ∃ a ∈ A, ⁅a, b⁆ ∉ Subgroup.centralizer (V : Set G) := by
    by_contra! hcon
    exact hbK ⟨hb, hcon⟩
  -- so do the elements of `A` whose commutator with `b` centralizes `V`
  let L : Subgroup G :=
    { carrier := {a | a ∈ A ∧ ⁅a, b⁆ ∈ Subgroup.centralizer (V : Set G)}
      mul_mem' := fun {a c} ha hc => ⟨mul_mem ha.1 hc.1, by
        rw [commutatorElement_mul_left_eq_conj_mul]
        exact mul_mem (conj_mem_centralizer (hAV ha.1) hc.2) ha.2⟩
      one_mem' := ⟨one_mem _, by rw [commutatorElement_one_left]; exact one_mem _⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        rw [commutatorElement_inv_left, ← commutatorElement_inv]
        exact hinv (hAV ha.1) (inv_mem ha.2)⟩ }
  obtain ⟨a, ha, haL, haU⟩ := exists_almostCentral (V := A) (K := L) hUA fun hle => hab (hle ha₁).2
  -- and the elements of `V` that commute with `⁅a, b⁆`
  obtain ⟨v, hv, hvK, hvU⟩ := exists_almostCentral (K := Subgroup.centralizer {⁅a, b⁆}) hUV
    fun hle => haL ⟨ha, Subgroup.mem_centralizer_iff.2 fun v hv =>
      Subgroup.mem_centralizer_singleton_iff.1 (hle hv)⟩
  exact ⟨v, hv, a, ha, b, hb, fun h => hvK (Subgroup.mem_centralizer_singleton_iff.2 h),
    fun p hp h₁ h₂ h₃ => ⟨hvU p hp h₁, haU p hp h₂, hbU p hp h₃⟩⟩

/-- A large subgroup of exponent `p` contains a nontrivial element that commutes with all members
of a small set of almost central elements. -/
private lemma exists_ne_one_commute [Finite G] {U S : Subgroup G} {p : ℕ} (hSU : S ≤ U)
    (hS : ∀ x ∈ S, x ^ p = 1) (W : Finset G) (hW : ∀ v ∈ W, AlmostCentral U p v)
    (hcard : p ^ W.card < Nat.card S) : ∃ x ∈ S, x ≠ 1 ∧ ∀ v ∈ W, Commute x v := by
  classical
  have key : Nat.card S ≤
      p ^ W.card * Nat.card (S ⊓ Subgroup.centralizer (W : Set G) : Subgroup G) := by
    clear hcard
    induction W using Finset.induction_on with
    | empty =>
      rw [show Subgroup.centralizer ((∅ : Finset G) : Set G) = ⊤ by
        ext x; simp [Subgroup.mem_centralizer_iff]]
      simp
    | insert v W hvW ih =>
      have h : S ⊓ Subgroup.centralizer (W : Set G) ⊓ Subgroup.centralizer {v} =
          S ⊓ Subgroup.centralizer ((insert v W : Finset G) : Set G) := by
        ext x
        simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, coe_insert,
          Set.mem_insert_iff, Set.mem_singleton_iff, mem_coe, forall_eq_or_imp, forall_eq]
        tauto
      rw [card_insert_of_notMem hvW, pow_succ, mul_assoc, ← h]
      exact (ih fun w hw => hW w (mem_insert_of_mem hw)).trans (Nat.mul_le_mul_left _
        (hW v (mem_insert_self v W) _ (inf_le_left.trans hSU) fun x hx => hS x hx.1))
  have := Finite.one_lt_card_iff_nontrivial.1 (lt_of_not_ge fun h =>
    absurd (key.trans ((Nat.mul_le_mul_left _ h).trans_eq (mul_one _))) (not_le.2 hcard))
  obtain ⟨x, hx⟩ := exists_ne (1 : (S ⊓ Subgroup.centralizer (W : Set G) : Subgroup G))
  exact ⟨x, x.2.1, fun h => hx (Subtype.ext h), fun v hv =>
    (Subgroup.mem_centralizer_iff.1 x.2.2 v hv).symm⟩

variable {X : Finset ℕ} {lev : ℕ → ℕ} {P : ℕ → Subgroup G}

private lemma IsLevelled.commute [Finite G] (h : IsLevelled X lev P) {p q : ℕ} (hp : p ∈ X)
    (hq : q ∈ X) (hpq : lev p = lev q) {x y : G} (hx : x ∈ P p) (hy : y ∈ P q) : Commute x y := by
  by_cases hne : p = q
  · subst hne
    have := h.comm p hp
    exact setLike_mul_comm hx hy
  have hxy : ⁅x, y⁆ ∈ P p ⊓ P q :=
    ⟨Subgroup.le_normalizer_iff_commutator_le_left.1 (h.le_normalizer p hp q hq hpq.ge)
      (Subgroup.commutator_mem_commutator hx hy),
      Subgroup.le_normalizer_iff_commutator_le_right.1 (h.le_normalizer q hq p hp hpq.le)
        (Subgroup.commutator_mem_commutator hx hy)⟩
  rw [(Subgroup.disjoint_of_coprime_natCard (coprime_card_of_pow_eq_one (h.prime p hp)
    (h.prime q hq) (Ne.symm hne) (h.pow_eq_one p hp) (h.pow_eq_one q hq))).eq_bot,
    Subgroup.mem_bot] at hxy
  exact commutatorElement_eq_one_iff_commute.1 hxy

/-- There are a prime `a` one level below `q`, a prime `b` one level below `a` and elements `v`,
`u`, `w` of `C` in the subgroups of `q`, `a`, `b` such that `v` does not commute with `⁅u, w⁆`. -/
private def HasTriple (X : Finset ℕ) (lev : ℕ → ℕ) (P : ℕ → Subgroup G) (C : Subgroup G) (q : ℕ) :
    Prop :=
  ∃ a ∈ X, ∃ b ∈ X, lev a + 1 = lev q ∧ lev b + 1 = lev a ∧
    ∃ v ∈ P q ⊓ C, ∃ u ∈ P a ⊓ C, ∃ w ∈ P b ⊓ C, ¬ Commute v ⁅u, w⁆

private lemma IsLevelled.hasTriple_top (h : IsLevelled X lev P) {q : ℕ} (hq : q ∈ X)
    (hl : 2 ≤ lev q) : HasTriple X lev P ⊤ q := by
  obtain ⟨a, ha, hla, hca⟩ := h.exists_parent q hq (by omega)
  obtain ⟨b, hb, hlb, hcb⟩ := h.exists_parent a ha (by omega)
  refine ⟨a, ha, b, hb, hla, hlb, ?_⟩
  by_contra! hcon
  simp only [inf_top_eq] at hcon
  refine h.ne_bot q hq ?_
  rw [← hca, Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.le_centralizer_iff, ← hcb]
  exact Subgroup.commutator_le.2 fun u hu w hw => Subgroup.mem_centralizer_iff.2 fun v hv =>
    (hcon v hv u hu w hw).eq

/-- One step of the sweep: choose nontrivial elements of `C` in the subgroups of level `m` that
keep the triples of all later primes. -/
private lemma IsLevelled.exists_next [Finite G] (h : IsLevelled X lev P)
    (hX : ∀ p ∈ X, 3 * X.card < p) {S : Finset ℕ} (hSX : S ⊆ X) {m : ℕ}
    (hS : ∀ p ∈ S, ∀ q ∈ S, lev p = m → m < lev q → m + 3 ≤ lev q) {C : Subgroup G}
    (hC : ∀ q ∈ S, m ≤ lev q → HasTriple X lev P C q) :
    ∃ y : ℕ → G, (∀ p ∈ S, lev p = m → y p ∈ P p ⊓ C ∧ y p ≠ 1) ∧ ∀ q ∈ S, m < lev q →
      HasTriple X lev P (C ⊓ Subgroup.centralizer {g | ∃ p ∈ S, lev p = m ∧ y p = g}) q := by
  classical
  have hcomm : ∀ r ∈ X, IsMulCommutative (P r ⊓ C : Subgroup G) := fun r hr => by
    have := h.comm r hr; infer_instance
  have hpow : ∀ r ∈ X, ∀ x ∈ P r ⊓ C, x ^ r = 1 := fun r hr x hx => h.pow_eq_one r hr x hx.1
  have hnorm : ∀ r ∈ X, ∀ s ∈ X, lev s ≤ lev r →
      P s ⊓ C ≤ Subgroup.normalizer ((P r ⊓ C : Subgroup G) : Set G) := fun r hr s hs hl g hg =>
    Subgroup.inf_normalizer_le_normalizer_inf
      ⟨h.le_normalizer r hr s hs hl hg.1, Subgroup.le_normalizer hg.2⟩
  have hcop : ∀ r ∈ X, ∀ p ∈ X, p ≠ r → p.Coprime (Nat.card (P r ⊓ C : Subgroup G)) :=
    fun r hr p hp hpr => (h.prime p hp).coprime_iff_not_dvd.2
      (not_dvd_card_of_pow_eq_one (h.prime r hr) (h.prime p hp) hpr (hpow r hr))
  -- the group `U` generated by the subgroups of level `m`
  let U : Subgroup G := Subgroup.closure {g | ∃ p ∈ S, lev p = m ∧ g ∈ P p ⊓ C}
  have hU : IsMulCommutative U := Subgroup.isMulCommutative_closure <| by
    rintro x ⟨p, hp, hlp, hx⟩ y ⟨q, hq, hlq, hy⟩ -
    exact h.commute (hSX hp) (hSX hq) (hlp.trans hlq.symm) hx.1 hy.1
  have hUnorm : ∀ r ∈ X, (∀ p ∈ S, lev p = m → m ≤ lev r) →
      U ≤ Subgroup.normalizer ((P r ⊓ C : Subgroup G) : Set G) := by
    intro r hr hmr
    refine (Subgroup.closure_le _).2 ?_
    rintro g ⟨p, hp, hlp, hg⟩
    exact hnorm r hr p (hSX hp) (hlp.le.trans (hmr p hp hlp)) hg
  -- triples of almost central elements for the later primes
  have htriple : ∀ q ∈ S, m < lev q → ∃ (a b : ℕ) (v u w : G), a ∈ X ∧ b ∈ X ∧
      lev a + 1 = lev q ∧ lev b + 1 = lev a ∧ v ∈ P q ⊓ C ∧ u ∈ P a ⊓ C ∧ w ∈ P b ⊓ C ∧
      ¬ Commute v ⁅u, w⁆ ∧ ∀ p ∈ S, lev p = m →
        AlmostCentral U p v ∧ AlmostCentral U p u ∧ AlmostCentral U p w := by
    intro q hq hmq
    obtain ⟨a, ha, b, hb, hla, hlb, htr⟩ := hC q hq hmq.le
    have hqX := hSX hq
    have := hcomm q hqX
    have := hcomm a ha
    have := hcomm b hb
    have hgap : ∀ p ∈ S, lev p = m → m < lev b := fun p hp hlp => by
      have := hS p hp q hq hlp hmq; omega
    obtain ⟨v, hv, u, hu, w, hw, hne, hUvuw⟩ := exists_almostCentral_triple
      (hUnorm q hqX fun p hp hlp => by omega)
      (hUnorm a ha fun p hp hlp => by have := hgap p hp hlp; omega)
      (hUnorm b hb fun p hp hlp => (hgap p hp hlp).le)
      (hnorm q hqX a ha (by omega)) (hnorm q hqX b hb (by omega)) htr
    refine ⟨a, b, v, u, w, ha, hb, hla, hlb, hv, hu, hw, hne, fun p hp hlp => ?_⟩
    have hlb' := hgap p hp hlp
    refine hUvuw p (h.prime p (hSX hp)) (hcop q hqX p (hSX hp) ?_) (hcop a ha p (hSX hp) ?_)
      (hcop b hb p (hSX hp) ?_) <;> rintro rfl <;> omega
  choose! a b v u w ha hb hla hlb hv hu hw hne hUvuw using htriple
  let W : Finset G := (S.filter fun q => m < lev q).biUnion fun q => {v q, u q, w q}
  have hW : W.card ≤ 3 * X.card := by
    have h₁ : W.card ≤ (S.filter fun q => m < lev q).card * 3 :=
      card_biUnion_le_card_mul _ _ 3 fun q _ => card_le_three
    have h₂ := card_le_card ((filter_subset (fun q => m < lev q) S).trans hSX)
    omega
  -- the new elements commute with all these triples
  have hnew : ∀ p ∈ S, lev p = m → ∃ y ∈ P p ⊓ C, y ≠ 1 ∧ ∀ z ∈ W, Commute y z := by
    intro p hp hlp
    have hpX := hSX hp
    obtain ⟨a, ha, b, hb, hla, hlb, v, hv, u, hu, w, hw, hne⟩ := hC p hp hlp.ge
    have := hcomm p hpX
    have := hcomm a ha
    have hbig : p ^ b ≤ Nat.card (P p ⊓ C : Subgroup G) := pow_le_card_of_commutator
      (h.prime p hpX) (hpow p hpX) (not_dvd_card_of_pow_eq_one (h.prime a ha) (h.prime p hpX)
        (by rintro rfl; omega) (hpow a ha)) (hnorm p hpX a ha (by omega)) (h.prime b hb)
      (hpow b hb w hw) (hnorm p hpX b hb (by omega) hw)
      (fun x hx => (Subgroup.mem_normalizer_iff.1 (hnorm a ha b hb (by omega) hw) x).1 hx) hu hv
      fun h => hne h.symm
    refine exists_ne_one_commute (U := U) (fun g hg => Subgroup.subset_closure ⟨p, hp, hlp, hg⟩)
      (hpow p hpX) W (fun z hz => ?_)
      ((Nat.pow_lt_pow_right (h.prime p hpX).one_lt (hW.trans_lt (hX b hb))).trans_le hbig)
    obtain ⟨q, hq, hzq⟩ := mem_biUnion.1 hz
    have h₃ := hUvuw q (mem_filter.1 hq).1 (mem_filter.1 hq).2 p hp hlp
    simp only [mem_insert, mem_singleton] at hzq
    rcases hzq with rfl | rfl | rfl
    exacts [h₃.1, h₃.2.1, h₃.2.2]
  choose! y hy hy1 hyW using hnew
  refine ⟨y, fun p hp hlp => ⟨hy p hp hlp, hy1 p hp hlp⟩, fun q hq hmq =>
    ⟨a q, ha q hq hmq, b q, hb q hq hmq, hla q hq hmq, hlb q hq hmq, ?_⟩⟩
  have hmem : ∀ z ∈ C, z ∈ ({v q, u q, w q} : Finset G) →
      z ∈ C ⊓ Subgroup.centralizer {g | ∃ p ∈ S, lev p = m ∧ y p = g} := fun z hzC hz =>
    ⟨hzC, Subgroup.mem_centralizer_iff.2 fun _ ⟨p, hp, hlp, hg⟩ => hg ▸ hyW p hp hlp z
      (mem_biUnion.2 ⟨q, mem_filter.2 ⟨hq, hmq⟩, hz⟩)⟩
  exact ⟨v q, ⟨(hv q hq hmq).1, hmem _ (hv q hq hmq).2 (by simp)⟩,
    u q, ⟨(hu q hq hmq).1, hmem _ (hu q hq hmq).2 (by simp)⟩,
    w q, ⟨(hw q hq hmq).1, hmem _ (hw q hq hmq).2 (by simp)⟩, hne q hq hmq⟩

/-- If all primes of `X` are larger than `3 |X|`, then for a set `S` of primes of level at least
`2`, any two of whose levels are equal or differ by at least `3`, there are pairwise commuting
nontrivial elements of the subgroups `P p` with `p ∈ S` and `lev p < m`. -/
private lemma IsLevelled.exists_commuting [Finite G] (h : IsLevelled X lev P)
    (hX : ∀ p ∈ X, 3 * X.card < p) {S : Finset ℕ} (hSX : S ⊆ X) (hS₂ : ∀ p ∈ S, 2 ≤ lev p)
    (hS₃ : ∀ p ∈ S, ∀ q ∈ S, lev p < lev q → lev p + 3 ≤ lev q) (m : ℕ) :
    ∃ x : ℕ → G, (∀ p ∈ S, lev p < m → x p ∈ P p ∧ x p ≠ 1) ∧
      (∀ p ∈ S, ∀ q ∈ S, lev p < m → lev q < m → Commute (x p) (x q)) ∧
      ∀ q ∈ S, m ≤ lev q →
        HasTriple X lev P (Subgroup.centralizer {g | ∃ p ∈ S, lev p < m ∧ x p = g}) q := by
  classical
  induction m with
  | zero =>
    refine ⟨1, by simp, by simp, fun q hq _ => ?_⟩
    have : Subgroup.centralizer {g : G | ∃ p ∈ S, lev p < 0 ∧ (1 : ℕ → G) p = g} = ⊤ := by
      ext x; simp [Subgroup.mem_centralizer_iff]
    rw [this]
    exact h.hasTriple_top (hSX hq) (hS₂ q hq)
  | succ m ih =>
    obtain ⟨x, hx₁, hx₂, hx₃⟩ := ih
    obtain ⟨y, hy₁, hy₂⟩ := h.exists_next hX hSX
      (fun p hp q hq hlp hlq => hlp ▸ hS₃ p hp q hq (hlp.trans_lt hlq)) hx₃
    have hlt : ∀ p, lev p < m + 1 → lev p < m ∨ lev p = m := fun p h => by omega
    have hold : ∀ p, lev p < m → (if lev p < m then x p else y p) = x p := fun p h =>
      ite_eq_left h
    have hnew : ∀ p, lev p = m → (if lev p < m then x p else y p) = y p := fun p h =>
      ite_eq_right h.not_lt
    have hxy : ∀ p ∈ S, ∀ q ∈ S, lev p < m → lev q = m → Commute (x p) (y q) :=
      fun p hp q hq hlp hlq => Subgroup.mem_centralizer_iff.1 (hy₁ q hq hlq).1.2 _ ⟨p, hp, hlp, rfl⟩
    refine ⟨fun p => if lev p < m then x p else y p, fun p hp hlp => ?_,
      fun p hp q hq hlp hlq => ?_, fun q hq hlq => ?_⟩
    · rcases hlt p hlp with hlp | hlp
      · simpa only [hold p hlp] using hx₁ p hp hlp
      · simpa only [hnew p hlp] using ⟨(hy₁ p hp hlp).1.1, (hy₁ p hp hlp).2⟩
    · rcases hlt p hlp with hlp | hlp <;> rcases hlt q hlq with hlq | hlq
      · simpa only [hold p hlp, hold q hlq] using hx₂ p hp q hq hlp hlq
      · simpa only [hold p hlp, hnew q hlq] using hxy p hp q hq hlp hlq
      · simpa only [hnew p hlp, hold q hlq] using (hxy q hq p hp hlq hlp).symm
      · simpa only [hnew p hlp, hnew q hlq] using h.commute (hSX hp) (hSX hq) (hlp.trans hlq.symm)
          (hy₁ p hp hlp).1.1 (hy₁ q hq hlq).1.1
    · obtain ⟨a, ha, b, hb, hla, hlb, v, hv, u, hu, w, hw, hne⟩ := hy₂ q hq hlq
      have hle : Subgroup.centralizer {g | ∃ p ∈ S, lev p < m ∧ x p = g} ⊓
          Subgroup.centralizer {g | ∃ p ∈ S, lev p = m ∧ y p = g} ≤ Subgroup.centralizer
            {g | ∃ p ∈ S, lev p < m + 1 ∧ (if lev p < m then x p else y p) = g} := by
        refine fun z hz => Subgroup.mem_centralizer_iff.2 ?_
        rintro _ ⟨p, hp, hlp, rfl⟩
        rcases hlt p hlp with hlp | hlp
        · rw [hold p hlp]; exact Subgroup.mem_centralizer_iff.1 hz.1 _ ⟨p, hp, hlp, rfl⟩
        · rw [hnew p hlp]; exact Subgroup.mem_centralizer_iff.1 hz.2 _ ⟨p, hp, hlp, rfl⟩
      exact ⟨a, ha, b, hb, hla, hlb, v, ⟨hv.1, hle hv.2⟩, u, ⟨hu.1, hle hu.2⟩, w, ⟨hw.1, hle hw.2⟩,
        hne⟩

end Sweep

/-! ### Counting the primes -/

section Count

variable {G : Type*} [Group G]

/-- Pairwise commuting elements of distinct prime orders have a product whose order is the product
of these primes. -/
private lemma exists_orderOf_eq_prod {x : ℕ → G} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hx : ∀ p ∈ S, orderOf (x p) = p) (hc : ∀ p ∈ S, ∀ q ∈ S, Commute (x p) (x q)) :
    ∃ g : G, orderOf g = ∏ p ∈ S, p ∧ ∀ y, (∀ p ∈ S, Commute (x p) y) → Commute g y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun y _ => Commute.one_left y⟩
  | insert p S hpS ih =>
    simp only [forall_mem_insert] at hS hx hc
    obtain ⟨g, hg, hgc⟩ := ih hS.2 hx.2 fun q hq r hr => (hc.2 q hq).2 r hr
    have hpg : Commute (x p) g := (hgc _ fun q hq => (hc.2 q hq).1).symm
    have hcop : (orderOf (x p)).Coprime (orderOf g) := by
      rw [hx.1, hg]
      exact Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hS.1 (hS.2 q hq)).2
        fun h => hpS (h ▸ hq)
    refine ⟨x p * g, ?_, fun y hy => ?_⟩
    · rw [hpg.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx.1, hg, prod_insert hpS]
    · simp only [forall_mem_insert] at hy
      exact hy.1.mul_left (hgc y hy.2)

variable {X : Finset ℕ} {lev : ℕ → ℕ} {P : ℕ → Subgroup G}

private lemma IsLevelled.card_le_of_commute (h : IsLevelled X lev P) {S : Finset ℕ} (hSX : S ⊆ X)
    {x : ℕ → G} (hx : ∀ p ∈ S, x p ∈ P p ∧ x p ≠ 1)
    (hc : ∀ p ∈ S, ∀ q ∈ S, Commute (x p) (x q)) {m : ℕ}
    (hm : ∀ g : G, (orderOf g).primeFactors.card ≤ m) : S.card ≤ m := by
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => h.prime p (hSX hp)
  obtain ⟨g, hg, -⟩ := exists_orderOf_eq_prod S hprime (fun p hp => by
    have := Fact.mk (hprime p hp)
    exact orderOf_eq_prime (h.pow_eq_one p (hSX hp) _ (hx p hp).1) (hx p hp).2) hc
  simpa [hg, Nat.primeFactors_prod hprime] using hm g

/-- If all primes of a levelled family `X` are larger than `3 |X|`, then `|X|` is at most `5` times
the largest number of primes dividing the order of an element. -/
private lemma IsLevelled.card_le [Finite G] (h : IsLevelled X lev P) (hX : ∀ p ∈ X, 3 * X.card < p)
    {m : ℕ} (hm : ∀ g : G, (orderOf g).primeFactors.card ≤ m) : X.card ≤ 5 * m := by
  classical
  -- the levels `0` and `1` form two classes, the later levels three classes modulo `3`
  let c : ℕ → ℕ := fun p => if lev p < 2 then lev p else 2 + lev p % 3
  have hc : ∀ p, lev p < 2 ∧ c p = lev p ∨ 2 ≤ lev p ∧ c p = 2 + lev p % 3 := fun p => by
    by_cases hp : lev p < 2
    · exact Or.inl ⟨hp, ite_eq_left hp⟩
    · exact Or.inr ⟨not_lt.1 hp, ite_eq_right hp⟩
  have hclass : ∀ i, (X.filter fun p => c p = i).card ≤ m := by
    intro i
    have hSX : (X.filter fun p => c p = i) ⊆ X := filter_subset _ _
    have hci : ∀ p ∈ X.filter fun p => c p = i, c p = i := fun p hp => (mem_filter.1 hp).2
    by_cases hi : i < 2
    · have hex : ∀ p ∈ X, ∃ y ∈ P p, y ≠ 1 := fun p hp =>
        (Subgroup.ne_bot_iff_exists_ne_one.1 (h.ne_bot p hp)).elim fun y hy =>
          ⟨y, y.2, by simpa using hy⟩
      choose! x hx hx1 using hex
      refine h.card_le_of_commute hSX (fun p hp => ⟨hx p (hSX hp), hx1 p (hSX hp)⟩)
        (fun p hp q hq => h.commute (hSX hp) (hSX hq) ?_ (hx p (hSX hp)) (hx q (hSX hq))) hm
      have := hc p; have := hc q; have := hci p hp; have := hci q hq
      omega
    · obtain ⟨x, hx₁, hx₂, -⟩ := h.exists_commuting hX hSX
        (fun p hp => by have := hc p; have := hci p hp; omega)
        (fun p hp q hq hpq => by
          have := hc p; have := hc q; have := hci p hp; have := hci q hq
          omega) (X.sup lev + 1)
      have hlt : ∀ p ∈ X.filter fun p => c p = i, lev p < X.sup lev + 1 := fun p hp =>
        Nat.lt_succ_of_le (le_sup (f := lev) (hSX hp))
      exact h.card_le_of_commute hSX (fun p hp => hx₁ p hp (hlt p hp))
        (fun p hp q hq => hx₂ p hp q hq (hlt p hp) (hlt q hq)) hm
  have himage : (X.image c).card ≤ 5 := by
    refine (card_le_card (t := range 5) fun i hi => ?_).trans_eq (card_range 5)
    obtain ⟨p, -, rfl⟩ := mem_image.1 hi
    have := hc p
    exact mem_range.2 (by omega)
  calc X.card ≤ m * (X.image c).card := card_le_mul_card_image X m fun i _ => hclass i
    _ ≤ 5 * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ himage

private lemma card_primesBelow_le (n : ℕ) : (3 * n + 1).primesBelow.card ≤ 39 + 8 * (n / 10) := by
  rw [Nat.primesBelow_card_eq_primeCounting']
  have h₁ : Nat.primeCounting' (3 * n + 1) ≤ Nat.primeCounting' (31 + 3 * n) :=
    Nat.monotone_primeCounting' (by omega)
  have h₂ := Nat.primeCounting'_add_le (a := 30) (k := 31) (by norm_num) (by norm_num) (3 * n)
  have h₃ : Nat.primeCounting' 31 ≤ 31 := Nat.count_le _
  rw [show Nat.totient 30 = 8 by decide] at h₂
  omega

/-- The linear bound with explicit constants. -/
private lemma card_primeFactors_le [Finite G] (hG : Group.IsSolvable G) {m : ℕ}
    (hm : ∀ g : G, (orderOf g).primeFactors.card ≤ m) :
    (Nat.card G).primeFactors.card ≤ 25 * m + 195 := by
  classical
  set Y := (Nat.card G).primeFactors
  obtain ⟨lev, P, h⟩ := exists_isLevelled _ rfl hG (Y.filter fun p => 3 * Y.card < p) fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_filter p hp),
      Nat.dvd_of_mem_primeFactors (mem_of_mem_filter p hp)⟩
  -- the large primes
  have h₁ := h.card_le (fun p hp => (Nat.mul_le_mul_left 3
    (card_le_card (filter_subset _ _))).trans_lt (mem_filter.1 hp).2) hm
  -- the small primes
  have h₂ : (Y.filter fun p => ¬ 3 * Y.card < p).card ≤ (3 * Y.card + 1).primesBelow.card :=
    card_le_card fun p hp => Nat.mem_primesBelow.2
      ⟨Nat.lt_succ_of_le (not_lt.1 (mem_filter.1 hp).2),
        Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1⟩
  have h₃ := card_primesBelow_le Y.card
  have h₄ := card_filter_add_card_filter_not (s := Y) (fun p => 3 * Y.card < p)
  omega

end Count

/--
**Finite soluble groups satisfy a linear prime-divisor bound.** There are natural numbers $a$ and
$b$ such that for every finite soluble group $G$ and every natural number $m$, if the order of
every element of $G$ has at most $m$ distinct prime divisors, then $|G|$ has at most $am + b$
distinct prime divisors. That is, Kourovka Problem 14.66 has a positive answer.

Resolved true: the Kourovka Archive records a positive answer to 14.66 and credits it to Keller.

Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.66 (A. Moretó) (not read;
unverified); resolution: T. M. Keller, J. Algebra 178 (1995), no. 2, 643-652 (not read; unverified).
-/
public theorem solublePrimeCountLinearInElementPrimeCount_holds :
    solublePrimeCountLinearInElementPrimeCount :=
  ⟨25, 195, fun _ _ _ hG _ hm => card_primeFactors_le hG hm⟩

end MathlibExt.GroupTheory.SolublePrimeDivisorsLinearBoundKourovka14Problem66Wanted
