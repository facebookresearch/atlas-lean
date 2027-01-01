/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Data.Nat.Bitwise
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A primitive group with two points that no derangement maps to each other

There are a finite primitive permutation group and two distinct points `α`, `β` such that every
element of the group mapping `α` to `β` fixes a point.

## The construction

Let `V` be `Fin (2 ^ 24)`, whose elements represent bit-vectors of length 24 with bitwise xor as
addition. The packed table `tab.T` defines a bilinear product `mu` on `V`, and `tab.Om` / `tab.Q`
define a linear map `om` and binary quadratic form `qf`. (As unverified construction background,
the tables were generated to model a twisted product `x * y = σ(x̄) σ²(ȳ)` on split octonions
over `𝔽₈`, with `om` as multiplication by a generator of `𝔽₈`; Lean verifies only the algebraic
properties of the packed tables needed for the proof, not that identification.) `Aut` is the
group of permutations of `V` which
preserve xor, `om`, `mu` and the quadratic form `qf`. It contains an element `p` with
`p ^ 13 = 1`, an element `c` of order 4 with `c p c⁻¹ = p ^ 5` and an element `x` with
`x c x⁻¹ = c⁻¹`. The primitive group is `G = ⟨p, c, x⟩`, acting on the cosets of `H = ⟨p, c⟩`, and
the two points are the cosets of `1` and of `x`. (The algebra is meant as a model of the Steinberg
triality group `³D₄(2)`; that identification, and the orders of the groups, are neither used nor
proved here.)

## The proof

* Every element of `x H` is conjugate in `G` to an element of `H`, so it fixes a coset. The
  conjugating elements are given as words in `p` and `x` (`exists_conj`).
* `H` is maximal in `G` (`eq_or_eq`). Let `H ≤ K ≤ G`. If some element of `K` outside `⟨c⟩`
  normalizes `⟨c⟩`, then `x ∈ K`: a finite search lists the elements of `Aut` commuting with `c`,
  and for each one outside `⟨c⟩`, `x` is given as a word (`commute_C`). Otherwise `⟨c⟩` is a
  Sylow 2-subgroup
  of `K` and Burnside's transfer theorem gives a normal complement `M`. No nontrivial element of
  odd order in `Aut` is inverted by `c` (`eq_one_of_inverted`), so `c ^ 2` acts on `M` without
  nontrivial fixed points and `M` is commutative. As `p ∈ M` and the centralizer of `p` in `Aut` is
  `⟨p⟩` (`mem_zpowers_P`), `M = ⟨p⟩` and `K = H` (`closure_pair_eq_top`).

The finite checks are evaluated by the kernel on natural numbers, with a binary matrix packed into
a single number.
-/

namespace MathlibExt.GroupTheory.PrimitiveDerangementMappingPointKourovka8Problem75Wanted

@[expose] public section

/-- Kourovka 8.75 (J. G. Thompson): for every finite primitive permutation group `G ≤ Sym(Ω)` and
distinct points `α, β ∈ Ω` there is `g ∈ G` with `g • α = β` that fixes no point of `Ω`. -/
def primitiveDerangementMapsPoint : Prop :=
  ∀ (Ω : Type) [Finite Ω] (G : Subgroup (Equiv.Perm Ω)), MulAction.IsPreprimitive G Ω →
    ∀ α β : Ω, α ≠ β → ∃ g : G, g • α = β ∧ ∀ ω : Ω, g • ω ≠ ω

end

open Subgroup

/-! ### A group-theoretic criterion -/

private lemma eq_one_of_odd_of_dvd_four {K : Type*} [Group K] {y : K}
    (h : Odd (orderOf y)) (h4 : y ^ 4 = 1) : y = 1 := by
  have h1 := orderOf_dvd_of_pow_eq_one h4
  have h2 : Nat.Coprime (orderOf y) 4 := by
    have : Nat.Coprime (orderOf y) 2 := Nat.Coprime.symm (Nat.coprime_two_left.mpr h)
    exact Nat.Coprime.pow_right 2 this
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd h2 h1)

/-- A finite group containing an element `c` of order 4 and an element `p` of odd order is generated
by them if `⟨c⟩` is its own normalizer, no nontrivial element of odd order is inverted by `c`, and
the elements of odd order commuting with `p` are powers of `p`. -/
private lemma closure_pair_eq_top {K : Type*} [Group K] [Finite K] (c p : K)
    (hc : orderOf c = 4) (hp : Odd (orderOf p))
    (h1 : ∀ y : K, (y * c * y⁻¹ = c ∨ y * c * y⁻¹ = c⁻¹) → y ∈ zpowers c)
    (h2 : ∀ y : K, Odd (orderOf y) → c * y * c⁻¹ = y⁻¹ → y = 1)
    (h3 : ∀ y : K, Odd (orderOf y) → Commute y p → y ∈ zpowers p) :
    closure {p, c} = ⊤ := by
  have hc4 : c ^ 4 = 1 := hc ▸ pow_orderOf_eq_one c
  have hcard : Nat.card (zpowers c) = 4 := by rw [Nat.card_zpowers, hc]
  -- elements normalizing `⟨c⟩` lie in it
  have hN : ∀ y : K, y * c * y⁻¹ ∈ zpowers c → y ∈ zpowers c := by
    intro y hy
    apply h1
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hy
    have hk' : c ^ (k % 4) = y * c * y⁻¹ := by
      rw [← hk, ← zpow_mod_orderOf c k, hc]; rfl
    have ho : orderOf (y * c * y⁻¹) = 4 := by
      rw [← hc]
      exact (orderOf_injective (MulAut.conj y).toMonoidHom (MulAut.conj y).injective c)
    have hlt := Int.emod_lt_of_pos k (show (0 : ℤ) < 4 by norm_num)
    have hge := Int.emod_nonneg k (show (4 : ℤ) ≠ 0 by norm_num)
    generalize k % 4 = r at hk' hlt hge
    interval_cases r
    · exfalso
      rw [← hk'] at ho
      simp at ho
    · left; rw [← hk']; simp
    · exfalso
      have h5 : (y * c * y⁻¹) ^ 2 = 1 := by
        rw [← hk', ← zpow_natCast, ← zpow_mul]
        exact_mod_cast hc4
      have := orderOf_dvd_of_pow_eq_one h5
      rw [ho] at this
      norm_num at this
    · right
      rw [← hk', eq_inv_iff_mul_eq_one]
      calc c ^ (3 : ℤ) * c = c ^ 4 := by
            rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_succ]
        _ = 1 := hc4
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC : IsPGroup 2 (zpowers c) := IsPGroup.of_card (n := 2) (by rw [hcard]; norm_num)
  obtain ⟨S, hS⟩ := hC.exists_le_sylow
  have hSC : (S : Subgroup K) = zpowers c := by
    refine le_antisymm ?_ hS
    by_contra hne
    have : Group.IsNilpotent (S : Subgroup K) := S.isPGroup.isNilpotent
    have hlt : (zpowers c).subgroupOf S < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      exact hne (subgroupOf_eq_top.mp h)
    have := Group.normalizerCondition_of_isNilpotent (G := (S : Subgroup K)) _ hlt
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp this.not_ge
    apply hy'
    change y ∈ (zpowers c).subgroupOf S
    rw [mem_subgroupOf]
    apply hN
    have hcS : c ∈ (S : Subgroup K) := hS (mem_zpowers c)
    have h6 := (mem_normalizer_iff.mp hy ⟨c, hcS⟩).mp (by
      rw [mem_subgroupOf]; exact mem_zpowers c)
    rw [mem_subgroupOf] at h6
    simpa using h6
  have hnorm : normalizer (S : Set K) ≤ centralizer (S : Set K) := by
    intro y hy
    have h6 := (mem_normalizer_iff.mp hy c).mp (hS (mem_zpowers c))
    have h7 : y * c * y⁻¹ ∈ zpowers c := by rw [← hSC]; exact h6
    have h8 := hN y h7
    rw [mem_centralizer_iff]
    intro h hh
    have h9 : h ∈ zpowers c := by rw [← hSC]; exact hh
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp h9
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp h8
    rw [← zpow_add, ← zpow_add, add_comm]
  set M := (MonoidHom.transferSylow S hnorm).ker with hM
  have hcompl : IsComplement' M (S : Subgroup K) :=
    MonoidHom.ker_transferSylow_isComplement' S hnorm
  have hodd : Odd (Nat.card M) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact MonoidHom.not_dvd_card_ker_transferSylow S hnorm
  have hoddM : ∀ m ∈ M, Odd (orderOf m) := fun m hm =>
    Odd.of_dvd_nat hodd (by
      have := orderOf_dvd_natCard (⟨m, hm⟩ : M)
      rwa [← Subgroup.orderOf_coe] at this)
  have hMC : ∀ m ∈ M, m ∈ zpowers c → m = 1 := by
    intro m hm hmc
    have := hcompl.disjoint
    rw [disjoint_def] at this
    exact this hm (by rw [hSC]; exact hmc)
  have hMn : M.Normal := inferInstance
  have hD : ∀ m ∈ M, Commute m (c ^ 2) → m = 1 := by
    let D : Subgroup K := M ⊓ centralizer {c ^ 2}
    have hDc : ∀ m ∈ D, c * m * c⁻¹ ∈ D := by
      intro m hm
      refine ⟨hMn.conj_mem m hm.1 c, ?_⟩
      have h7 : m * c ^ 2 = c ^ 2 * m := (mem_centralizer_singleton_iff.mp hm.2)
      change c * m * c⁻¹ ∈ centralizer {c ^ 2}
      rw [mem_centralizer_singleton_iff]
      calc c * m * c⁻¹ * c ^ 2 = c * (m * c ^ 2) * c⁻¹ := by group
        _ = c * (c ^ 2 * m) * c⁻¹ := by rw [h7]
        _ = c ^ 2 * (c * m * c⁻¹) := by group
    let φ : D →* D :=
      { toFun := fun m => ⟨c * m * c⁻¹, hDc m m.2⟩
        map_one' := by ext; simp
        map_mul' := by intro a b; ext; simp }
    have hφ : MonoidHom.FixedPointFree φ := by
      intro m hm
      have hm' : c * (m : K) * c⁻¹ = m := congrArg Subtype.val hm
      have : (m : K) * c * (m : K)⁻¹ = c := by
        have h8 : c * (m : K) = m * c := by rw [mul_inv_eq_iff_eq_mul] at hm'; exact hm'
        rw [← h8]; group
      exact Subtype.ext (hMC m m.2.1 (h1 _ (Or.inl this)))
    have hφ2 : Function.Involutive φ := by
      intro m
      apply Subtype.ext
      change c * (c * (m : K) * c⁻¹) * c⁻¹ = m
      have h7 : (m : K) * c ^ 2 = c ^ 2 * m := (mem_centralizer_singleton_iff.mp m.2.2)
      calc c * (c * (m : K) * c⁻¹) * c⁻¹ = (c ^ 2 * m) * (c ^ 2)⁻¹ := by
            simp only [pow_two, mul_inv_rev, mul_assoc]
        _ = m := by rw [← h7, mul_inv_cancel_right]
    intro m hm hmz
    have hmD : m ∈ D := ⟨hm, mem_centralizer_singleton_iff.mpr hmz⟩
    apply h2 m (hoddM m hm)
    exact congrArg Subtype.val (congrFun (hφ.coe_eq_inv_of_involutive hφ2) ⟨m, hmD⟩)
  let ψ : M →* M := (MulAut.conjNormal (c ^ 2)).toMonoidHom
  have hψv : ∀ m : M, ((ψ m : M) : K) = c ^ 2 * m * (c ^ 2)⁻¹ := fun m =>
    MulAut.conjNormal_apply _ _
  have hψ : MonoidHom.FixedPointFree ψ := by
    intro m hm
    have hm' : c ^ 2 * (m : K) * (c ^ 2)⁻¹ = m := by rw [← hψv, hm]
    refine Subtype.ext (hD m m.2 ?_)
    rw [mul_inv_eq_iff_eq_mul] at hm'
    exact hm'.symm
  have hψ2 : Function.Involutive ψ := by
    intro m
    apply Subtype.ext
    rw [hψv, hψv]
    calc c ^ 2 * (c ^ 2 * (m : K) * (c ^ 2)⁻¹) * (c ^ 2)⁻¹ = c ^ 4 * (m : K) * (c ^ 4)⁻¹ := by
          rw [show c ^ 4 = c ^ 2 * c ^ 2 by rw [← pow_add]]
          simp only [mul_inv_rev, mul_assoc]
      _ = (m : K) := by rw [hc4, one_mul, inv_one, mul_one]
  have hcomm : ∀ a b : M, Commute a b := hψ.commute_all_of_involutive hψ2
  have hpM : p ∈ M := by
    rw [hM, MonoidHom.mem_ker]
    set t := MonoidHom.transferSylow S hnorm p with ht
    apply eq_one_of_odd_of_dvd_four
    · exact Odd.of_dvd_nat hp (orderOf_map_dvd _ p)
    · have h9 : Nat.card (S : Subgroup K) = 4 := by rw [hSC, hcard]
      have := pow_card_eq_one' (x := t)
      rwa [h9] at this
  rw [eq_top_iff, ← hcompl.sup_eq_top, sup_le_iff]
  constructor
  · intro m hm
    have h10 : Commute m p := congrArg Subtype.val (hcomm ⟨m, hm⟩ ⟨p, hpM⟩)
    have h11 := h3 m (hoddM m hm) h10
    exact (zpowers_le.mpr (subset_closure (by simp))) h11
  · rw [hSC]
    exact zpowers_le.mpr (subset_closure (by simp))

/-! ### Binary matrices packed into natural numbers -/

/-- Pack a list of digits in base `B`, first entry least significant. -/
private def pk (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.add a (Nat.mul B (pk B l))

/-- `mv B k L n` is the xor, over the bits `i < k` set in `n`, of the `i`-th base-`B` digits of
`L`: the product of the packed binary matrix `L` with the vector `n`. -/
private def mv (B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, L, n =>
    Nat.xor (Nat.mul (Nat.mod n 2) (Nat.mod L B)) (mv B k (Nat.div L B) (Nat.div n 2))

private lemma mv_succ (B k L n : ℕ) :
    mv B (k + 1) L n = (n % 2) * (L % B) ^^^ mv B k (L / B) (n / 2) := rfl

/-- `f` commutes with bitwise xor. -/
private def XorHom (f : ℕ → ℕ) : Prop := ∀ m n, f (m ^^^ n) = f m ^^^ f n

private lemma mod_two_xor_mul (m n a : ℕ) :
    ((m ^^^ n) % 2) * a = (m % 2) * a ^^^ (n % 2) * a := by
  have h := Nat.xor_mod_two_pow (a := m) (b := n) (n := 1)
  rw [pow_one] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hm, hn]

private lemma mv_xor_right (B k L : ℕ) : XorHom (mv B k L) := by
  induction k generalizing L with
  | zero => intro m n; simp [mv]
  | succ k ih =>
    intro m n
    have h := Nat.xor_div_two_pow (a := m) (b := n) (n := 1)
    rw [pow_one] at h
    rw [mv_succ, mv_succ, mv_succ, mod_two_xor_mul, h, ih]
    ac_rfl

private lemma mv_xor_left (b k L L' n : ℕ) :
    mv (2 ^ b) k (L ^^^ L') n = mv (2 ^ b) k L n ^^^ mv (2 ^ b) k L' n := by
  induction k generalizing L L' n with
  | zero => simp [mv]
  | succ k ih =>
    rw [mv_succ, mv_succ, mv_succ, Nat.xor_mod_two_pow, Nat.xor_div_two_pow, ih]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · simp [hn]
    · simp only [hn, one_mul]
      ac_rfl

private lemma mv_lt (b k L n : ℕ) : mv (2 ^ b) k L n < 2 ^ b := by
  induction k generalizing L n with
  | zero => simp [mv]
  | succ k ih =>
    rw [mv_succ]
    refine Nat.xor_lt_two_pow ?_ (ih _ _)
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · simp [hn]
    · simpa [hn] using Nat.mod_lt _ (by positivity)

private lemma XorHom.zero {f : ℕ → ℕ} (hf : XorHom f) : f 0 = 0 := by
  have := hf 0 0
  simpa using this

private lemma split_two_pow (n k : ℕ) : n = 2 ^ k * (n / 2 ^ k) ^^^ n % 2 ^ k := by
  have hpos : 0 < 2 ^ k := by positivity
  have hlt := Nat.mod_lt n hpos
  rw [← Nat.div_add_mod (2 ^ k * (n / 2 ^ k) ^^^ n % 2 ^ k) (2 ^ k), Nat.xor_div_two_pow,
    Nat.xor_mod_two_pow, Nat.mul_div_cancel_left _ hpos, Nat.div_eq_of_lt hlt, Nat.xor_zero,
    Nat.mul_mod_right, Nat.zero_xor, Nat.mod_mod, Nat.div_add_mod]

/-- Two maps that commute with xor and agree on the powers of two below `2 ^ k` agree below
`2 ^ k`. -/
private lemma ext_of_two_pow {f g : ℕ → ℕ} (hf : XorHom f) (hg : XorHom g) (k : ℕ)
    (h : ∀ i < k, f (2 ^ i) = g (2 ^ i)) : ∀ n < 2 ^ k, f n = g n := by
  induction k with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by simpa using hn
    rw [hf.zero, hg.zero]
  | succ k ih =>
    intro n hn
    have ih' := ih fun i hi => h i (by omega)
    have hlt := Nat.mod_lt n (show 0 < 2 ^ k by positivity)
    have hd : n / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ] at hn
      omega
    have h2 : f (2 ^ k * (n / 2 ^ k)) = g (2 ^ k * (n / 2 ^ k)) := by
      interval_cases n / 2 ^ k
      · rw [mul_zero, hf.zero, hg.zero]
      · rw [mul_one]; exact h k (by omega)
    rw [split_two_pow n k, hf, hg, h2, ih' _ hlt]

private lemma ext_two {f g : ℕ → ℕ → ℕ} (hf : ∀ n, XorHom fun m => f m n)
    (hf' : ∀ m, XorHom (f m)) (hg : ∀ n, XorHom fun m => g m n) (hg' : ∀ m, XorHom (g m)) (k : ℕ)
    (h : ∀ i < k, ∀ j < k, f (2 ^ i) (2 ^ j) = g (2 ^ i) (2 ^ j)) :
    ∀ m < 2 ^ k, ∀ n < 2 ^ k, f m n = g m n := by
  intro m hm n hn
  refine ext_of_two_pow (hf n) (hg n) k (fun i hi => ?_) m hm
  exact ext_of_two_pow (hf' _) (hg' _) k (fun j hj => h i hi j hj) n hn

/-- `all k f` checks `f i` for every `i < k`. -/
private def all : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => cond (f k) (all k f) false

private lemma of_all {k : ℕ} {f : ℕ → Bool} (h : all k f = true) : ∀ i < k, f i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [all] at h
    cases hk : f k with
    | false => rw [hk] at h; simp at h
    | true =>
      rw [hk] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
      · exact ih h i h1
      · exact hk

/-- Check `f (m * a + j)` for all `a < k` (for `j < m`, the `i < m * k` with `i ≡ j [MOD m]`). -/
private def allMod (k m j : ℕ) (f : ℕ → Bool) : Bool := all k fun a => f (Nat.add (Nat.mul m a) j)

private lemma of_allMod {k m : ℕ} {f : ℕ → Bool} (hm : 0 < m)
    (h : ∀ j < m, allMod k m j f = true) {i : ℕ} (hi : i < m * k) : f i = true := by
  have h1 := of_all (h (i % m) (Nat.mod_lt i hm)) (i / m) (Nat.div_lt_of_lt_mul hi)
  have h2 : Nat.add (Nat.mul m (i / m)) (i % m) = i := Nat.div_add_mod i m
  simpa only [h2] using h1

private lemma eq_of_beq' {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- The highest bit of each of eight coordinates of three bits, moved to the lowest position. -/
private def carry (n : ℕ) : ℕ := Nat.land (Nat.shiftRight n 2) 0x249249

/-- Multiplication by the generator `ω` of the field with eight elements, on eight coordinates of
three bits each; here `ω ^ 3 = ω + 1`. -/
private def om (n : ℕ) : ℕ :=
  Nat.xor (Nat.shiftLeft (Nat.land n 0x6DB6DB) 1) (Nat.xor (carry n) (Nat.shiftLeft (carry n) 1))

private lemma om_def (n : ℕ) : om n = ((n &&& 0x6DB6DB) <<< 1) ^^^
    ((n >>> 2 &&& 0x249249) ^^^ ((n >>> 2 &&& 0x249249) <<< 1)) := rfl

private lemma om_xor : XorHom om := by
  intro m n
  simp only [om_def, Nat.and_xor_distrib_right, Nat.shiftLeft_xor_distrib,
    Nat.shiftRight_xor_distrib]
  ac_rfl

private lemma om_lt (n : ℕ) : om n < 16777216 := by
  have h1 : (n &&& 0x6DB6DB) <<< 1 < 2 ^ 24 := by
    have := Nat.and_le_right (n := n) (m := 0x6DB6DB)
    rw [Nat.shiftLeft_eq]; omega
  have h2 : (n >>> 2 &&& 0x249249) < 2 ^ 24 := by
    have := Nat.and_le_right (n := n >>> 2) (m := 0x249249)
    omega
  have h3 : (n >>> 2 &&& 0x249249) <<< 1 < 2 ^ 24 := by
    have := Nat.and_le_right (n := n >>> 2) (m := 0x249249)
    rw [Nat.shiftLeft_eq]; omega
  rw [om_def]
  exact Nat.xor_lt_two_pow h1 (Nat.xor_lt_two_pow h2 h3)

/-- The xor of `n` with its shift by `s` bits: a halving step of the parity computation, and for
`s = 6` the element `c`. -/
private def fold (s n : ℕ) : ℕ := Nat.xor n (Nat.shiftRight n s)

private lemma fold_def (s n : ℕ) : fold s n = n ^^^ n >>> s := rfl

private lemma fold_xor (s : ℕ) : XorHom (fold s) := by
  intro m n
  simp only [fold_def, Nat.shiftRight_xor_distrib]
  ac_rfl

private lemma fold_lt (s : ℕ) {n : ℕ} (hn : n < 16777216) : fold s n < 16777216 := by
  rw [fold_def]
  have : n >>> s ≤ n := Nat.shiftRight_le n s
  exact Nat.xor_lt_two_pow (n := 24) hn (lt_of_le_of_lt this hn)

/-- Parity of the binary popcount of `n` for `n < 2 ^ 32` (in particular, on the low 24 bits when
`n < 2 ^ 24`). -/
private def par (n : ℕ) : ℕ := Nat.mod (fold 1 (fold 2 (fold 4 (fold 8 (fold 16 n))))) 2

private lemma XorHom.comp {f g : ℕ → ℕ} (hf : XorHom f) (hg : XorHom g) :
    XorHom fun n => f (g n) := by
  intro m n
  simp only [hg m n, hf _ _]

private lemma mod_two_xor : XorHom fun n => n % 2 := by
  intro m n
  have h := Nat.xor_mod_two_pow (a := m) (b := n) (n := 1)
  rwa [pow_one] at h

private lemma par_xor : XorHom par :=
  mod_two_xor.comp ((fold_xor 1).comp ((fold_xor 2).comp ((fold_xor 4).comp
    ((fold_xor 8).comp (fold_xor 16)))))

/-- The base in which the 24 left multiplication matrices are packed. -/
private def B2 : ℕ := 2 ^ 576

/-- The numerical data of the construction. A binary matrix is packed into a single number. -/
private structure Tables where
  /-- Structure constants of the algebra: the packed left multiplications by the basis vectors. -/
  T : ℕ
  /-- Matrix of the quadratic form `qf`. -/
  Q : ℕ
  /-- Matrix of the element `p`, whose thirteenth power is 1. -/
  P : ℕ
  /-- Matrix of the element `x`, which inverts `c`. -/
  X : ℕ
  /-- Change of basis for the expressions `esD`. -/
  WD : ℕ
  /-- Change of basis for the expressions `esP`. -/
  WP : ℕ
  /-- Coordinates of the values of `exH`, packed in base `2 ^ 12`. -/
  K : ℕ
  /-- For each `v`, the image of `2 ^ 21` under an element `s` commuting with `c`, words expressing
  `x` through `p`, `c` and `s`, and through `p`, `c` and `x * s`; the first is `0` when `s` is a
  power of `c`. -/
  C : List (ℕ × ℕ × ℕ)
  /-- For each `i < 4` and `j < 13`, a word `k` in `p` and `x`, and exponents `a`, `b` with `x * p ^
  j * c ^ i * k = k * p ^ a * c ^ b`. -/
  J : List ℕ

/-- The numerical data of the construction, found by a computer search. -/
private def tab : Tables where
  T := pk (2 ^ 144) [
    0x0, 0x4000007000002000000000000000000,
    0x1080001d80000a8000006000001000003, 0x422a007626002a390001820000460000c1,
    0x0, 0x6000001000003000000000000000000,
    0x1a00000780000d0000005000004000007, 0x6813001e3500340c0001430001050001c4,
    0x0, 0x5000004000007000000000000000000,
    0x1700001080001d8000002000006000001, 0x5c1f00422a007626000087000182000046,
    0x4000007000002000000000000000000, 0x1280001e00000b8000002000006000001,
    0x4a0f00781a002e2e0000ba000196000071, 0x1283d61e06b10b8b8b002e950065b4001c4f,
    0x6000001000003000000000000000000, 0x1900000700000c8000003000005000004,
    0x6421001c3b0032150000cb00015d00012c, 0x19085d070eec0c85670032da00576e004b21,
    0x5000004000007000000000000000000, 0x1580001280001e0000007000002000006,
    0x5634004a0f00781a0001e70000ba000196, 0x158d3a1283d61e06b10079fb002e950065b4,
    0x3000005000004000000000000000000, 0x1c4000087000182000000000000000000,
    0x3212005636004a090001820000460000c1, 0x1c4c2d08722418263f0001850000440000c7,
    0x7000002000006000000000000000000, 0x460000c1000143000000000000000000,
    0x781b002e2d0064240001430001050001c4, 0x46a120c1836143e090001420001060001c1,
    0x1000003000005000000000000000000, 0x1050001c4000087000000000000000000,
    0x1c3f003212005636000087000182000046, 0x10541b1c4c2d087224000083000185000044,
    0x10c0001df0000aa000004000007000002, 0x804000e070004020001860000410000c3,
    0x10c8d21dff760aa509004f8900745b002ced, 0x8042ebe07765402b3c186991041e730c34cd,
    0x1a60000790000d3000006000001000003, 0xc060002010006030001450001040001c7,
    0x1a6ddb0792ad0d37a400636400173f003bd2, 0xc069d7201eb260358e145d5c10432f1c77e2,
    0x17500010c0001df000005000004000007, 0xa05000804000e07000082000186000041,
    0x175a7f10c8d21dff760058b6004f8900745b, 0xa05c598042ebe07765082abe186991041e73,
    0xd400017700010a000007000002000006, 0x44e0007d780023100001c1000083000185,
    0x1dcd8c0af25f1a26ea0010c6003141005103, 0x6cecf4b5934f92b71a0430420c50c6144141,
    0x1de0000a90001a3000001000003000005, 0x67f0001a880039980000440000c7000142,
    0x7eb660d1939173fd30041c5007084002187, 0xfe5bee4bc8a1d97fbb1071031c21c5086084,
    0x7d0000d4000177000004000007000002, 0x5e680044e0007d780001060001c1000083,
    0x10d4b51dcd8c0af25f0060420010c6003141, 0x2724556cecf4b5934f1811870430420c50c6,
    0x43050077c4002a870001280001e00000b8, 0x1283671e073a0b8bd6002a86006981001e43,
    0x90ec6ffd92e24ab77e19224e0766d90c9b6b, 0x1995b406bc4f0e52da4115b1c33c4b20d2dd,
    0x6982001e460034c10001900000700000c8, 0x1908b1070f8b0c845d0034c5005d44004307,
    0xda5b1127c9f36d7e8d15b92512dffc1e4497, 0x17c76e117b211f29fb61c76ca2fb278229fa,
    0x5d430043050077c40001580001280001e0, 0x158cec1283671e073a0077c2002a86006981,
    0xb7259c90ec6ffd92e20bfdb219224e0766d9, 0x8ee951995b406bc4fe3ee964115b1c33c4b,
    0x351b005ded0042a40001c7000082000186, 0x1c4be90878a3182fbd0000450000c4000147,
    0x70a178bde1108a91f00450840c4187147042, 0x600000a000008000001c0000080000180000,
    0x77bf002a520068f60000410000c3000145, 0x464540c1cf714334a0001020001c6000081,
    0xfa308847d198cd40681020c61c6141081103, 0xe00000400000c000000400000c0000140000,
    0x1f4900351b005ded0001040001c7000082, 0x10571e1c4be90878a30001830000450000c4,
    0x3770e070a178bde1101831c50450840c4187, 0x200000600000a000001000001c0000080000,
    0x10c14b1df11d0aa1ec004a2e007821002e3b, 0x804a6fe078e2402f7e1860170410320c300e,
    0x8959dbfb4ead44f5a45a37ffc7da922d49b6, 0x80000180000040000800000e00000400000,
    0x1a60a70791ba0d3056006415001c3400320f, 0xc06511201df360328d14501910402b1c7025,
    0xcdac7f36e2d2721776777e49b0a4db9ded6d, 0xc0000140000100000c00000200000600000,
    0x1750f110c14b1df11d00561a004a2e007821, 0xa0579c804a6fe078e208203c186017041032,
    0xbfbb098959dbfb4eadea93245a37ffc7da92, 0x1c0000080000180000a00000800000e00000]
  Q := pk (2 ^ 144) [
    0x9000002400006c0000800000200000600000, 0x8e48003c900079b200620000e08000c18000,
    0x280000710000e48000b7c0004b2000928000, 0x400000000000100000080000040000]
  P := pk (2 ^ 144) [
    0xb5de51fe7d4dd967efcee0e973b13d8b40b7, 0xeb5a6dc5ff7f766df632182ba9543ce4f232,
    0x2b2319a59aa5f65e57f0d4a3caf25467eb4a, 0x6d8ff6920d9b4906e40036d500490f0024ae]
  X := pk (2 ^ 144) [
    0x24000012000009000004000002000001, 0x9280004b8000270000105000087000046,
    0x24302012a81009e4500405500214f0011ee, 0x92839e4b8ae3270f1410553608729b046a64]
  WD := pk (2 ^ 144) [
    0x20000010000008010000008000028000, 0xcc9af872df308bfc98b67c98fd6660d8b950,
    0x6a4381792301f5a18739ad88b5f2045fc90, 0x4000002000001000100000080000040]
  WP := pk (2 ^ 144) [
    0xfd0e63d88d546e87ca258702b60881fd0445, 0x738ef15c53e1e22b3377907bde486fa3243,
    0x48549624724bb46b6ced5738d0f8b06ae458, 0xe6f740d7e9c07f35804427e83419b8bc54f0]
  K := pk (2 ^ 144) [
    0x55d3e7b96d2b6bc872005007006004002001, 0x3f6b9bee41461c3184eb2c5976566f97e5f3]
  C := [
    (2097152, 0x0, 0x207), (2097310, 0x21533921068, 0x2881111a6),
    (2097434, 0x98773b910b8, 0x6bb333146), (2097540, 0x8c551732098, 0x866444116),
    (2097664, 0x0, 0x7), (2097822, 0x59c189410c8, 0xb851c11a6),
    (2097946, 0x4867ab410b8, 0x7b23a3146), (2098052, 0x5c85c7a2098, 0x567494116),
    (2129920, 0x0, 0x107), (2130076, 0xac132431068, 0x38c1811a6),
    (2130206, 0x654722710b8, 0x9ba3b3146), (2130306, 0x111556b2098, 0xc69464116),
    (2130440, 0x0, 0x307), (2130580, 0xc45114610c8, 0xa811511a6),
    (2130710, 0x7597b2610b8, 0x4b3323146), (2130826, 0xc1c58622098, 0x164474116),
    (2626677, 0x5bc2550047, 0x6c68a40127), (2626797, 0x55b833126, 0x39c4c710188),
    (2626921, 0xbca1131b6, 0x53712b21c7), (2627057, 0xa5b1410057, 0xcaa2c10107),
    (2627180, 0x8528a3126, 0x34c9c610158), (2627316, 0xca83c10067, 0x4387c72107),
    (2627440, 0x2ca56500c7, 0x1123a10107), (2627560, 0x2c31c31b6, 0x2256351127),
    (2667556, 0x7970691097, 0x9c98240027), (2667710, 0x5c2c32136, 0x24898650158),
    (2667836, 0xb838121a6, 0x526c2a2057), (2667942, 0x4607474017, 0x5a22510007),
    (2668085, 0x8cbca2136, 0x29848750188), (2668207, 0x9756c04077, 0x4b84c42007),
    (2668333, 0xc75696047, 0x8133210007), (2668471, 0x28a8c21a6, 0x2359311037),
    (3349537, 0x4273c30027, 0x2764220107), (3349695, 0x27a62200c7, 0x8382910177),
    (3349817, 0x639aa4166, 0xa6ca444127), (3349927, 0xbb6244176, 0x91aca8301b8),
    (3350024, 0x734a34166, 0x49a1632197), (3350166, 0x2b7294176, 0x9ca1a530128),
    (3350288, 0x6a425200a7, 0xb296620107), (3350414, 0xa4b9a30057, 0x873cbc4107),
    (3395665, 0xbca151087, 0x3794320007), (3395789, 0x8180513017, 0xc3c2710077),
    (3395917, 0x7b9b36146, 0xa41a464037), (3396049, 0x2a6a96196, 0x6cb1b520128),
    (3396208, 0x6b4ba6146, 0x47a86b2077), (3396332, 0xba7a46196, 0x61bcb8201b8),
    (3396460, 0x5c01515027, 0xa276920007), (3396592, 0xc5b8301057, 0x8435b54007),
    (3897392, 0x57c7451c6, 0x8c931440c7), (3897512, 0xa27b903027, 0x214b6b1007),
    (3897646, 0x7484c5116, 0x537a7b60178), (3897782, 0x2a03232067, 0x64cc840007),
    (3897857, 0x3b02323047, 0x7188740007), (3898009, 0x645415116, 0x5a737260168),
    (3898143, 0xb39a602037, 0x2624c20017), (3898247, 0x8717951c6, 0x91a9181047),
    (3904592, 0x1754340077, 0x9118940107), (3904714, 0x668711156, 0xca939240168),
    (3904842, 0x68456600a7, 0xa6a4820117), (3904976, 0x84c991186, 0x95a6111177),
    (3905129, 0x541941186, 0x8892174187), (3905267, 0x916c9400b7, 0x2543631107),
    (3905395, 0x7657c1156, 0xc39a9b40178), (3905513, 0x54c6260047, 0x448c140107)]
  J := [
    0x62b2462107, 0x87c3c5a0c7, 0x7661b330a7, 0xb8a9a240a7, 0xa6b5291047, 0xc9525ca057,
    0x5b93c72097, 0x2a84962047, 0x64bc1560c7, 0xca6b841067, 0x4a65aa1027, 0x75ac9280a7,
    0x561a183017, 0x564acb2107, 0x9539710c6, 0x5368180b6, 0x1291830a6, 0xa7ca24096, 0x612797086,
    0x295b3b076, 0xb482a2066, 0x7cb646056, 0x3613b9046, 0xcb4c5a036, 0x8a75c5026, 0x48a46c016,
    0xb49b81136, 0x84b58ca0c7, 0xa1262a60b7, 0x99483b2027, 0x629c975047, 0xc9525c2087, 0xb359474047,
    0x9a78798067, 0x148b81b057, 0x3728b48047, 0x91b5631027, 0x5c7a323037, 0x4635514057,
    0x69b4833107, 0x953979016, 0x53681b026, 0x129181036, 0xa7ca2a046, 0x612798056, 0x295b37066,
    0xb482a6076, 0x7cb645086, 0x3613b3096, 0xcb4c5c0a6, 0x8a75c20b6, 0x48a4640c6]

/-! ### The algebra and its automorphisms -/

/-- The carrier type `Fin (2 ^ 24)` of 24-bit vectors of the algebra. -/
private abbrev V := Fin 16777216

/-- Reduction of a natural number to a vector. -/
private def emb (n : ℕ) : V := ⟨n % 16777216, Nat.mod_lt _ (by norm_num)⟩

/-- A permutation of `V` as a map of natural numbers. -/
private def hat (g : Equiv.Perm V) (n : ℕ) : ℕ := (g (emb n)).val

private lemma hat_lt (g : Equiv.Perm V) (n : ℕ) : hat g n < 16777216 := (g (emb n)).isLt

private lemma emb_val (v : V) : emb v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)

private lemma hat_val (g : Equiv.Perm V) (v : V) : hat g v.val = (g v).val := by
  rw [hat, emb_val]

private lemma hat_mul (g h : Equiv.Perm V) (n : ℕ) : hat (g * h) n = hat g (hat h n) := by
  simp only [hat, Equiv.Perm.mul_apply, emb_val]

private lemma hat_one {n : ℕ} (hn : n < 16777216) : hat 1 n = n := Nat.mod_eq_of_lt hn

private lemma hat_inv {g : Equiv.Perm V} {n : ℕ} (hn : n < 16777216) :
    hat g⁻¹ (hat g n) = n := by
  rw [← hat_mul, inv_mul_cancel, hat_one hn]

private lemma hat_inv' {g : Equiv.Perm V} {n : ℕ} (hn : n < 16777216) :
    hat g (hat g⁻¹ n) = n := by
  rw [← hat_mul, mul_inv_cancel, hat_one hn]

private lemma hat_ext {g h : Equiv.Perm V} (H : ∀ n < 16777216, hat g n = hat h n) : g = h := by
  ext v
  rw [← hat_val, ← hat_val]
  exact H v.val v.isLt

/-- The bilinear product defined by the packed table `tab.T` (unverified construction background:
computed to model a twisted split-octonion product over `𝔽₈` in `𝔽₂`-coordinates). -/
private def mu (m n : ℕ) : ℕ := mv 16777216 24 (mv B2 24 tab.T m) n

/-- The binary quadratic form given by the packed matrix `tab.Q`. -/
private def qf (n : ℕ) : ℕ := par (Nat.land (mv 16777216 24 tab.Q n) n)

private lemma mu_lt (m n : ℕ) : mu m n < 16777216 := mv_lt 24 _ _ _

private lemma mu_xor_right (m : ℕ) : XorHom (mu m) := mv_xor_right _ _ _

private lemma mu_xor_left (n : ℕ) : XorHom fun m => mu m n := by
  intro m m'
  change mv (2 ^ 24) 24 (mv B2 24 tab.T (m ^^^ m')) n = _
  rw [mv_xor_right, mv_xor_left]
  rfl

/-- The map `f` preserves the algebra structure on the vectors below `2 ^ 24`. -/
private structure Pres (f : ℕ → ℕ) : Prop where
  lt : ∀ n, f n < 16777216
  xor : XorHom f
  om : ∀ n < 16777216, f (om n) = om (f n)
  mu : ∀ m < 16777216, ∀ n < 16777216, f (mu m n) = mu (f m) (f n)
  qf : ∀ n < 16777216, qf (f n) = qf n

private lemma hat_xor_one : XorHom (hat 1) := by
  intro m n
  change (m ^^^ n) % 2 ^ 24 = (m % 2 ^ 24) ^^^ (n % 2 ^ 24)
  exact Nat.xor_mod_two_pow

private lemma xor_lt {m n : ℕ} (hm : m < 16777216) (hn : n < 16777216) : m ^^^ n < 16777216 :=
  Nat.xor_lt_two_pow (n := 24) hm hn

/-- The group of permutations of the vectors which preserve the algebra structure. -/
private def Aut : Subgroup (Equiv.Perm V) where
  carrier := {g | Pres (hat g)}
  one_mem' :=
    { lt := hat_lt 1
      xor := hat_xor_one
      om := fun n hn => by rw [hat_one hn, hat_one (om_lt n)]
      mu := fun m hm n hn => by rw [hat_one hn, hat_one hm, hat_one (mu_lt m n)]
      qf := fun n hn => by rw [hat_one hn] }
  mul_mem' := by
    intro g h hg hh
    exact
      { lt := hat_lt _
        xor := fun m n => by simp only [hat_mul, hh.xor m n, hg.xor _ _]
        om := fun n hn => by rw [hat_mul, hat_mul, hh.om n hn, hg.om _ (hh.lt _)]
        mu := fun m hm n hn => by
          rw [hat_mul, hat_mul, hat_mul, hh.mu m hm n hn, hg.mu _ (hh.lt _) _ (hh.lt _)]
        qf := fun n hn => by rw [hat_mul, hg.qf _ (hh.lt _), hh.qf n hn] }
  inv_mem' := by
    intro g hg
    have key : ∀ m n, m < 16777216 → n < 16777216 → hat g m = hat g n → m = n := by
      intro m n hm hn h
      rw [← hat_inv (g := g) hm, h, hat_inv hn]
    have hi : ∀ n < 16777216, hat g (hat g⁻¹ n) = n := fun n hn => hat_inv' hn
    have hx : ∀ n, hat g⁻¹ n = hat g⁻¹ (n % 16777216) := by
      intro n
      rw [hat, hat]
      congr 2
      exact Fin.ext (Nat.mod_mod _ _).symm
    exact
      { lt := hat_lt _
        xor := fun m n => by
          have hm := Nat.mod_lt m (show 0 < 16777216 by norm_num)
          have hn := Nat.mod_lt n (show 0 < 16777216 by norm_num)
          rw [hx (m ^^^ n), hx m, hx n]
          have h1 : (m ^^^ n) % 16777216 = (m % 16777216) ^^^ (n % 16777216) :=
            Nat.xor_mod_two_pow (n := 24)
          rw [h1]
          refine key _ _ (hat_lt _ _) (xor_lt (hat_lt _ _) (hat_lt _ _)) ?_
          rw [hg.xor, hi _ hm, hi _ hn, hi _ (xor_lt hm hn)]
        om := fun n hn => key _ _ (hat_lt _ _) (om_lt _) (by
          rw [hi _ (om_lt n), hg.om _ (hat_lt _ _), hi n hn])
        mu := fun m hm n hn => key _ _ (hat_lt _ _) (mu_lt _ _) (by
          rw [hi _ (mu_lt m n), hg.mu _ (hat_lt _ _) _ (hat_lt _ _), hi n hn, hi m hm])
        qf := fun n hn => by rw [← hg.qf _ (hat_lt _ _), hi n hn] }

private lemma mem_Aut {g : Equiv.Perm V} : g ∈ Aut ↔ Pres (hat g) := Iff.rfl

/-- The permutation given by a map of natural numbers with a left inverse. -/
private noncomputable def mkPerm (F F' : ℕ → ℕ) (hF : ∀ n < 16777216, F n < 16777216)
    (h : ∀ n < 16777216, F' (F n) = n) : Equiv.Perm V :=
  Equiv.ofBijective (fun v => ⟨F v.val, hF _ v.isLt⟩) (by
    apply Finite.injective_iff_bijective.mp
    intro v w hvw
    have h1 : F v.val = F w.val := congrArg Fin.val hvw
    apply Fin.ext
    rw [← h _ v.isLt, h1, h _ w.isLt])

private lemma hat_mkPerm (F F' : ℕ → ℕ) (hF) (h) {n : ℕ} (hn : n < 16777216) :
    hat (mkPerm F F' hF h) n = F n := by
  change F (n % 16777216) = F n
  rw [Nat.mod_eq_of_lt hn]

/-- The polar form of `qf`. -/
private def bf (m n : ℕ) : ℕ :=
  Nat.xor (par (Nat.land (mv 16777216 24 tab.Q m) n)) (par (Nat.land (mv 16777216 24 tab.Q n) m))

private lemma bf_def (m n : ℕ) : bf m n =
    par (mv 16777216 24 tab.Q m &&& n) ^^^ par (mv 16777216 24 tab.Q n &&& m) := rfl

private lemma qf_def (n : ℕ) : qf n = par (mv 16777216 24 tab.Q n &&& n) := rfl

private lemma bf_xor_right (m : ℕ) : XorHom (bf m) := by
  intro n n'
  simp only [bf_def, mv_xor_right _ _ _ _ _, Nat.and_xor_distrib_left, Nat.and_xor_distrib_right,
    par_xor _ _]
  ac_rfl

private lemma bf_xor_left (n : ℕ) : XorHom fun m => bf m n := by
  intro m m'
  simp only [bf_def, mv_xor_right _ _ _ _ _, Nat.and_xor_distrib_left, Nat.and_xor_distrib_right,
    par_xor _ _]
  ac_rfl

private lemma qf_xor (m n : ℕ) : qf (m ^^^ n) = qf m ^^^ qf n ^^^ bf m n := by
  simp only [qf_def, bf_def, mv_xor_right _ _ _ _ _, Nat.and_xor_distrib_left,
    Nat.and_xor_distrib_right, par_xor _ _]
  ac_rfl

/-- Finite check that `F` preserves the algebra structure, on basis vectors. -/
private def chkPres (F : ℕ → ℕ) : Bool :=
  all 24 fun i =>
    cond (Nat.beq (F (om (Nat.pow 2 i))) (om (F (Nat.pow 2 i))))
      (cond (Nat.beq (qf (F (Nat.pow 2 i))) (qf (Nat.pow 2 i)))
        (all 24 fun j =>
          cond (Nat.beq (F (mu (Nat.pow 2 i) (Nat.pow 2 j)))
              (mu (F (Nat.pow 2 i)) (F (Nat.pow 2 j))))
            (Nat.beq (bf (F (Nat.pow 2 i)) (F (Nat.pow 2 j))) (bf (Nat.pow 2 i) (Nat.pow 2 j)))
            false)
        false)
      false

private lemma cond_split {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a <;> simp_all

private lemma mkPerm_mem (F F' : ℕ → ℕ) (hF) (h) (hx : XorHom F) (hc : chkPres F = true) :
    mkPerm F F' hF h ∈ Aut := by
  have hc' := of_all hc
  have h1 : ∀ n < 2 ^ 24, F (om n) = om (F n) :=
    ext_of_two_pow (hx.comp om_xor) (om_xor.comp hx) 24 fun i hi =>
      eq_of_beq' (cond_split (hc' i hi)).1
  have h2 : ∀ m < 2 ^ 24, ∀ n < 2 ^ 24, F (mu m n) = mu (F m) (F n) :=
    ext_two (fun n => hx.comp (mu_xor_left n)) (fun m => hx.comp (mu_xor_right m))
      (fun n => (mu_xor_left (F n)).comp hx) (fun m => (mu_xor_right (F m)).comp hx) 24
      fun i hi j hj => eq_of_beq' (cond_split
        (of_all (cond_split (cond_split (hc' i hi)).2).2 j hj)).1
  have h3 : ∀ m < 2 ^ 24, ∀ n < 2 ^ 24, bf (F m) (F n) = bf m n :=
    ext_two (fun n => (bf_xor_left (F n)).comp hx) (fun m => (bf_xor_right (F m)).comp hx)
      (fun n => bf_xor_left n) (fun m => bf_xor_right m) 24
      fun i hi j hj => eq_of_beq' (cond_split
        (of_all (cond_split (cond_split (hc' i hi)).2).2 j hj)).2
  have h4 : ∀ n < 2 ^ 24, qf (F n) = qf n := by
    have h5 : ∀ n < 2 ^ 24, qf (F n) = qf n := by
      have hadd : ∀ k ≤ 24, ∀ n < 2 ^ k, qf (F n) = qf n := by
        intro k
        induction k with
        | zero =>
          intro _ n hn
          obtain rfl : n = 0 := by simpa using hn
          rw [hx.zero]
        | succ k ih =>
          intro hk n hn
          have hlt := Nat.mod_lt n (show 0 < 2 ^ k by positivity)
          have hd : n / 2 ^ k < 2 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            rw [pow_succ] at hn
            omega
          have hle : 2 ^ (k + 1) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hk
          have hb := eq_of_beq' (cond_split (cond_split (hc' k (by omega))).2).1
          change qf (F (2 ^ k)) = qf (2 ^ k) at hb
          have hdiv : 2 ^ k * (n / 2 ^ k) ≤ n := Nat.mul_div_le n (2 ^ k)
          have hq : qf (F (2 ^ k * (n / 2 ^ k))) = qf (2 ^ k * (n / 2 ^ k)) := by
            interval_cases n / 2 ^ k
            · rw [mul_zero, hx.zero]
            · rw [mul_one]
              exact hb
          rw [split_two_pow n k, hx, qf_xor, qf_xor, ih (by omega) _ hlt,
            h3 _ (by omega) _ (by omega), hq]
      exact hadd 24 le_rfl
    exact h5
  have hh : ∀ n < 16777216, hat (mkPerm F F' hF h) n = F n := fun n hn => hat_mkPerm F F' hF h hn
  rw [mem_Aut]
  exact
    { lt := hat_lt _
      xor := fun m n => by
        change F ((m ^^^ n) % 2 ^ 24) = F (m % 2 ^ 24) ^^^ F (n % 2 ^ 24)
        rw [Nat.xor_mod_two_pow]
        exact hx _ _
      om := fun n hn => by rw [hh _ hn, hh _ (om_lt n), h1 n hn]
      mu := fun m hm n hn => by rw [hh _ hn, hh _ hm, hh _ (mu_lt m n), h2 m hm n hn]
      qf := fun n hn => by rw [hh _ hn, h4 n hn] }

/-! ### The elements `p`, `c` and `x` -/

/-- The element `p`, whose thirteenth power is 1. -/
private def pN : ℕ → ℕ := mv 16777216 24 tab.P

/-- The element `x`, which inverts `c`. -/
private def xN : ℕ → ℕ := mv 16777216 24 tab.X

/-- The element `c`, of order 4. -/
private def cN : ℕ → ℕ := fold 6

/-- Iteration of a map. -/
private def iter (F : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => F (iter F k v)

private lemma pN_xor : XorHom pN := mv_xor_right _ _ _

private lemma xN_xor : XorHom xN := mv_xor_right _ _ _

private lemma cN_xor : XorHom cN := fold_xor 6

private lemma pN_lt (n : ℕ) : pN n < 16777216 := mv_lt 24 _ _ _

private lemma xN_lt (n : ℕ) : xN n < 16777216 := mv_lt 24 _ _ _

private lemma cN_lt {n : ℕ} (hn : n < 16777216) : cN n < 16777216 := fold_lt 6 hn

private lemma iter_xor {F : ℕ → ℕ} (hF : XorHom F) (k : ℕ) : XorHom (iter F k) := by
  induction k with
  | zero => intro m n; rfl
  | succ k ih => exact hF.comp ih

private lemma id_xor : XorHom fun n => n := fun _ _ => rfl

private lemma pN_chk : chkPres pN = true := by decide +kernel

private lemma xN_chk : chkPres xN = true := by decide +kernel

private lemma cN_chk : chkPres cN = true := by decide +kernel

private lemma pN_iter : ∀ n < 16777216, iter pN 13 n = n :=
  ext_of_two_pow (iter_xor pN_xor 13) id_xor 24 (by
    have h : all 24 (fun i => Nat.beq (iter pN 13 (Nat.pow 2 i)) (Nat.pow 2 i)) = true := by
      decide +kernel
    exact fun i hi => eq_of_beq' (of_all h i hi))

private lemma cN_iter : ∀ n < 16777216, iter cN 4 n = n :=
  ext_of_two_pow (iter_xor cN_xor 4) id_xor 24 (by
    have h : all 24 (fun i => Nat.beq (iter cN 4 (Nat.pow 2 i)) (Nat.pow 2 i)) = true := by
      decide +kernel
    exact fun i hi => eq_of_beq' (of_all h i hi))

private lemma xN_iter : ∀ n < 16777216, iter xN 4 n = n :=
  ext_of_two_pow (iter_xor xN_xor 4) id_xor 24 (by
    have h : all 24 (fun i => Nat.beq (iter xN 4 (Nat.pow 2 i)) (Nat.pow 2 i)) = true := by
      decide +kernel
    exact fun i hi => eq_of_beq' (of_all h i hi))

private lemma iter_succ' (F : ℕ → ℕ) (k v : ℕ) : iter F (k + 1) v = iter F k (F v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, ih]; rfl

/-- The permutation `p`. -/
private noncomputable def P : Equiv.Perm V :=
  mkPerm pN (iter pN 12) (fun n _ => pN_lt n) fun n hn => by rw [← iter_succ', pN_iter n hn]

/-- The permutation `c`. -/
private noncomputable def C : Equiv.Perm V :=
  mkPerm cN (iter cN 3) (fun _ hn => cN_lt hn) fun n hn => by rw [← iter_succ', cN_iter n hn]

/-- The permutation `x`. -/
private noncomputable def X : Equiv.Perm V :=
  mkPerm xN (iter xN 3) (fun n _ => xN_lt n) fun n hn => by rw [← iter_succ', xN_iter n hn]

private lemma P_mem : P ∈ Aut := mkPerm_mem _ _ _ _ pN_xor pN_chk

private lemma C_mem : C ∈ Aut := mkPerm_mem _ _ _ _ cN_xor cN_chk

private lemma X_mem : X ∈ Aut := mkPerm_mem _ _ _ _ xN_xor xN_chk

private lemma hat_P {n : ℕ} (hn : n < 16777216) : hat P n = pN n := hat_mkPerm _ _ _ _ hn

private lemma hat_C {n : ℕ} (hn : n < 16777216) : hat C n = cN n := hat_mkPerm _ _ _ _ hn

private lemma hat_X {n : ℕ} (hn : n < 16777216) : hat X n = xN n := hat_mkPerm _ _ _ _ hn

private lemma hat_pow {g : Equiv.Perm V} {F : ℕ → ℕ} (h : ∀ n < 16777216, hat g n = F n) (k : ℕ)
    {n : ℕ} (hn : n < 16777216) : hat (g ^ k) n = iter F k n := by
  induction k with
  | zero => exact hat_one hn
  | succ k ih => rw [pow_succ', hat_mul, h _ (hat_lt _ _), ih]; rfl

/-! ### Expressions and words -/

/-- Expressions in two vectors, built from the operations of the algebra and a further unary
operation. -/
private inductive Ex
  /-- The first vector. -/
  | u
  /-- The second vector. -/
  | v
  /-- Multiplication by `ω`. -/
  | o (e : Ex)
  /-- The further unary operation. -/
  | t (e : Ex)
  /-- The sum of two expressions. -/
  | s (e f : Ex)
  /-- The product of two expressions. -/
  | m (e f : Ex)

/-- Value of an expression at the vectors `a`, `b`, with unary operation `T`. -/
private def ev (T : ℕ → ℕ) (a b : ℕ) : Ex → ℕ
  | .u => a
  | .v => b
  | .o e => om (ev T a b e)
  | .t e => T (ev T a b e)
  | .s e f => Nat.xor (ev T a b e) (ev T a b f)
  | .m e f => mu (ev T a b e) (ev T a b f)

/-- The packed matrix whose columns are the values of a list of expressions. -/
private def evs (T : ℕ → ℕ) (a b : ℕ) : List Ex → ℕ
  | [] => 0
  | e :: l => Nat.add (ev T a b e) (Nat.mul 16777216 (evs T a b l))

private lemma ev_lt {T : ℕ → ℕ} (hT : ∀ n < 16777216, T n < 16777216) {a b : ℕ}
    (ha : a < 16777216) (hb : b < 16777216) (e : Ex) : ev T a b e < 16777216 := by
  induction e with
  | u => exact ha
  | v => exact hb
  | o e _ => exact om_lt _
  | t e ih => exact hT _ ih
  | s e f ih ih' => exact xor_lt ih ih'
  | m e f _ _ => exact mu_lt _ _

private lemma ev_map {T f : ℕ → ℕ} (hT : ∀ n < 16777216, T n < 16777216) (hf : Pres f)
    (hfT : ∀ n < 16777216, f (T n) = T (f n)) {a b : ℕ} (ha : a < 16777216) (hb : b < 16777216)
    (e : Ex) : f (ev T a b e) = ev T (f a) (f b) e := by
  induction e with
  | u => rfl
  | v => rfl
  | o e ih => rw [ev, hf.om _ (ev_lt hT ha hb e), ih, ev]
  | t e ih => rw [ev, hfT _ (ev_lt hT ha hb e), ih, ev]
  | s e f' ih ih' =>
    change f (ev T a b e ^^^ ev T a b f') = _
    rw [hf.xor, ih, ih']
    rfl
  | m e f' ih ih' => rw [ev, hf.mu _ (ev_lt hT ha hb e) _ (ev_lt hT ha hb f'), ih, ih', ev]

private lemma mv_cons {a : ℕ} (ha : a < 16777216) (k L n : ℕ) :
    mv 16777216 (k + 1) (Nat.add a (Nat.mul 16777216 L)) n =
      (n % 2) * a ^^^ mv 16777216 k L (n / 2) := by
  have h1 : Nat.add a (Nat.mul 16777216 L) = a + 16777216 * L := rfl
  rw [mv_succ, h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ha, Nat.zero_add]

private lemma mv_zero (B k n : ℕ) : mv B k 0 n = 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [mv_succ, Nat.zero_mod, Nat.zero_div, ih]; simp

private lemma evs_map {T f : ℕ → ℕ} (hT : ∀ n < 16777216, T n < 16777216) (hf : Pres f)
    (hfT : ∀ n < 16777216, f (T n) = T (f n)) {a b : ℕ} (ha : a < 16777216) (hb : b < 16777216)
    (l : List Ex) (k n : ℕ) :
    f (mv 16777216 k (evs T a b l) n) = mv 16777216 k (evs T (f a) (f b) l) n := by
  induction l generalizing k n with
  | nil => rw [evs, evs, mv_zero, hf.xor.zero]
  | cons e l ih =>
    cases k with
    | zero => exact hf.xor.zero
    | succ k =>
      rw [evs, evs, mv_cons (ev_lt hT ha hb e), mv_cons (ev_lt hT (hf.lt a) (hf.lt b) e), hf.xor,
        ih, ← ev_map hT hf hfT ha hb]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · rw [hn, zero_mul, zero_mul, hf.xor.zero]
      · rw [hn, one_mul, one_mul]

/-- Check that the values of the expressions `l`, recombined by the matrix `W`, are the basis
vectors. -/
private def chkBasis (T : ℕ → ℕ) (a b : ℕ) (l : List Ex) (W : ℕ) : Bool :=
  all 24 fun i => Nat.beq
    (mv 16777216 24 (evs T a b l) (mv 16777216 24 W (Nat.pow 2 i))) (Nat.pow 2 i)

private lemma of_chkBasis {T : ℕ → ℕ} {a b : ℕ} {l : List Ex} {W : ℕ}
    (h : chkBasis T a b l W = true) :
    ∀ n < 16777216, mv 16777216 24 (evs T a b l) (mv 16777216 24 W n) = n :=
  ext_of_two_pow ((mv_xor_right _ _ _).comp (mv_xor_right _ _ _)) id_xor 24 fun i hi =>
    eq_of_beq' (of_all h i hi)

/-- An automorphism commuting with `T` is determined by its values at `a` and `b` as soon as these
generate the algebra. -/
private lemma hat_eq_of_basis {T : ℕ → ℕ} (hT : ∀ n < 16777216, T n < 16777216) {a b : ℕ}
    (ha : a < 16777216) (hb : b < 16777216) {l : List Ex} {W : ℕ}
    (h : chkBasis T a b l W = true) {g : Equiv.Perm V} (hg : g ∈ Aut)
    (hgT : ∀ n < 16777216, hat g (T n) = T (hat g n)) {n : ℕ} (hn : n < 16777216) :
    hat g n = mv 16777216 24 (evs T (hat g a) (hat g b) l) (mv 16777216 24 W n) := by
  rw [← evs_map hT hg hgT ha hb, of_chkBasis h n hn]

private lemma eq_of_basis {T : ℕ → ℕ} (hT : ∀ n < 16777216, T n < 16777216) {a b : ℕ}
    (ha : a < 16777216) (hb : b < 16777216) {l : List Ex} {W : ℕ}
    (hc : chkBasis T a b l W = true) {g h : Equiv.Perm V} (hg : g ∈ Aut) (hh : h ∈ Aut)
    (hgT : ∀ n < 16777216, hat g (T n) = T (hat g n))
    (hhT : ∀ n < 16777216, hat h (T n) = T (hat h n))
    (h1 : hat g a = hat h a) (h2 : hat g b = hat h b) : g = h :=
  hat_ext fun n hn => by
    rw [hat_eq_of_basis hT ha hb hc hg hgT hn, hat_eq_of_basis hT ha hb hc hh hhT hn, h1, h2]

/-- The three multiples of a vector by the powers of `ω`. -/
private def tri (e : Ex) (l : List Ex) : List Ex := e :: e.o :: e.o.o :: l

/-- Check that the quadratic form takes the same values on the expressions `l` in the vector `v` as
on those in the vector `r`. -/
private def chkQ (T : ℕ → ℕ) (r v : ℕ) : List Ex → Bool
  | [] => true
  | e :: l => cond (Nat.beq (qf (ev T v v e)) (qf (ev T r r e))) (chkQ T r v l) false

/-- An automorphism commuting with `T` maps `r` to a vector passing all tests of the quadratic
form. -/
private lemma chkQ_hat {T : ℕ → ℕ} (hT : ∀ n < 16777216, T n < 16777216) {g : Equiv.Perm V}
    (hg : g ∈ Aut) (hgT : ∀ n < 16777216, hat g (T n) = T (hat g n)) {r : ℕ} (hr : r < 16777216)
    (l : List Ex) : chkQ T r (hat g r) l = true := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [chkQ, ← ev_map hT hg hgT hr hr, hg.qf _ (ev_lt hT hr hr e), Nat.beq_refl, ih]
    rfl

/-- Eight expressions in two vectors and their multiples by powers of `ω`. -/
private def esD : List Ex :=
  tri .u (tri .v (tri (.m .u .u) (tri (.m .u .v) (tri (.m .v .u) (tri (.m .v .v)
    (tri (.m (.m .u .u) .v) (tri (.m .v (.m .u .u)) [])))))))

private lemma chkD : chkBasis (fun n => n) 2097152 8 esD tab.WD = true := by decide +kernel

private lemma eq_of_atoms {g h : Equiv.Perm V} (hg : g ∈ Aut) (hh : h ∈ Aut)
    (h1 : hat g 2097152 = hat h 2097152) (h2 : hat g 8 = hat h 8) : g = h :=
  eq_of_basis (fun _ hn => hn) (by norm_num) (by norm_num) chkD hg hh (fun _ _ => rfl)
    (fun _ _ => rfl) h1 h2

/-- The word `p ^ w₀ * y * p ^ w₁ * y ⋯`, where `wᵢ` are the base-16 digits of `w`, as a map of
natural numbers. -/
private def wd (Y : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | k + 1, w, v => iter pN (Nat.mod w 16) (Y (wd Y k (Nat.div w 16) v))

/-- The word `p ^ w₀ * y * p ^ w₁ * y ⋯`, where `wᵢ` are the base-16 digits of `w`. -/
private noncomputable def wdP (y : Equiv.Perm V) : ℕ → ℕ → Equiv.Perm V
  | 0, _ => 1
  | k + 1, w => P ^ (w % 16) * y * wdP y k (w / 16)

private lemma hat_wdP {y : Equiv.Perm V} {Y : ℕ → ℕ} (h : ∀ n < 16777216, hat y n = Y n)
    (k w : ℕ) {n : ℕ} (hn : n < 16777216) : hat (wdP y k w) n = wd Y k w n := by
  induction k generalizing w with
  | zero => exact hat_one hn
  | succ k ih =>
    rw [wdP, hat_mul, hat_mul, h _ (hat_lt _ _), ih]
    have h1 : Y (wd Y k (w / 16) n) < 16777216 := by
      rw [← ih, ← h _ (hat_lt _ _)]
      exact hat_lt _ _
    rw [hat_pow (F := pN) (fun n hn => hat_P hn) _ h1]
    rfl

private lemma wdP_mem {K : Subgroup (Equiv.Perm V)} {y : Equiv.Perm V} (hP : P ∈ K) (hy : y ∈ K)
    (k w : ℕ) : wdP y k w ∈ K := by
  induction k generalizing w with
  | zero => exact K.one_mem
  | succ k ih => exact K.mul_mem (K.mul_mem (K.pow_mem hP _) hy) (ih _)

private lemma hat_comm {g h : Equiv.Perm V} (H : g * h = h * g) (n : ℕ) :
    hat g (hat h n) = hat h (hat g n) := by rw [← hat_mul, H, hat_mul]

private lemma C_mul_P : C * P = P ^ 5 * C := by
  refine eq_of_atoms (Aut.mul_mem C_mem P_mem) (Aut.mul_mem (Aut.pow_mem P_mem 5) C_mem) ?_ ?_
  all_goals
    rw [hat_mul, hat_mul, hat_P (by norm_num), hat_C (pN_lt _), hat_C (by norm_num),
      hat_pow (F := pN) (fun n hn => hat_P hn) _ (cN_lt (by norm_num))]
    decide +kernel

private lemma X_mul_C : X * C = C ^ 3 * X := by
  refine eq_of_atoms (Aut.mul_mem X_mem C_mem) (Aut.mul_mem (Aut.pow_mem C_mem 3) X_mem) ?_ ?_
  all_goals
    rw [hat_mul, hat_mul, hat_C (by norm_num), hat_X (cN_lt (by norm_num)), hat_X (by norm_num),
      hat_pow (F := cN) (fun n hn => hat_C hn) _ (xN_lt _)]
    decide +kernel

private lemma P_pow : P ^ 13 = 1 := hat_ext fun n hn => by
  rw [hat_pow (F := pN) (fun n hn => hat_P hn) _ hn, pN_iter n hn, hat_one hn]

private lemma C_pow : C ^ 4 = 1 := hat_ext fun n hn => by
  rw [hat_pow (F := cN) (fun n hn => hat_C hn) _ hn, cN_iter n hn, hat_one hn]

private lemma C_sq_ne : C ^ 2 ≠ 1 := by
  intro h
  have h1 : hat (C ^ 2) 2097152 = hat 1 2097152 := by rw [h]
  rw [hat_pow (F := cN) (fun n hn => hat_C hn) _ (by norm_num), hat_one (by norm_num)] at h1
  revert h1
  decide +kernel

private lemma orderOf_C : orderOf C = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one]; exact C_sq_ne) C_pow

private lemma odd_P : Odd (orderOf P) :=
  Odd.of_dvd_nat (by decide) (orderOf_dvd_of_pow_eq_one P_pow)

private lemma xor_left_cancel {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h1 := congrArg (fun n => a ^^^ n) h
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using h1

private lemma cN_def (n : ℕ) : cN n = n ^^^ n >>> 6 := rfl

/-- An element commuting with `c` commutes with the shift by six bits. -/
private lemma hat_shift {g : Equiv.Perm V} (hg : g ∈ Aut) (hc : g * C = C * g) {n : ℕ}
    (hn : n < 16777216) : hat g (Nat.shiftRight n 6) = Nat.shiftRight (hat g n) 6 := by
  have h1 := hat_comm hc n
  rw [hat_C hn, hat_C (hat_lt _ _), cN_def, cN_def, hg.xor] at h1
  exact xor_left_cancel h1

/-! ### Elements of odd order inverted by `c` -/

/-- Equality of the values of the quadratic form at the multiples of two vectors by powers of
`ω`. -/
private def sameQ (a b : ℕ) : Bool := chkQ (fun n => n) b a (tri .u [])

private lemma sameQ_of {a b : ℕ} (h1 : qf a = qf b) (h2 : qf (om a) = qf (om b))
    (h3 : qf (om (om a)) = qf (om (om b))) : sameQ a b = true := by
  simp only [sameQ, tri, chkQ, ev, h1, h2, h3, Nat.beq_refl, Bool.cond_true]

private lemma of_sameQ {a b : ℕ} (h : sameQ a b = true) :
    qf a = qf b ∧ qf (om a) = qf (om b) ∧ qf (om (om a)) = qf (om (om b)) := by
  obtain ⟨h1, h2⟩ := cond_split h
  obtain ⟨h2, h3⟩ := cond_split h2
  exact ⟨eq_of_beq' h1, eq_of_beq' h2, eq_of_beq' (cond_split h3).1⟩

private lemma chkB : all 12 (fun i => all 12 fun j =>
    cond (Nat.beq (bf (Nat.pow 2 i) (Nat.pow 2 j)) 0)
      (cond (Nat.beq (bf (om (Nat.pow 2 i)) (om (Nat.pow 2 j))) 0)
        (Nat.beq (bf (om (om (Nat.pow 2 i))) (om (om (Nat.pow 2 j)))) 0) false) false) = true := by
  decide +kernel

private lemma chkU : all 512 (fun a => sameQ a 0) = true := by decide +kernel

private lemma chkU' : all 8 (fun a => all 8 fun b =>
    cond (sameQ (Nat.mul 512 a) (Nat.mul 512 b)) (Nat.beq a b) true) = true := by
  decide +kernel

private lemma chkSq : all 512 (fun a => Nat.blt (mu a a) 8) = true := by decide +kernel

/-- Check whether `l = mu (8 * a) (8 * a)` for some `a < k`. -/
private def isSq (l : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => cond (Nat.beq (mu (Nat.mul 8 k) (Nat.mul 8 k)) l) true (isSq l k)

private lemma of_isSq {l k : ℕ} (h : isSq l k = true) : ∃ a < k, mu (8 * a) (8 * a) = l := by
  induction k with
  | zero => simp [isSq] at h
  | succ k ih =>
    rw [isSq] at h
    cases hk : Nat.beq (mu (Nat.mul 8 k) (Nat.mul 8 k)) l with
    | true => exact ⟨k, by omega, eq_of_beq' hk⟩
    | false =>
      rw [hk] at h
      obtain ⟨a, ha, ha'⟩ := ih h
      exact ⟨a, by omega, ha'⟩

private lemma chkSq' : all 8 (fun l => isSq l 8) = true := by decide +kernel

private lemma zero_xor' : XorHom fun _ => 0 := fun _ _ => (Nat.xor_self 0).symm

private lemma bf_zero {m n : ℕ} (hm : m < 4096) (hn : n < 4096) :
    bf m n = 0 ∧ bf (om m) (om n) = 0 ∧ bf (om (om m)) (om (om n)) = 0 := by
  have hc := fun i hi j hj => of_all (of_all chkB i hi) j hj
  have h2 := om_xor.comp om_xor
  refine ⟨?_, ?_, ?_⟩
  · exact ext_two (g := fun _ _ => 0) bf_xor_left bf_xor_right (fun _ => zero_xor')
      (fun _ => zero_xor') 12 (fun i hi j hj => eq_of_beq' (cond_split (hc i hi j hj)).1) m hm n hn
  · exact ext_two (f := fun m n => bf (om m) (om n)) (g := fun _ _ => 0)
      (fun n => (bf_xor_left (om n)).comp om_xor) (fun m => (bf_xor_right (om m)).comp om_xor)
      (fun _ => zero_xor') (fun _ => zero_xor') 12
      (fun i hi j hj => eq_of_beq' (cond_split (cond_split (hc i hi j hj)).2).1) m hm n hn
  · exact ext_two (f := fun m n => bf (om (om m)) (om (om n))) (g := fun _ _ => 0)
      (fun n => (bf_xor_left (om (om n))).comp h2) (fun m => (bf_xor_right (om (om m))).comp h2)
      (fun _ => zero_xor') (fun _ => zero_xor') 12
      (fun i hi j hj => eq_of_beq' (cond_split (cond_split (hc i hi j hj)).2).2) m hm n hn

private lemma qf_high {a : ℕ} (ha : a < 4096) : qf a = qf (512 * (a / 512)) ∧
    qf (om a) = qf (om (512 * (a / 512))) ∧
    qf (om (om a)) = qf (om (om (512 * (a / 512)))) := by
  have hs : a = 512 * (a / 512) ^^^ a % 512 := split_two_pow a 9
  have hlt : a % 512 < 512 := Nat.mod_lt _ (by norm_num)
  have hle : 512 * (a / 512) ≤ a := Nat.mul_div_le a 512
  generalize 512 * (a / 512) = m at hs hle ⊢
  generalize a % 512 = r at hs hlt
  subst hs
  obtain ⟨h1, h2, h3⟩ := bf_zero (m := m) (n := r) (by omega) (by omega)
  obtain ⟨z1, z2, z3⟩ := of_sameQ (of_all chkU r hlt)
  have hz : qf 0 = 0 := by decide +kernel
  rw [om_xor.zero, hz] at z2
  rw [om_xor.zero, om_xor.zero, hz] at z3
  rw [hz] at z1
  refine ⟨?_, ?_, ?_⟩
  · rw [qf_xor, h1, z1, Nat.xor_zero, Nat.xor_zero]
  · rw [om_xor, qf_xor, h2, z2, Nat.xor_zero, Nat.xor_zero]
  · rw [om_xor, om_xor, qf_xor, h3, z3, Nat.xor_zero, Nat.xor_zero]

/-- On vectors `< 4096` (those fixed by `c ^ 2`), the three quadratic-form evaluations
`qf v`, `qf (om v)`, and `qf (om (om v))` determine the upper three bits `v / 512`. -/
private lemma high_eq {a b : ℕ} (ha : a < 4096) (hb : b < 4096) (h1 : qf a = qf b)
    (h2 : qf (om a) = qf (om b)) (h3 : qf (om (om a)) = qf (om (om b))) :
    a / 512 = b / 512 := by
  obtain ⟨a1, a2, a3⟩ := qf_high ha
  obtain ⟨b1, b2, b3⟩ := qf_high hb
  have h := of_all (of_all chkU' (a / 512) (by omega)) (b / 512) (by omega)
  have hs : sameQ (Nat.mul 512 (a / 512)) (Nat.mul 512 (b / 512)) = true :=
    sameQ_of (a := 512 * (a / 512)) (b := 512 * (b / 512)) (a1.symm.trans (h1.trans b1))
      (a2.symm.trans (h2.trans b2)) (a3.symm.trans (h3.trans b3))
  rw [hs] at h
  exact eq_of_beq' h

private lemma xor_lt_of_div_eq {a b : ℕ} (h : a / 512 = b / 512) : a ^^^ b < 512 := by
  have h1 : (a ^^^ b) / 2 ^ 9 = a / 2 ^ 9 ^^^ b / 2 ^ 9 := Nat.xor_div_two_pow
  have h2 : a / 2 ^ 9 = b / 2 ^ 9 := h
  rw [h2, Nat.xor_self] at h1
  exact (Nat.div_eq_zero_iff_lt (by norm_num)).mp h1

private lemma xor_eq_left {a b c : ℕ} (h : a ^^^ b = c) : a = b ^^^ c := by
  rw [← h, Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- No nontrivial automorphism of odd order is inverted by `c`. -/
private lemma eq_one_of_inverted {y : Equiv.Perm V} (hy : y ∈ Aut) (hodd : Odd (orderOf y))
    (h : C * y * C⁻¹ = y⁻¹) : y = 1 := by
  have hyc : y * C * y = C := by
    have h1 : C * y = y⁻¹ * C := by rw [← h]; group
    rw [mul_assoc, h1, mul_inv_cancel_left]
  have hz : y * C ^ 2 = C ^ 2 * y := by
    have h1 : C * y = y⁻¹ * C := by rw [← h]; group
    have h2 : C * y⁻¹ = y * C := (eq_mul_inv_iff_mul_eq.mpr hyc).symm
    calc y * C ^ 2 = (y * C) * C := by rw [pow_two, mul_assoc]
      _ = C * (y⁻¹ * C) := by rw [← h2, mul_assoc]
      _ = C ^ 2 * y := by rw [← h1, pow_two, mul_assoc]
  -- a vector fixed by `y ^ 2` is fixed by `y`
  have hsq : ∀ n < 16777216, hat y (hat y n) = n → hat y n = n := by
    intro n hn h2
    obtain ⟨k, hk⟩ := hodd
    have h3 : hat ((y ^ 2) ^ k) n = n := by
      have : ∀ j, hat ((y ^ 2) ^ j) n = n := by
        intro j
        induction j with
        | zero => exact hat_one hn
        | succ j ih => rw [pow_succ', hat_mul, ih, pow_two, hat_mul, h2]
      exact this k
    have h4 : y ^ (2 * k + 1) = 1 := by rw [← hk]; exact pow_orderOf_eq_one y
    have h5 : hat (y ^ (2 * k + 1)) n = n := by rw [h4, hat_one hn]
    rwa [pow_succ', hat_mul, pow_mul, h3] at h5
  have hcyc : ∀ n < 16777216, hat y (cN (hat y n)) = cN n := by
    intro n hn
    rw [← hat_C (hat_lt _ _), ← hat_mul, ← hat_mul, hyc, hat_C hn]
  have hzN : ∀ n < 16777216, hat (C ^ 2) n = n ^^^ n >>> 12 := by
    intro n hn
    rw [hat_pow (F := cN) (fun n hn => hat_C hn) _ hn]
    change cN (cN n) = _
    rw [cN_def, cN_def, Nat.shiftRight_xor_distrib, ← Nat.shiftRight_add, Nat.xor_assoc,
      ← Nat.xor_assoc (n >>> 6) (n >>> 6), Nat.xor_self, Nat.zero_xor]
  have hsh : ∀ n < 16777216, hat y (n >>> 12) = hat y n >>> 12 := by
    intro n hn
    have h1 := hat_comm hz n
    rw [hzN n hn, hzN _ (hat_lt _ _), hy.xor] at h1
    exact xor_left_cancel h1
  have hU : ∀ n < 4096, hat y n < 4096 := by
    intro n hn
    have h1 := hsh n (by omega)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn,
      hy.xor.zero] at h1
    exact (Nat.div_eq_zero_iff_lt (by norm_num)).mp h1.symm
  have hU3 : ∀ n < 4096, hat y n ^^^ n < 512 := by
    intro n hn
    have hn' : n < 16777216 := by omega
    refine xor_lt_of_div_eq (high_eq (hU n hn) hn (hy.qf n hn') ?_ ?_)
    · rw [← hy.om n hn', hy.qf _ (om_lt n)]
    · rw [← hy.om n hn', ← hy.om _ (om_lt n), hy.qf _ (om_lt _)]
  have hV3 : ∀ n < 512, hat y n < 512 := by
    intro n hn
    have h1 := hU3 n (by omega)
    have h2 : hat y n = hat y n ^^^ n ^^^ n := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [h2]
    exact Nat.xor_lt_two_pow (n := 9) h1 hn
  have hsmall : ∀ n < 64, cN n = n := by
    intro n hn
    rw [cN_def, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn, Nat.xor_zero]
  -- step 1: vectors below 8
  have h8 : ∀ n < 8, hat y n = n := by
    intro n hn
    obtain ⟨a, ha, ha2⟩ := of_isSq (of_all chkSq' n hn)
    have h1 : hat y n < 8 := by
      rw [← ha2, hy.mu _ (by omega) _ (by omega)]
      exact Nat.le_of_ble_eq_true (of_all chkSq _ (hV3 _ (by omega)))
    apply hsq n (by omega)
    have h2 := hcyc n (by omega)
    rwa [hsmall _ (by omega), hsmall _ (by omega)] at h2
  -- step 2: vectors below 512
  have h512 : ∀ n < 512, hat y n = n := by
    intro n hn
    have h1 := hcyc n (by omega)
    have h2 : ∀ m < 512, m >>> 6 < 8 := by
      intro m hm
      rw [Nat.shiftRight_eq_div_pow]
      omega
    have h3 := h2 _ (hV3 n hn)
    have h4 := h2 n hn
    rw [cN_def, cN_def, hy.xor, h8 _ h3] at h1
    set l := hat y n >>> 6 ^^^ (n ^^^ n >>> 6) ^^^ n with hl
    have h5 : hat y (hat y n) = l ^^^ n := by
      rw [xor_eq_left h1, hl, Nat.xor_assoc _ n n, Nat.xor_self, Nat.xor_zero]
    have h6 : l < 8 := by
      have : l = hat y n >>> 6 ^^^ n >>> 6 := by
        rw [hl, Nat.xor_assoc, Nat.xor_comm n, Nat.xor_assoc (n >>> 6), Nat.xor_self,
          Nat.xor_zero]
      rw [this]
      exact Nat.xor_lt_two_pow (n := 3) h3 h4
    have h7 : hat y (hat y (hat y (hat y n))) = n := by
      rw [h5, hy.xor, hy.xor, h8 l h6, h8 l h6, h5, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    apply hsq n (by omega)
    apply (hat_inv (g := y) (hat_lt _ _)).symm.trans
    have h8' : hat y (hat y (hat y n)) = hat y n := by
      have h9 : hat (y ^ 2) (hat (y ^ 2) n) = n := by
        rw [pow_two, hat_mul, hat_mul]
        exact h7
      obtain ⟨k, hk⟩ := hodd
      -- `y ^ 2` has odd order as well
      have h10 : ∀ j, hat ((y ^ 2) ^ (2 * j)) n = n := by
        intro j
        induction j with
        | zero => exact hat_one (by omega)
        | succ j ih =>
          rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, hat_mul, pow_two (y ^ 2), hat_mul,
            h9, ih]
      have h11 : (y ^ 2) ^ (2 * k + 1) = 1 := by
        rw [← hk, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      have h12 : hat ((y ^ 2) ^ (2 * k + 1)) n = n := by rw [h11, hat_one (by omega)]
      rw [pow_succ', hat_mul, h10, pow_two, hat_mul] at h12
      rw [h12]
    rw [h8', hat_inv (by omega)]
  -- step 3: vectors below 4096
  have h4096 : ∀ n < 4096, hat y n = n := by
    intro n hn
    apply hsq n (by omega)
    have h1 := h512 _ (hU3 n hn)
    rw [hy.xor] at h1
    have h2 : hat y (hat y n) = hat y n ^^^ (hat y n ^^^ n) := xor_eq_left h1
    rw [h2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  -- step 4: all vectors
  refine hat_ext fun n hn => ?_
  rw [hat_one hn]
  apply hsq n hn
  have h1 : hat y n ^^^ n < 4096 := by
    have h2 := hsh n hn
    have h3 : n >>> 12 < 4096 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [h4096 _ h3, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h2
    have h4 : (hat y n ^^^ n) / 2 ^ 12 = hat y n / 2 ^ 12 ^^^ n / 2 ^ 12 := Nat.xor_div_two_pow
    rw [← h2, Nat.xor_self] at h4
    exact (Nat.div_eq_zero_iff_lt (by norm_num)).mp h4
  have h5 := h4096 _ h1
  rw [hy.xor] at h5
  have h6 : hat y (hat y n) = hat y n ^^^ (hat y n ^^^ n) := xor_eq_left h5
  rw [h6, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! ### Automorphisms commuting with `p` -/

/-- Four images under powers of `p`, with their multiples by powers of `ω`. -/
private def esPow (e : Ex) (l : List Ex) : List Ex :=
  tri e (tri e.t (tri e.t.t (tri e.t.t.t l)))

/-- Expressions in one vector, with unary operation `p`. -/
private def esP : List Ex := esPow .u (esPow (.m .u .u) [])

private lemma chkP : chkBasis pN 138587 138587 esP tab.WP = true := by decide +kernel

/-- A polynomial in `p`, with coefficients polynomials in `ω`, applied to a vector. -/
private def exH : Ex :=
  .s .u (.s (.s (.t .u) (.o (.t .u))) (.s (.s (.t (.t .u)) (.s (.o (.t (.t .u)))
    (.o (.o (.t (.t .u)))))) (.s (.s (.t (.t (.t .u))) (.o (.t (.t (.t .u)))))
      (.t (.t (.t (.t .u)))))))

/-- The value of `exH` as a map of natural numbers. -/
private def hN (n : ℕ) : ℕ := ev pN n n exH

/-- Expressions without products. -/
private def lin : Ex → Bool
  | .u => true
  | .v => true
  | .o e => lin e
  | .t e => lin e
  | .s e f => cond (lin e) (lin f) false
  | .m _ _ => false

private lemma ev_xor {T : ℕ → ℕ} (hT : XorHom T) (a a' b b' : ℕ) {e : Ex} (he : lin e = true) :
    ev T (a ^^^ a') (b ^^^ b') e = ev T a b e ^^^ ev T a' b' e := by
  induction e with
  | u => rfl
  | v => rfl
  | o e ih => rw [ev, ih he, om_xor, ev, ev]
  | t e ih => rw [ev, ih he, hT, ev, ev]
  | s e f ih ih' =>
    obtain ⟨h1, h2⟩ := cond_split he
    change ev T _ _ e ^^^ ev T _ _ f =
      (ev T a b e ^^^ ev T a b f) ^^^ (ev T a' b' e ^^^ ev T a' b' f)
    rw [ih h1, ih' h2]
    ac_rfl
  | m e f => simp [lin] at he

private lemma hN_xor : XorHom hN := fun m n => ev_xor pN_xor m n m n (e := exH) rfl

private lemma chkH : all 24 (fun i => Nat.beq (hN (Nat.pow 2 i))
    (mv 16777216 24 (evs pN 138587 138587 esP) (mv 4096 24 tab.K (Nat.pow 2 i)))) = true := by
  decide +kernel

private lemma hN_eq : ∀ n < 16777216, hN n =
    mv 16777216 24 (evs pN 138587 138587 esP) (mv 4096 24 tab.K n) :=
  ext_of_two_pow hN_xor ((mv_xor_right _ _ _).comp (mv_xor_right _ _ _)) 24 fun i hi =>
    eq_of_beq' (of_all chkH i hi)

/-- Expressions testing the images of `138587` under automorphisms commuting with `p`. -/
private def esQP : List Ex :=
  tri .u [.s .u (.t .u), .s .u (.o (.t .u)), .s .u (.o (.o (.t .u))),
    .s (.m .u .u) (.o (.o (.t .u))), .s (.m .u .u) (.t (.t .u))]

/-- The vector with coordinates `k` with respect to the values of `esP` at `138587`. -/
private def vecP (k : ℕ) : ℕ := mv 16777216 24 (evs pN 138587 138587 esP) k

/-- Check that `v` is one of the first `k` images of `138587` under powers of `p`. -/
private def isPow (v : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => cond (Nat.beq (iter pN k 138587) v) true (isPow v k)

private lemma of_isPow {v k : ℕ} (h : isPow v k = true) : ∃ i, iter pN i 138587 = v := by
  induction k with
  | zero => simp [isPow] at h
  | succ k ih =>
    rw [isPow] at h
    cases hk : Nat.beq (iter pN k 138587) v with
    | true => exact ⟨k, eq_of_beq' hk⟩
    | false =>
      rw [hk] at h
      exact ih h

/-- Check that the vector with coordinates `k` is the image of `138587` under a power of `p` if it
passes the tests for an image under an automorphism commuting with `p`. -/
private def searchP (k : ℕ) : Bool :=
  cond (chkQ pN 138587 (vecP k) esQP) (isPow (vecP k) 13) true

private lemma searchP_0 : allMod 1024 4 0 searchP = true := by decide +kernel

private lemma searchP_1 : allMod 1024 4 1 searchP = true := by decide +kernel

private lemma searchP_2 : allMod 1024 4 2 searchP = true := by decide +kernel

private lemma searchP_3 : allMod 1024 4 3 searchP = true := by decide +kernel

private lemma searchP_true {j : ℕ} (hj : j < 4) : allMod 1024 4 j searchP = true := by
  interval_cases j
  exacts [searchP_0, searchP_1, searchP_2, searchP_3]

private lemma nbeq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by rw [h, Nat.beq_refl]

private lemma mem_zpowers_P {y : Equiv.Perm V} (hy : y ∈ Aut) (h : Commute y P) :
    y ∈ zpowers P := by
  have hT : ∀ n < 16777216, pN n < 16777216 := fun n _ => pN_lt n
  have hyp : ∀ n < 16777216, hat y (pN n) = pN (hat y n) := by
    intro n hn
    have h1 := hat_comm (g := y) (h := P) h n
    rwa [hat_P hn, hat_P (hat_lt _ _)] at h1
  have h1 : hat y 138587 = vecP (mv 4096 24 tab.K (hat y 1)) := by
    have hv : ev pN 1 1 exH = 138587 := by decide +kernel
    rw [vecP, ← hN_eq _ (hat_lt _ _), hN, ← ev_map hT hy hyp (by norm_num) (by norm_num), hv]
  have h2 : mv 4096 24 tab.K (hat y 1) < 4096 := mv_lt 12 _ _ _
  have hlt : 138587 < 16777216 := by norm_num
  have h3 := of_allMod (k := 1024) (by norm_num) (fun j hj => searchP_true hj) h2
  rw [searchP, ← h1, chkQ_hat hT hy hyp hlt] at h3
  obtain ⟨i, hi⟩ := of_isPow h3
  have hPi : hat (P ^ i) 138587 = hat y 138587 := by
    rw [hat_pow (F := pN) (fun n hn => hat_P hn) _ hlt, hi]
  have h4 : y = P ^ i := by
    refine eq_of_basis hT hlt hlt chkP hy (Aut.pow_mem P_mem i) hyp ?_ hPi.symm hPi.symm
    intro n hn
    have h5 := hat_comm (g := P ^ i) (h := P) (Commute.pow_self P i) n
    rwa [hat_P hn, hat_P (hat_lt _ _)] at h5
  rw [h4]
  exact pow_mem (mem_zpowers P) i

/-! ### Automorphisms commuting with `c` -/

/-- The shift by six bits, which is `c + 1`. -/
private def sh (n : ℕ) : ℕ := Nat.shiftRight n 6

/-- Expressions in one vector, with unary operation the shift by six bits. -/
private def esC : List Ex :=
  tri (.t (.t (.t (.m .u .u)))) (tri (.t (.t (.t .u))) (tri (.t (.t (.m .u .u)))
    (tri (.t (.t .u)) (tri (.t (.m .u .u)) (tri (.t .u) (tri (.m .u .u) (tri .u [])))))))

private lemma chkC : all 24 (fun i => Nat.beq
    (mv 16777216 24 (evs sh 2097152 2097152 esC) (Nat.pow 2 i)) (Nat.pow 2 i)) = true := by
  decide +kernel

/-- Test for the image of `512` under an automorphism commuting with `c`. -/
private def test2 (t : ℕ) : Bool :=
  cond (chkQ sh 512 t (tri .u [])) (Nat.beq (mu t t) (Nat.xor (om t) (mu (sh t) (sh t)))) false

/-- Expressions testing the images of vectors under automorphisms commuting with `c`. -/
private def esQC : List Ex :=
  tri .u [.s (.m .u .u) (.o (.o (.t .u))), .s (.m .u .u) .u, .s (.m .u .u) (.t .u),
    .s (.m .u .u) (.o (.t .u))]

/-- Check, on the two generating vectors, that the word coded by `e` in `p`, `Y` and `c` is `x`. -/
private def ckWord (Y : ℕ → ℕ) (e : ℕ) : Bool :=
  cond (Nat.beq (wd Y (Nat.mod e 16) (Nat.div e 4096) (iter pN (Nat.mod (Nat.div e 16) 16)
    (iter cN (Nat.mod (Nat.div e 256) 16) 2097152))) (xN 2097152))
  (Nat.beq (wd Y (Nat.mod e 16) (Nat.div e 4096) (iter pN (Nat.mod (Nat.div e 16) 16)
    (iter cN (Nat.mod (Nat.div e 256) 16) 8))) (xN 8)) false

/-- Check that `v` is one of the first `k` images of `2 ^ 21` under powers of `c`. -/
private def isPowC (v : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => cond (Nat.beq (iter cN k 2097152) v) true (isPowC v k)

/-- Look up `v` in a table and check the two words found there. -/
private def good (v : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (v', e, e') :: l => cond (Nat.beq v' v)
      (cond (cond (Nat.beq e 0) (isPowC v 4) (ckWord (mv 16777216 24 (evs sh v v esC)) e))
        (ckWord (fun n => xN (mv 16777216 24 (evs sh v v esC) n)) e') false)
      (good v l)

/-- Check `f v` for the vectors `v` with `sh v = a` which pass the tests for an image of `r` under
an automorphism commuting with `c`. -/
private def lift (r : ℕ) (f : ℕ → Bool) (a : ℕ) : Bool :=
  all 64 fun d => cond (chkQ sh r (Nat.add (Nat.mul 64 a) d) esQC)
    (f (Nat.add (Nat.mul 64 a) d)) true

/-- The search for the images of `2 ^ 21` with leading twelve bits `a` under the automorphisms
commuting with `c`. -/
private def searchC (a : ℕ) : Bool :=
  cond (test2 a) (lift 32768 (lift 2097152 fun v => good v tab.C) a) true

private lemma searchC_0 : allMod 512 8 0 searchC = true := by decide +kernel

private lemma searchC_1 : allMod 512 8 1 searchC = true := by decide +kernel

private lemma searchC_2 : allMod 512 8 2 searchC = true := by decide +kernel

private lemma searchC_3 : allMod 512 8 3 searchC = true := by decide +kernel

private lemma searchC_4 : allMod 512 8 4 searchC = true := by decide +kernel

private lemma searchC_5 : allMod 512 8 5 searchC = true := by decide +kernel

private lemma searchC_6 : allMod 512 8 6 searchC = true := by decide +kernel

private lemma searchC_7 : allMod 512 8 7 searchC = true := by decide +kernel

private lemma searchC_true {j : ℕ} (hj : j < 8) : allMod 512 8 j searchC = true := by
  interval_cases j
  exacts [searchC_0, searchC_1, searchC_2, searchC_3, searchC_4, searchC_5, searchC_6, searchC_7]

private lemma of_isPowC {v k : ℕ} (h : isPowC v k = true) : ∃ i, iter cN i 2097152 = v := by
  induction k with
  | zero => simp [isPowC] at h
  | succ k ih =>
    rw [isPowC] at h
    cases hk : Nat.beq (iter cN k 2097152) v with
    | true => exact ⟨k, eq_of_beq' hk⟩
    | false =>
      rw [hk] at h
      exact ih h

private lemma cond_true_of {a b : Bool} (h : cond a b true = true) (ha : a = true) : b = true := by
  rw [ha] at h
  exact h

private lemma of_good {v : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : good v l = true) :
    ((∃ i, iter cN i 2097152 = v) ∨
      ∃ e, ckWord (mv 16777216 24 (evs sh v v esC)) e = true) ∧
    ∃ e, ckWord (fun n => xN (mv 16777216 24 (evs sh v v esC) n)) e = true := by
  induction l with
  | nil => simp [good] at h
  | cons a l ih =>
    obtain ⟨v', e, e'⟩ := a
    rw [good] at h
    cases hv : Nat.beq v' v with
    | false =>
      rw [hv] at h
      exact ih h
    | true =>
      rw [hv] at h
      obtain ⟨h1, h2⟩ := cond_split (show cond _ _ false = true from h)
      refine ⟨?_, e', h2⟩
      cases he : Nat.beq e 0 with
      | true =>
        rw [he] at h1
        exact Or.inl (of_isPowC h1)
      | false =>
        rw [he] at h1
        exact Or.inr ⟨e, h1⟩

private lemma sh_lt : ∀ n < 16777216, sh n < 16777216 := fun n hn =>
  lt_of_le_of_lt (Nat.shiftRight_le n 6) hn

private lemma of_lift {s : Equiv.Perm V} (hs : s ∈ Aut)
    (hsh : ∀ n < 16777216, hat s (sh n) = sh (hat s n)) {r v : ℕ} (hr : r < 16777216)
    (hv : hat s r = v) {f : ℕ → Bool} (h : lift r f (sh v) = true) : f v = true := by
  have h1 := of_all h (v % 64) (Nat.mod_lt _ (by norm_num))
  have h2 : sh v = v / 64 := Nat.shiftRight_eq_div_pow _ 6
  have h3 : Nat.add (Nat.mul 64 (sh v)) (v % 64) = v := by rw [h2]; exact Nat.div_add_mod _ _
  simp only [h3] at h1
  exact cond_true_of h1 (by rw [← hv]; exact chkQ_hat sh_lt hs hsh hr _)

private lemma X_mem_of_ckWord {K : Subgroup (Equiv.Perm V)} (hK : K ≤ Aut) (hP : P ∈ K) (hC : C ∈ K)
    {y : Equiv.Perm V} (hy : y ∈ K) {Y : ℕ → ℕ} (h : ∀ n < 16777216, hat y n = Y n) {e : ℕ}
    (he : ckWord Y e = true) : X ∈ K := by
  obtain ⟨h1, h2⟩ := cond_split he
  have key : ∀ n < 16777216, wd Y (e % 16) (e / 4096)
      (iter pN (e / 16 % 16) (iter cN (e / 256 % 16) n)) =
      hat (wdP y (e % 16) (e / 4096) * (P ^ (e / 16 % 16) * C ^ (e / 256 % 16))) n := by
    intro n hn
    have c1 := hat_pow (F := cN) (fun n hn => hat_C hn) (e / 256 % 16) hn
    have p1 := hat_pow (F := pN) (fun n hn => hat_P hn) (e / 16 % 16)
      (n := iter cN (e / 256 % 16) n) (by rw [← c1]; exact hat_lt _ _)
    rw [hat_mul, hat_mul, c1, p1, hat_wdP h _ _ (by rw [← p1]; exact hat_lt _ _)]
  have hm : wdP y (e % 16) (e / 4096) * (P ^ (e / 16 % 16) * C ^ (e / 256 % 16)) ∈ K :=
    K.mul_mem (wdP_mem hP hy _ _) (K.mul_mem (K.pow_mem hP _) (K.pow_mem hC _))
  have hX : X = wdP y (e % 16) (e / 4096) * (P ^ (e / 16 % 16) * C ^ (e / 256 % 16)) := by
    refine eq_of_atoms X_mem (hK hm) ?_ ?_
    · rw [← key _ (by norm_num), hat_X (by norm_num)]
      exact (eq_of_beq' h1).symm
    · rw [← key _ (by norm_num), hat_X (by norm_num)]
      exact (eq_of_beq' h2).symm
  rw [hX]
  exact hm

/-- An automorphism `s` commuting with `c` is a power of `c` or generates `x` together with `p` and
`c`; in both cases `x * s` generates `x` together with `p` and `c`. -/
private lemma commute_C {s : Equiv.Perm V} (hs : s ∈ Aut) (hc : s * C = C * s) :
    (s ∈ zpowers C ∨ ∀ K : Subgroup (Equiv.Perm V), K ≤ Aut → P ∈ K → C ∈ K → s ∈ K → X ∈ K) ∧
      ∀ K : Subgroup (Equiv.Perm V), K ≤ Aut → P ∈ K → C ∈ K → X * s ∈ K → X ∈ K := by
  have hsh : ∀ n < 16777216, hat s (sh n) = sh (hat s n) := fun n hn => hat_shift hs hc hn
  have t2 : test2 (hat s 512) = true := by
    have h512 : 512 < 16777216 := by norm_num
    have h8 := sh_lt 512 h512
    have h1 : mu 512 512 = Nat.xor (om 512) (mu (sh 512) (sh 512)) := by decide +kernel
    have h2 : Nat.beq (mu (hat s 512) (hat s 512)) (Nat.xor (om (hat s 512))
        (mu (sh (hat s 512)) (sh (hat s 512)))) = true := by
      have h3 : ∀ m n, Nat.xor (hat s m) (hat s n) = hat s (Nat.xor m n) := fun m n =>
        (hs.xor m n).symm
      apply nbeq_of_eq
      rw [← hsh _ h512, ← hs.mu _ h512 _ h512, ← hs.mu _ h8 _ h8, ← hs.om _ h512, h3, ← h1]
    rw [test2, chkQ_hat sh_lt hs hsh h512, h2]
    rfl
  set v := hat s 2097152 with hv
  have s1 : hat s 32768 = sh v := hsh 2097152 (by norm_num)
  have s2 : hat s 512 = sh (sh v) := by rw [← s1, ← hsh _ (by norm_num)]; rfl
  have hlt : sh (sh v) < 8 * 512 := by
    have h0 : v < 16777216 := hat_lt _ _
    have h1 : sh v = v / 64 := Nat.shiftRight_eq_div_pow _ 6
    have h2 : sh (sh v) = sh v / 64 := Nat.shiftRight_eq_div_pow _ 6
    omega
  have g1 := cond_true_of (of_allMod (by norm_num) (fun j hj => searchC_true hj) hlt)
    (by rw [← s2]; exact t2)
  have g2 := of_lift hs hsh (by norm_num) s1 g1
  obtain ⟨h1, e', h2⟩ := of_good (of_lift hs hsh (by norm_num) hv.symm g2)
  have hrep : ∀ n < 16777216, hat s n = mv 16777216 24 (evs sh v v esC) n := by
    intro n hn
    rw [hv, ← evs_map sh_lt hs hsh (by norm_num) (by norm_num)]
    congr 1
    exact (ext_of_two_pow (mv_xor_right _ _ _) id_xor 24
      (fun i hi => eq_of_beq' (of_all chkC i hi)) n hn).symm
  refine ⟨?_, fun K hK hP hC hsK => ?_⟩
  · rcases h1 with ⟨i, hi⟩ | ⟨e, he⟩
    · left
      have hCi : hat (C ^ i) 2097152 = v := by
        rw [hat_pow (F := cN) (fun n hn => hat_C hn) _ (by norm_num), hi]
      have h4 : s = C ^ i := by
        refine hat_ext fun n hn => ?_
        have h5 : (C ^ i) * C = C * C ^ i := (Commute.pow_self C i)
        have hm := Aut.pow_mem C_mem i
        have h6 : hat (C ^ i) n = mv 16777216 24 (evs sh v v esC) n := by
          rw [← hCi, ← evs_map sh_lt hm (fun n hn => hat_shift hm h5 hn) (by norm_num)
            (by norm_num)]
          congr 1
          exact (ext_of_two_pow (mv_xor_right _ _ _) id_xor 24
            (fun i hi => eq_of_beq' (of_all chkC i hi)) n hn).symm
        rw [hrep n hn, h6]
      rw [h4]
      exact pow_mem (mem_zpowers C) i
    · exact Or.inr fun K hK hP hC hsK => X_mem_of_ckWord hK hP hC hsK hrep he
  · refine X_mem_of_ckWord hK hP hC hsK (fun n hn => ?_) h2
    rw [hat_mul, hat_X (hat_lt _ _), hrep n hn]

/-! ### The conjugating words -/

/-- Check `x * p ^ j * c ^ i * k = k * p ^ a * c ^ b` at the vector `v`, where `k` is the word in
`p` and `x` coded by `e`. -/
private def ckConj (i j e v : ℕ) : Bool :=
  Nat.beq (xN (iter pN j (iter cN i (wd xN (Nat.mod e 16) (Nat.div e 4096) v))))
    (wd xN (Nat.mod e 16) (Nat.div e 4096) (iter pN (Nat.mod (Nat.div e 16) 16)
      (iter cN (Nat.mod (Nat.div e 256) 16) v)))

/-- The entry of a list at a position, with default `0`. -/
private def entry : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k + 1 => entry l k

/-- The check of the conjugating words for the elements `x * p ^ j * c ^ i` with fixed `i`. -/
private def chkConj (i : ℕ) : Bool :=
  all 13 fun j => cond (ckConj i j (entry tab.J (Nat.add (Nat.mul 13 i) j)) 2097152)
    (ckConj i j (entry tab.J (Nat.add (Nat.mul 13 i) j)) 8) false

private lemma chkConj_0 : chkConj 0 = true := by decide +kernel

private lemma chkConj_1 : chkConj 1 = true := by decide +kernel

private lemma chkConj_2 : chkConj 2 = true := by decide +kernel

private lemma chkConj_3 : chkConj 3 = true := by decide +kernel

private lemma chkConj_true {i : ℕ} (hi : i < 4) : chkConj i = true := by
  interval_cases i
  exacts [chkConj_0, chkConj_1, chkConj_2, chkConj_3]

private lemma hat_P_pow (k : ℕ) {n : ℕ} (hn : n < 16777216) : hat (P ^ k) n = iter pN k n :=
  hat_pow (fun _ hn => hat_P hn) k hn

private lemma hat_C_pow (k : ℕ) {n : ℕ} (hn : n < 16777216) : hat (C ^ k) n = iter cN k n :=
  hat_pow (fun _ hn => hat_C hn) k hn

/-- Every element of the coset `x * ⟨p, c⟩` is conjugate, by a word in `p` and `x`, to an element of
`⟨p, c⟩`. -/
private lemma exists_conj {i j : ℕ} (hi : i < 4) (hj : j < 13) :
    ∃ n w a b : ℕ, X * P ^ j * C ^ i * wdP X n w = wdP X n w * (P ^ a * C ^ b) := by
  obtain ⟨h1, h2⟩ := cond_split (of_all (chkConj_true hi) j hj)
  generalize entry tab.J (Nat.add (Nat.mul 13 i) j) = e at h1 h2
  refine ⟨e % 16, e / 4096, e / 16 % 16, e / 256 % 16, ?_⟩
  have hW : wdP X (e % 16) (e / 4096) ∈ Aut := wdP_mem P_mem X_mem _ _
  have key : ∀ n < 16777216, ckConj i j e n = true →
      hat (X * P ^ j * C ^ i * wdP X (e % 16) (e / 4096)) n =
        hat (wdP X (e % 16) (e / 4096) * (P ^ (e / 16 % 16) * C ^ (e / 256 % 16))) n := by
    intro n hn h
    have w1 : ∀ m < 16777216, hat (wdP X (e % 16) (e / 4096)) m = wd xN (e % 16) (e / 4096) m :=
      fun m hm => hat_wdP (fun _ hn => hat_X hn) _ _ hm
    have e1 : hat (X * P ^ j * C ^ i * wdP X (e % 16) (e / 4096)) n =
        xN (iter pN j (iter cN i (wd xN (e % 16) (e / 4096) n))) := by
      rw [hat_mul, hat_mul, hat_mul, hat_X (hat_lt _ _), hat_P_pow _ (hat_lt _ _),
        hat_C_pow _ (hat_lt _ _), w1 n hn]
    have e2 : hat (wdP X (e % 16) (e / 4096) * (P ^ (e / 16 % 16) * C ^ (e / 256 % 16))) n =
        wd xN (e % 16) (e / 4096) (iter pN (e / 16 % 16) (iter cN (e / 256 % 16) n)) := by
      rw [hat_mul, w1 _ (hat_lt _ _), hat_mul, hat_P_pow _ (hat_lt _ _), hat_C_pow _ hn]
    rw [e1, e2]
    exact eq_of_beq' h
  exact eq_of_atoms
    (Aut.mul_mem (Aut.mul_mem (Aut.mul_mem X_mem (Aut.pow_mem P_mem _)) (Aut.pow_mem C_mem _)) hW)
    (Aut.mul_mem hW (Aut.mul_mem (Aut.pow_mem P_mem _) (Aut.pow_mem C_mem _)))
    (key _ (by norm_num) h1) (key _ (by norm_num) h2)

/-! ### The group and its maximal subgroup -/

/-- The subgroup generated by `p` and `c`. -/
private noncomputable def H : Subgroup (Equiv.Perm V) := closure {P, C}

/-- The group generated by `p`, `c` and `x`. -/
private noncomputable def G : Subgroup (Equiv.Perm V) := closure {P, C, X}

private lemma P_mem_H : P ∈ H := subset_closure (by simp)

private lemma C_mem_H : C ∈ H := subset_closure (by simp)

private lemma P_mem_G : P ∈ G := subset_closure (by simp)

private lemma C_mem_G : C ∈ G := subset_closure (by simp)

private lemma X_mem_G : X ∈ G := subset_closure (by simp)

private lemma H_le_G : H ≤ G := by
  rw [H, closure_le]
  rintro g (rfl | rfl)
  exacts [P_mem_G, C_mem_G]

private lemma G_le_Aut : G ≤ Aut := by
  rw [G, closure_le]
  rintro g (rfl | rfl | rfl)
  exacts [P_mem, C_mem, X_mem]

private lemma C_mul_P_pow (j : ℕ) : C * P ^ j = P ^ (5 * j) * C := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, C_mul_P, ← mul_assoc, ← pow_add, Nat.mul_succ]

private lemma mem_H {h : Equiv.Perm V} (hh : h ∈ H) :
    ∃ i < 4, ∃ j < 13, h = P ^ j * C ^ i := by
  have key : ∃ i j : ℕ, h = P ^ j * C ^ i := by
    refine closure_induction_left (p := fun h _ => ∃ i j : ℕ, h = P ^ j * C ^ i) ⟨0, 0, by simp⟩
      ?_ ?_ hh
    · rintro g (rfl | rfl) y _ ⟨i, j, rfl⟩
      · exact ⟨i, j + 1, by rw [pow_succ', mul_assoc]⟩
      · exact ⟨i + 1, 5 * j, by rw [← mul_assoc, C_mul_P_pow, mul_assoc, ← pow_succ']⟩
    · have hP : P⁻¹ = P ^ 12 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', P_pow]
      have hC : C⁻¹ = C ^ 3 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', C_pow]
      rintro g (rfl | rfl) y _ ⟨i, j, rfl⟩
      · exact ⟨i, 12 + j, by rw [hP, pow_add, mul_assoc]⟩
      · have h3 : C ^ 3 * P ^ j = P ^ (5 * (5 * (5 * j))) * C ^ 3 := by
          calc C ^ 3 * P ^ j = C * (C * (C * P ^ j)) := by
                simp only [pow_succ, pow_zero, one_mul, mul_assoc]
            _ = P ^ (5 * (5 * (5 * j))) * C ^ 3 := by
                rw [C_mul_P_pow, ← mul_assoc C (P ^ _) C, C_mul_P_pow, mul_assoc (P ^ _) C C,
                  ← mul_assoc C (P ^ _), C_mul_P_pow]
                simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        exact ⟨3 + i, 5 * (5 * (5 * j)), by
          rw [hC, ← mul_assoc, h3, pow_add, mul_assoc]⟩
  obtain ⟨i, j, rfl⟩ := key
  refine ⟨i % 4, Nat.mod_lt _ (by norm_num), j % 13, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [← pow_eq_pow_mod j P_pow, ← pow_eq_pow_mod i C_pow]

private lemma C_inv : C⁻¹ = C ^ 3 := by
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', C_pow]

private lemma X_notMem_H : X ∉ H := by
  intro h
  -- otherwise `x` normalizes `⟨c⟩` inside `H`, and `x = p ^ j * c ^ i`
  obtain ⟨i, hi, j, hj, h1⟩ := mem_H h
  have h2 : hat X 2097152 = hat (P ^ j * C ^ i) 2097152 := by rw [h1]
  rw [hat_X (by norm_num), hat_mul, hat_P_pow _ (hat_lt _ _), hat_C_pow _ (by norm_num)] at h2
  have h3 : all 4 (fun i => all 13 fun j => cond (Nat.beq (xN 2097152)
      (iter pN j (iter cN i 2097152))) false true) = true := by decide +kernel
  have h4 := of_all (of_all h3 i hi) j hj
  rw [nbeq_of_eq h2] at h4
  simp at h4

/-- A group between `⟨p, c⟩` and `⟨p, c, x⟩` is one of these two. -/
private lemma eq_or_eq {K : Subgroup (Equiv.Perm V)} (h1 : H ≤ K) (h2 : K ≤ G) :
    K = H ∨ K = G := by
  have hK : K ≤ Aut := h2.trans G_le_Aut
  have hP := h1 P_mem_H
  have hC := h1 C_mem_H
  by_cases hX : X ∈ K
  · right
    refine le_antisymm h2 ?_
    rw [G, closure_le]
    rintro g (rfl | rfl | rfl)
    exacts [hP, hC, hX]
  left
  refine le_antisymm ?_ h1
  have hc : orderOf (⟨C, hC⟩ : K) = 4 := by rw [Subgroup.orderOf_mk, orderOf_C]
  have hp : Odd (orderOf (⟨P, hP⟩ : K)) := by rw [Subgroup.orderOf_mk]; exact odd_P
  have htop := closure_pair_eq_top (⟨C, hC⟩ : K) ⟨P, hP⟩ hc hp ?_ ?_ ?_
  · intro g hg
    have h3 : (⟨g, hg⟩ : K) ∈ closure {(⟨P, hP⟩ : K), ⟨C, hC⟩} := by rw [htop]; exact mem_top _
    have h4 := mem_map_of_mem K.subtype h3
    rw [MonoidHom.map_closure, Set.image_pair] at h4
    exact h4
  · rintro ⟨y, hy⟩ h
    have hyz : y ∈ zpowers C := by
      rcases h with h | h
      · have h3 : y * C * y⁻¹ = C := congrArg Subtype.val h
        have h4 : y * C = C * y := by rwa [mul_inv_eq_iff_eq_mul] at h3
        rcases (commute_C (hK hy) h4).1 with h5 | h5
        · exact h5
        · exact absurd (h5 K hK hP hC hy) hX
      · exfalso
        have h3 : y * C * y⁻¹ = C⁻¹ := congrArg Subtype.val h
        have h4 : y * C = C ^ 3 * y := by
          rw [mul_inv_eq_iff_eq_mul] at h3
          rw [h3, C_inv]
        have h5 : (X⁻¹ * y) * C = C * (X⁻¹ * y) := by
          have h6 : X⁻¹ * C ^ 3 = C * X⁻¹ := by
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, X_mul_C, mul_inv_cancel_right]
          rw [mul_assoc, h4, ← mul_assoc, h6, mul_assoc]
        apply hX
        refine (commute_C (Aut.mul_mem (Aut.inv_mem X_mem) (hK hy)) h5).2 K hK hP hC ?_
        rwa [mul_inv_cancel_left]
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hyz
    exact mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩
  · rintro ⟨y, hy⟩ hodd h
    rw [Subgroup.orderOf_mk] at hodd
    exact Subtype.ext (eq_one_of_inverted (hK hy) hodd (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩ _ h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp
      (mem_zpowers_P (hK hy) (congrArg Subtype.val h : y * P = P * y))
    exact mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩

/-- The point stabilizer, as a subgroup of `G`. -/
private noncomputable def S : Subgroup G := H.subgroupOf G

private lemma isCoatom_S : IsCoatom S := by
  constructor
  · intro h
    exact X_notMem_H (subgroupOf_eq_top.mp h X_mem_G)
  · intro K hK
    have h1 : H ≤ K.map G.subtype := by
      intro h hh
      exact ⟨⟨h, H_le_G hh⟩, hK.le (mem_subgroupOf.mpr hh), rfl⟩
    have h2 : K.map G.subtype ≤ G := map_subtype_le K
    rcases eq_or_eq h1 h2 with h3 | h3
    · exfalso
      refine hK.not_ge fun k hk => ?_
      rw [S, mem_subgroupOf, ← h3]
      exact mem_map_of_mem G.subtype hk
    · rw [eq_top_iff]
      intro k _
      have h4 : (k : Equiv.Perm V) ∈ K.map G.subtype := by rw [h3]; exact k.2
      obtain ⟨k', hk', h5⟩ := h4
      rwa [← Subtype.ext h5]

private lemma isPreprimitive_quotient : MulAction.IsPreprimitive G (G ⧸ S) := by
  have : Nontrivial (G ⧸ S) := by
    rw [QuotientGroup.nontrivial_iff]
    exact isCoatom_S.1
  rw [← MulAction.isCoatom_stabilizer_iff_preprimitive G ((1 : G) : G ⧸ S),
    MulAction.stabilizer_quotient]
  exact isCoatom_S

/-- Every element of `G` mapping the trivial coset to the coset of `x` fixes a coset. -/
private lemma exists_fixed (g : G) (hg : g • ((1 : G) : G ⧸ S) = ((⟨X, X_mem_G⟩ : G) : G ⧸ S)) :
    ∃ ω : G ⧸ S, g • ω = ω := by
  have h1 : (⟨X, X_mem_G⟩ : G)⁻¹ * g ∈ S := by
    rw [← QuotientGroup.eq, ← hg, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  rw [S, mem_subgroupOf] at h1
  obtain ⟨i, hi, j, hj, h2⟩ := mem_H h1
  have h3 : (g : Equiv.Perm V) = X * P ^ j * C ^ i := by
    rw [mul_assoc, ← h2]
    simp
  obtain ⟨n, w, a, b, h4⟩ := exists_conj hi hj
  refine ⟨((⟨wdP X n w, wdP_mem P_mem_G X_mem_G n w⟩ : G) : G ⧸ S), ?_⟩
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, S, mem_subgroupOf]
  have h5 : (wdP X n w)⁻¹ * (g * wdP X n w) = P ^ a * C ^ b := by
    rw [h3, h4, inv_mul_cancel_left]
  change (wdP X n w)⁻¹ * (g * wdP X n w) ∈ H
  rw [h5]
  exact H.mul_mem (H.pow_mem P_mem_H _) (H.pow_mem C_mem_H _)

/--
Resolved false: Müller constructs a primitive permutation action of the Steinberg triality group
`³D₄(2)` of degree `4064256` with distinct points `α, β` such that no derangement maps `α` to `β`;
the Kourovka Notebook (21st issue) marks 8.75 solved: "Not always". Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Problem 8.75 (J. G. Thompson); resolution: P. Müller, On transitive sets
of derangements in primitive groups, arXiv:2304.08459 (2023), abstract: a primitive permutation
action of the Steinberg triality group ³D₄(2) of degree 4064256 with distinct points α, β such that
no derangement g ∈ ³D₄(2) satisfies α^g = β; this answers Kourovka 8.75 in the negative; the
Kourovka Notebook (21st issue) marks 8.75 solved: "Not always", https://arxiv.org/abs/2304.08459.
-/
public theorem primitiveDerangementMapsPoint_refuted : ¬ primitiveDerangementMapsPoint := by
  intro h
  let φ : G →* Equiv.Perm (G ⧸ S) := MulAction.toPermHom G (G ⧸ S)
  have := isPreprimitive_quotient
  have hprim : MulAction.IsPreprimitive φ.range (G ⧸ S) := by
    let f : (G ⧸ S) →ₑ[φ.rangeRestrict] (G ⧸ S) :=
      { toFun := id
        map_smul' := fun _ _ => rfl }
    exact MulAction.IsPreprimitive.of_surjective (f := f) Function.surjective_id
  have hne : ((1 : G) : G ⧸ S) ≠ ((⟨X, X_mem_G⟩ : G) : G ⧸ S) := by
    rw [Ne, QuotientGroup.eq, inv_one, one_mul, S, mem_subgroupOf]
    exact X_notMem_H
  obtain ⟨⟨_, g, rfl⟩, h1, h2⟩ := h (G ⧸ S) φ.range hprim _ _ hne
  obtain ⟨ω, hω⟩ := exists_fixed g h1
  exact h2 ω hω

end MathlibExt.GroupTheory.PrimitiveDerangementMappingPointKourovka8Problem75Wanted
