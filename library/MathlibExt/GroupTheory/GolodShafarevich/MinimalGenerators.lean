/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GolodShafarevich.Augmentation

/-!
# Relations among a minimal generating family lie in `I k[G]^ι`

Let `k` be a commutative ring without zero divisors. For a family `g : ι → G` indexed by a
finite set `ι` and, for each `j`,
a character `χ : G → k` (a homomorphism to the additive group of `k`) that vanishes on every
`g i` with `i ≠ j` but not on `g j`, a relation `∑ i, x i * (g i - 1) = 0` in `k[G]` forces
every `x i` into the augmentation ideal: applying the linear extension of `χ` gives
`ε (x j) * χ (g j) = 0`, hence `ε (x j) = 0` as `k` has no zero divisors.

For a finite `p`-group such characters with values in `ZMod p` exist for a minimal generating
family: a proper subgroup of a finite `p`-group lies in a maximal subgroup, which is normal of
index `p`, so it lies in the kernel of a nontrivial homomorphism to `ZMod p`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GolodShafarevich

open MonoidAlgebra

/-- **Homomorphisms to $\mathbb{Z}/p\mathbb{Z}$ vanishing on a proper subgroup of a finite
$p$-group.** Let $p$ be a prime, $Q$ a finite $p$-group (a finite group in which the order of every
element is a power of $p$) and $H$ a subgroup of $Q$ with $H \ne Q$. Then there is a group
homomorphism $\chi\colon Q \to \mathbb{Z}/p\mathbb{Z}$, into the additive group of
$\mathbb{Z}/p\mathbb{Z}$, that is not identically $0$ and whose kernel contains $H$.

Source: proved here. -/
theorem exists_ne_one_le_ker_of_ne_top {p : ℕ} [hp : Fact p.Prime] {Q : Type*} [Group Q]
    [Finite Q] (hQ : IsPGroup p Q) {H : Subgroup Q} (hH : H ≠ ⊤) :
    ∃ χ : Q →* Multiplicative (ZMod p), χ ≠ 1 ∧ H ≤ χ.ker := by
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have := hQ.isNilpotent
  have hnc : NormalizerCondition Q := Group.normalizerCondition_of_isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M hnc hM
  have hcard : Nat.card (Q ⧸ M) = p := by
    rw [← Subgroup.index_eq_card]
    exact hQ.isCoatom_iff_index_eq_prime.1 hM
  have hcard' : Nat.card (Multiplicative (ZMod p)) = p := by simp
  let e : Q ⧸ M ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcard hcard'
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), fun h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ := e.surjective (Multiplicative.ofAdd 1)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y
    have := DFunLike.congr_fun h1 x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.one_apply] at this
    rw [QuotientGroup.mk'_apply] at hy
    rw [QuotientGroup.mk'_apply, hy] at this
    rw [ofAdd_eq_one] at this
    exact one_ne_zero this
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).2 (hHM hx), map_one]

variable {k : Type*} [CommRing k] {G : Type*} [Group G]

/-- The linear extension `k[G] → k` of a homomorphism `χ` from `G` to the additive group
of `k`. -/
private noncomputable def charExt (χ : G →* Multiplicative k) : MonoidAlgebra k G →ₗ[k] k :=
  (MonoidAlgebra.basis G k).constr k fun h => Multiplicative.toAdd (χ h)

private theorem charExt_single (χ : G →* Multiplicative k) (h : G) (c : k) :
    charExt χ (single h c) = c * Multiplicative.toAdd (χ h) := by
  have : single h c = c • MonoidAlgebra.basis G k h := by
    rw [basis_apply, smul_single, smul_eq_mul, mul_one]
  rw [charExt, this, map_smul, Module.Basis.constr_basis, smul_eq_mul]

/-- `charExt χ (a * (g - 1)) = ε a * χ g`, where `ε` is the augmentation. -/
private theorem charExt_mul_of_sub_one (χ : G →* Multiplicative k) (a : MonoidAlgebra k G) (g : G) :
    charExt χ (a * (of k G g - 1)) =
      MonoidAlgebra.lift k k G 1 a * Multiplicative.toAdd (χ g) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | single h c =>
    rw [mul_sub, mul_one, of_apply, single_mul_single, mul_one, map_sub, charExt_single,
      charExt_single, map_mul, toAdd_mul, MonoidAlgebra.lift_single]
    simp only [MonoidHom.one_apply, smul_eq_mul, mul_one]
    ring

variable {ι : Type*} [Fintype ι]

/-- **Relations among a separated family of group elements.** Let $k$ be a commutative ring
without zero divisors, $G$ a group and $(g_i)_{i \in \iota}$ a family of elements of $G$ indexed by
a finite set $\iota$. Suppose that for each $j \in \iota$ there is a group homomorphism
$\chi\colon G \to k$, into the additive group of $k$, with $\chi(g_i) = 0$ for every $i \ne j$ and
$\chi(g_j) \ne 0$. Let $I$ be the augmentation ideal of the group algebra $k[G]$, the kernel of the
$k$-algebra homomorphism $k[G] \to k$ that sends every element of $G$ to $1$. Then for every family
$x = (x_i)_{i \in \iota}$ of elements of $k[G]$ with $\sum_{i \in \iota} x_i \, (g_i - 1) = 0$,
every entry $x_i$ lies in $I \cdot k[G]$, the $k$-span of the products $ab$ with $a \in I$ and
$b \in k[G]$.

Source: proved here. -/
theorem relKer_le_augPowPi_one [NoZeroDivisors k] (g : ι → G)
    (hχ : ∀ j, ∃ χ : G →* Multiplicative k, (∀ i, i ≠ j → χ (g i) = 1) ∧ χ (g j) ≠ 1) :
    relKer (k := k) g ≤ augPowPi k ι 1 := by
  intro x hx
  rw [mem_augPowPi]
  intro j
  rw [augPow_one, mem_augIdeal]
  obtain ⟨χ, h1, h2⟩ := hχ j
  have h0 : charExt χ (relMap g x) = 0 := by rw [LinearMap.mem_ker.1 hx, map_zero]
  rw [relMap_apply, map_sum, Finset.sum_eq_single j] at h0
  · rw [charExt_mul_of_sub_one] at h0
    refine (mul_eq_zero.1 h0).resolve_right fun h3 => h2 ?_
    rw [← ofAdd_toAdd (χ (g j)), h3, ofAdd_zero]
  · intro i _ hij
    rw [charExt_mul_of_sub_one, h1 i hij, toAdd_one, mul_zero]
  · simp

end MathlibExt.GroupTheory.GolodShafarevich
