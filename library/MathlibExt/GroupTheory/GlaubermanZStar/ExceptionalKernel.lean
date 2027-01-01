/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.BlockOrthogonality
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Kernels from exceptional characters

Three character evaluations suffice: at the identity, at the involution, and averaged
on its class square. The corresponding zeroth, first and second moments detect an
ordinary character with the involution in its kernel.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open BurnsidePaqb

/-- **An involution detected by its trace.** If $t^2=1$ and an ordinary complex
representation has character value $\chi(t)=\chi(1)$, then $t$ acts as the identity.
The projection onto its negative eigenspace has trace zero.

Source: Involution case of [E. C. Dade, *Character Theory Pertaining to Finite Simple
Groups* (§4, Proposition 4.38; §6, proof of Theorem 6.8)][dade1971blocknotes]. -/
public theorem acts_as_one_of_involution_trace {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {t : G}
    (ht : t * t = 1) (hc : ρ.character t = ρ.character 1) : ρ t = 1 := by
  let A := ρ t
  have hA : A * A = 1 := by change ρ t * ρ t = 1; rw [← map_mul, ht, map_one]
  let p := (2 : ℂ)⁻¹ • (1 - A)
  have hproj : IsIdempotentElem p := by
    change _ • (1 - A) * (_ • (1 - A)) = _ • (1 - A)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [mul_sub, sub_mul, mul_one, one_mul, hA]
    module
  have htr : LinearMap.trace ℂ V A = LinearMap.trace ℂ V 1 := by
    simpa only [Representation.character, map_one] using hc
  have hz : LinearMap.trace ℂ V p = 0 := by simp [p, htr]
  have h0 : p = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hproj hz
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by norm_num))).symm

variable {G : Type} [Group G] [Fintype G]

/-- **Proper kernel from a nontrivial constituent.** If a nontrivial irreducible complex
character of a finite group takes its degree at $t$ and $t^2=1$, its kernel is a proper
normal subgroup containing $t$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, Proposition 4.38; §6, conclusion of Theorem 6.8)][dade1971blocknotes]. -/
public theorem proper_normal_of_character_at_degree {t : G} (ht : t * t = 1)
    (i : Irr G) (hi : i ≠ Irr.triv G) (hc : Irr.charFun G i t = Irr.charFun G i 1) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ t ∈ N := by
  classical
  let ρ : Representation ℂ G (Irr.repBundle G i).val := (Irr.repBundle G i).val.ρ
  refine ⟨ρ.ker, inferInstance, ?_, acts_as_one_of_involution_trace ρ ht ?_⟩
  · intro h
    have hval (g : G) : Irr.charFun G i g = Irr.charFun G i 1 := by
      have hg : ρ g = 1 := show g ∈ ρ.ker from h.ge (Subgroup.mem_top g)
      simp only [Irr.charFun_eq_repBundle_char]
      change ρ.character g = ρ.character 1
      simp only [Representation.character, hg, map_one]
    have hsum := charInner_orth G i (Irr.triv G)
    simp only [Irr.charFun_triv, mul_one, hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ (NeZero.ne _), ite_eq_right hi] at hsum
    exact degree_ne_zero i hsum
  · simpa only [Irr.charFun_eq_repBundle_char] using hc

private theorem two_nodes {a b r s : ℂ} (h₀ : 1 + a + b = 0)
    (h₁ : 1 + a * r + b * s = 0) (h₂ : 1 + a * r ^ 2 + b * s ^ 2 = 0) :
    r = 1 ∨ s = 1 := by
  have h : (r - 1) * (s - 1) = 0 := by
    linear_combination r * s * h₀ - (r + s) * h₁ + h₂
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

/-- **Kernel from a three-term character relation.** Let $t^2=1$ in a finite group and let
$F=1+c\chi+d\psi$, where $\chi,\psi$ are nontrivial irreducible complex characters. If
$F$ vanishes at $1$, at $t$, and at each $xtx^{-1}t$, some proper normal subgroup contains
$t$. Averaging the last evaluation gives a quadratic moment of the character ratios.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, (6.11)–(6.12) and proof of Theorem 6.8)][dade1971blocknotes]. -/
public theorem normal_of_three_term_vanishing {t : G} (ht : t * t = 1) {i j : Irr G}
    (hi : i ≠ Irr.triv G) (hj : j ≠ Irr.triv G) (c d : ℂ)
    (h0 : 1 + c * Irr.charFun G i 1 + d * Irr.charFun G j 1 = 0)
    (h1 : 1 + c * Irr.charFun G i t + d * Irr.charFun G j t = 0)
    (h2 : ∀ x : G, 1 + c * Irr.charFun G i (x * t * x⁻¹ * t) +
      d * Irr.charFun G j (x * t * x⁻¹ * t) = 0) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ t ∈ N := by
  have hsum := Finset.sum_eq_zero (s := Finset.univ) (fun x _ ↦ h2 x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card] at hsum
  have hm := congrArg (fun v : ℂ ↦ (Nat.card G : ℂ)⁻¹ * v) hsum
  rw [mul_add, mul_add, inv_mul_cancel₀ (NeZero.ne _), mul_left_comm _ c, mul_left_comm _ d,
    average_simple_product, average_simple_product, mul_zero] at hm
  let r (k : Irr G) := Irr.charFun G k t / Irr.charFun G k 1
  have he (k : Irr G) : r k * Irr.charFun G k 1 = Irr.charFun G k t :=
    div_mul_cancel₀ _ (degree_ne_zero k)
  have h₁ : 1 + c * Irr.charFun G i 1 * r i + d * Irr.charFun G j 1 * r j = 0 := by
    rw [mul_right_comm c, mul_assoc, he, mul_right_comm d, mul_assoc, he, h1]
  have h₃ (k : Irr G) (v : ℂ) : v * Irr.charFun G k 1 * r k ^ 2 =
      v * (Irr.charFun G k t * Irr.charFun G k t / Irr.charFun G k 1) := by
    dsimp [r]
    field_simp [degree_ne_zero k]
  have h₂ : 1 + c * Irr.charFun G i 1 * r i ^ 2 + d * Irr.charFun G j 1 * r j ^ 2 = 0 := by
    rw [h₃, h₃, hm]
  rcases two_nodes h0 h₁ h₂ with h | h
  · exact proper_normal_of_character_at_degree ht i hi (by simpa [h] using (he i).symm)
  · exact proper_normal_of_character_at_degree ht j hj (by simpa [h] using (he j).symm)

/-- **Support of a vector of squared norm three.** If an integral vector indexed by a
finite set has squared norm three, precisely three entries are nonzero, and their squares
are all one.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, deduction of (6.11))][dade1971blocknotes]. -/
public theorem three_coefficient_support {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (hs : ∑ i, (a i) ^ 2 = 3) : ∃ S : Finset ι, S.card = 3 ∧
      (∀ i, i ∈ S ↔ a i ≠ 0) ∧ ∀ i ∈ S, (a i) ^ 2 = 1 := by
  classical
  let S := Finset.univ.filter fun i ↦ a i ≠ 0
  have hmem (i : ι) : i ∈ S ↔ a i ≠ 0 := by simp [S]
  have hb (i : ι) : (a i) ^ 2 ≤ 3 := hs ▸ Finset.single_le_sum
    (f := fun j ↦ (a j) ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hone (i : ι) (hi : i ∈ S) : (a i) ^ 2 = 1 := by
    have hi' := (hmem i).mp hi
    have hu := hb i
    have hl : -1 ≤ a i := by
      by_contra! h
      have h' : a i ≤ -2 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a i + 2 ≤ 0 by omega) (show a i ≤ 0 by omega)]
    have hr : a i ≤ 1 := by
      by_contra! h
      have h' : 2 ≤ a i := by omega
      nlinarith [mul_nonneg (show 0 ≤ a i - 2 by omega) (show 0 ≤ a i by omega)]
    rcases (show a i = -1 ∨ a i = 1 by omega) with h | h <;> simp [h]
  have he : ∑ i ∈ S, (a i) ^ 2 = ∑ i, (a i) ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simp [show a i = 0 from not_not.mp fun h ↦ hi ((hmem i).mpr h)]
  refine ⟨S, ?_, hmem, hone⟩
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one, hs] at he
  exact_mod_cast he

/-- **Norm-three virtual character kernel criterion.** Let $F$ be an integral linear
combination of the ordinary irreducible characters of $G$, with sum of squared coefficients
three and trivial coefficient one. If $t^2=1$ and $F$ vanishes on $1$, $t$, and all
$xtx^{-1}t$, the kernel of a nontrivial irreducible constituent is a proper normal subgroup
of $G$ containing $t$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, (6.11)–(6.12) and proof of Theorem 6.8)][dade1971blocknotes]. -/
public theorem normal_of_norm_three {t : G} (ht : t * t = 1) (F : G → ℂ) (a : Irr G → ℤ)
    (ha : ∀ g, F g = ∑ i, (a i : ℂ) * Irr.charFun G i g) (hs : ∑ i, (a i) ^ 2 = 3)
    (htr : a (Irr.triv G) = 1) (h0 : F 1 = 0) (h1 : F t = 0)
    (h2 : ∀ x : G, F (x * t * x⁻¹ * t) = 0) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ t ∈ N := by
  classical
  obtain ⟨S, hcard, hS, _⟩ := three_coefficient_support a hs
  let u := Irr.triv G
  have hu : u ∈ S := (hS u).mpr (htr.trans_ne one_ne_zero)
  have htwo : (S.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hcard]
  obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp htwo
  have hne (k : Irr G) (hk : k ∈ ({i, j} : Finset (Irr G))) : k ≠ u :=
    (Finset.mem_erase.mp (heq.symm ▸ hk)).1
  have he (g : G) : F g = 1 + (a i : ℂ) * Irr.charFun G i g + (a j : ℂ) * Irr.charFun G j g := by
    rw [ha, ← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk ↦
      show (a k : ℂ) * Irr.charFun G k g = 0 by
        simp [show a k = 0 from not_not.mp fun hn ↦ hk ((hS k).mpr hn)])]
    rw [← Finset.add_sum_erase S _ hu, heq]
    simp [u, htr, hij, add_assoc, Irr.charFun_triv]
  exact normal_of_three_term_vanishing ht (hne i (by simp)) (hne j (by simp)) _ _
    ((he 1).symm.trans h0) ((he t).symm.trans h1) (fun x ↦ (he _).symm.trans (h2 x))

end MathlibExt.GroupTheory.GlaubermanZStar
