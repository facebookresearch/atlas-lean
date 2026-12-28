/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.GrassmannGraph
import MathlibExt.Combinatorics.Enumerative.SubspaceCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A dimension-independent bound for the size of a binary Grassmannian

The Gaussian Pascal recursion bounds the ratio of the number of subspaces to the number
of linear maps in a graph chart. A coefficient depending on the codimension absorbs the
two terms in the recursion and stays below four.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module MathlibExt

local notation "𝔽₂" => ZMod 2

private def factor (m : ℕ) : ℚ := if m = 0 then 1 else 4 - 4 / 2 ^ m

private lemma factor_step (m : ℕ) :
    factor (m + 1) + 2 ^ (m + 1) * factor m ≤ 2 ^ (m + 1) * factor (m + 1) := by
  cases m with
  | zero => norm_num [factor]
  | succ i =>
    simp only [factor, Nat.succ_ne_zero, ite_false]
    rw [pow_succ (2 : ℚ) (i + 1)]
    have hp : 0 < (2 : ℚ) ^ (i + 1) := by positivity
    field_simp
    nlinarith

private lemma gaussian_bound (m r : ℕ) :
    ((gaussBinom (R := ℕ) 2 (r + m) r : ℕ) : ℚ) ≤ factor m * 2 ^ (m * r) := by
  induction m generalizing r with
  | zero => simp [factor, gaussBinom_self]
  | succ m ihm =>
    induction r with
    | zero =>
      simp only [gaussBinom_zero_right, Nat.cast_one, Nat.mul_zero, pow_zero, mul_one,
        factor, Nat.succ_ne_zero, ite_false]
      have hp : (2 : ℚ) ≤ 2 ^ (m + 1) := by
        rw [pow_succ]
        linarith [one_le_pow₀ (show (1 : ℚ) ≤ 2 by norm_num) (n := m)]
      have hd : (4 : ℚ) / 2 ^ (m + 1) ≤ 2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
      linarith
    | succ r ihr =>
      have hl := ihm (r + 1)
      have ht := factor_step m
      rw [show r + 1 + (m + 1) = (r + (m + 1)) + 1 by omega, gaussBinom_succ_succ,
        Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show r + (m + 1) = r + 1 + m by omega] at ihr ⊢
      calc
        _ ≤ factor (m + 1) * 2 ^ ((m + 1) * r) +
            2 ^ (r + 1) * (factor m * 2 ^ (m * (r + 1))) := by gcongr
        _ = (factor (m + 1) + 2 ^ (m + 1) * factor m) * 2 ^ ((m + 1) * r) := by
          have he : r + 1 + m * (r + 1) = m + 1 + (m + 1) * r := by ring
          have hp : (2 : ℚ) ^ (r + 1) * 2 ^ (m * (r + 1)) =
              2 ^ (m + 1) * 2 ^ ((m + 1) * r) := by rw [← pow_add, he, pow_add]
          rw [add_mul (factor (m + 1))]
          congr 1
          calc
            _ = factor m * (2 ^ (r + 1) * 2 ^ (m * (r + 1))) := by ring
            _ = _ := by rw [hp]; ring
        _ ≤ (2 ^ (m + 1) * factor (m + 1)) * 2 ^ ((m + 1) * r) := by gcongr
        _ = _ := by rw [Nat.mul_succ, pow_add]; ring

/-- **Uniform upper bound for binary Grassmannian cardinality.** For all nonnegative
integers $r,m$, there are at most $4\cdot 2^{mr}$ subspaces of dimension $r$ in
$\mathbb F_2^{r+m}$. This includes the single subspace when either parameter is zero.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemma 3.4; uniform factor four derived here)][barak2018shortcode]. -/
theorem card_grVertex_le (r m : ℕ) : Nat.card (GrVertex (r + m) r) ≤ 4 * 2 ^ (m * r) := by
  rw [show Nat.card (GrVertex (r + m) r) = gaussBinom (2 : ℕ) (r + m) r by
    simpa [GrVertex, Nat.card_eq_fintype_card] using
      Submodule.card_submodule_finrank_eq_gaussBinom 𝔽₂ (Fin (r + m) → 𝔽₂) r]
  have h : factor m ≤ 4 := by
    unfold factor
    split
    · norm_num
    · exact sub_le_self 4 (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  exact_mod_cast (gaussian_bound m r).trans (mul_le_mul_of_nonneg_right h (by positivity))

private lemma dim_map_quotient {V : Type*} [AddCommGroup V] [Module 𝔽₂ V] [FiniteDimensional 𝔽₂ V]
    {D L : Submodule 𝔽₂ V} (h : D ≤ L) :
    finrank 𝔽₂ (L.map D.mkQ) = finrank 𝔽₂ L - finrank 𝔽₂ D := by
  have hr := (D.mkQ.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at hr
  have hd := (Submodule.submoduleOfEquivOfLe h).finrank_eq
  change finrank 𝔽₂ (D.comap L.subtype) = finrank 𝔽₂ D at hd
  omega

private lemma interval_card_le_gaussian {k ℓ : ℕ} {A B : Submodule 𝔽₂ (Fin k → 𝔽₂)}
    (hAB : A ≤ B) : (SubGr k ℓ A B).card ≤
      gaussBinom (2 : ℕ) (finrank 𝔽₂ B - finrank 𝔽₂ A) (ℓ - finrank 𝔽₂ A) := by
  classical
  let D := A.submoduleOf B
  let Q := B ⧸ D
  let X := {L : Submodule 𝔽₂ Q // finrank 𝔽₂ L = ℓ - finrank 𝔽₂ A}
  have ha : finrank 𝔽₂ D = finrank 𝔽₂ A := (Submodule.submoduleOfEquivOfLe hAB).finrank_eq
  have hb (L : ↥(SubGr k ℓ A B)) : A ≤ L.val.val ∧ L.val.val ≤ B := by
    simpa [SubGr] using L.property
  let f (L : ↥(SubGr k ℓ A B)) : X :=
    ⟨(L.val.val.submoduleOf B).map D.mkQ, by
      rw [dim_map_quotient (D := D) (L := L.val.val.submoduleOf B) (Submodule.comap_mono (hb L).1),
        (Submodule.submoduleOfEquivOfLe (hb L).2).finrank_eq, L.val.property, ha]⟩
  have recover (L : ↥(SubGr k ℓ A B)) : (((f L).val.comap D.mkQ).map B.subtype) = L.val.val := by
    change (((L.val.val.submoduleOf B).map D.mkQ).comap D.mkQ).map B.subtype = _
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (Submodule.comap_mono (hb L).1),
      Submodule.submoduleOf, Submodule.map_comap_subtype, inf_eq_right.mpr (hb L).2]
  have hi : Function.Injective f := by
    intro L M heq
    exact Subtype.ext (Subtype.ext ((recover L).symm.trans (heq ▸ recover M)))
  have hx := Nat.card_le_card_of_injective f hi
  have hq : finrank 𝔽₂ Q = finrank 𝔽₂ B - finrank 𝔽₂ A := by
    rw [show finrank 𝔽₂ Q = _ from D.finrank_quotient, ha]
  rw [show Nat.card X = _ from Submodule.card_submodule_finrank_eq_gaussBinom 𝔽₂ Q _,
    hq, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe] at hx
  exact hx

/-- **Size of a binary Grassmann interval.** For subspaces $A,B$ of $\mathbb F_2^k$ with
$\dim A=a$ and $\dim B=b$, the number of $\ell$-dimensional subspaces between $A$ and $B$
is at most $4\cdot 2^{\max(b-\ell,0)\max(\ell-a,0)}$. The interval can be empty; no
containment or dimension hypothesis is required.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemmas 3.4 and 3.7; bound derived here)][barak2018shortcode]. -/
theorem card_subGr_le {k ℓ : ℕ} (A B : Submodule 𝔽₂ (Fin k → 𝔽₂)) :
    (SubGr k ℓ A B).card ≤ 4 * 2 ^ ((finrank 𝔽₂ B - ℓ) * (ℓ - finrank 𝔽₂ A)) := by
  classical
  rcases (SubGr k ℓ A B).eq_empty_or_nonempty with he | ⟨L, hL⟩
  · simp [he]
  have h : A ≤ L.val ∧ L.val ≤ B := by simpa [SubGr] using hL
  have ha := Submodule.finrank_mono h.1
  have hb := Submodule.finrank_mono h.2
  rw [L.property] at ha hb
  apply (interval_card_le_gaussian (ℓ := ℓ) (h.1.trans h.2)).trans
  let r := ℓ - finrank 𝔽₂ A
  let m := finrank 𝔽₂ B - ℓ
  have hd : finrank 𝔽₂ B - finrank 𝔽₂ A = r + m := by dsimp [r, m]; omega
  rw [hd]
  have hc := card_grVertex_le r m
  rw [show Nat.card (GrVertex (r + m) r) = gaussBinom (2 : ℕ) (r + m) r by
    simpa [GrVertex, Nat.card_eq_fintype_card] using
      Submodule.card_submodule_finrank_eq_gaussBinom 𝔽₂ (Fin (r + m) → 𝔽₂) r] at hc
  exact hc

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
