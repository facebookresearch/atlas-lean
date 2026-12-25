/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import MathlibExt.InformationTheory.ConditionalMutualInformation
import MathlibExt.InformationTheory.InformationMeasures

/-!
# Binary Fano inequality

For a joint probability mass function `q` on `Fin 2 × Fin 2` whose first marginal is uniform, the
mutual information `I(X; Y)` in bits satisfies `1 - h₂(p) ≤ I(X; Y)`, where
`p = q(0, 0) + q(1, 1)` is the agreement probability and `h₂(p) = Real.binEntropy p / Real.log 2`
is binary entropy in bits (definitionally `InformationTheory.binaryEntropyBits p` from
`WantedExt.InformationTheory.HammingJohnsonVariationalRateWanted`, written directly here since a
`MathlibExt` module may not import `WantedExt`).

Relabeling `(a, b) : Fin 2 × Fin 2` by `(decide (a = b), b) : Bool × Fin 2` preserves Shannon
entropy (`shannonEntropy_map_equiv`) and leaves the `Y`-marginal unchanged. By subadditivity of
Shannon entropy (`shannonEntropy_le_add`), `H(X, Y) ≤ h₂(p) + H(Y)` even when masses vanish, so
`I(X; Y) = H(X) + H(Y) - H(X, Y) ≥ 1 - h₂(p)` using `H(X) = 1`.
-/

@[expose] public section

namespace InformationTheory

open scoped ENNReal

/-- Relabel `(a, b) : Fin 2 × Fin 2` by `(a = b, b) : Bool × Fin 2`, preserving `b`. -/
private def agreeEquiv : Fin 2 × Fin 2 ≃ Bool × Fin 2 where
  toFun x := (decide (x.1 = x.2), x.2)
  invFun y := (if y.1 then y.2 else 1 - y.2, y.2)
  left_inv x := by
    rcases x with ⟨⟨_ | _ | _, ha⟩, ⟨_ | _ | _, hb⟩⟩ <;> first | omega | rfl
  right_inv y := by
    rcases y with ⟨_ | _, ⟨_ | _ | _, hb⟩⟩ <;> first | omega | rfl

/-- The first marginal of `q.map agreeEquiv` assigns mass `p` to `true`. -/
private theorem toReal_agree_fst_true (q : PMF (Fin 2 × Fin 2)) {p : ℝ}
    (hp : (q (0, 0)).toReal + (q (1, 1)).toReal = p) :
    (((q.map agreeEquiv).map Prod.fst) true).toReal = p := by
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum
    fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simpa [agreeEquiv] using hp

/-- A uniform law on `Fin 2` has Shannon entropy `1` bit. -/
private theorem shannonEntropy_fst_eq_one (q : PMF (Fin 2 × Fin 2))
    (hX : ∀ a, ((q.map Prod.fst) a).toReal = 1 / 2) :
    shannonEntropy (q.map Prod.fst) = 1 := by
  have hunif : q.map Prod.fst = PMF.uniformFintype (Fin 2) := by
    ext a
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hX a,
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
    norm_num
  have hlog := (shannonEntropy_eq_logb_card_iff (q.map Prod.fst)).mpr hunif
  simpa [Fintype.card_fin, Real.logb_self_eq_one one_lt_two] using hlog

/-- **Binary Fano inequality.** Let $q$ be a joint probability mass function for two bits
$X,Y$, with $X$ uniform. For the agreement probability $p = q(0,0) + q(1,1) \in [0,1]$,
the bound attributed to Watrous is $I(X;Y) \ge 1 - h_2(p)$, where mutual information and
binary entropy $h_2(p) = H(p,1-p)$ are in bits. Zero masses are allowed, with
$0 \log_2 0 = 0$, including when $p = 0$ or $p = 1$.

Source: [J. Watrous, *The Theory of Quantum Information* (§5.3, Lemma 5.54,
(5.300)–(5.305), pp. 304–305)][watrous2018theory] (not read; unverified). -/
public theorem binary_fano_inequality (q : PMF (Fin 2 × Fin 2))
    (hX : ∀ a, ((q.map Prod.fst) a).toReal = 1 / 2) (p : Set.Icc (0 : ℝ) 1)
    (hp : (q (0, 0)).toReal + (q (1, 1)).toReal = p) :
    1 - Real.binEntropy p / Real.log 2 ≤ finiteMutualInformation q := by
  let r : PMF (Bool × Fin 2) := q.map agreeEquiv
  have hsub :
      shannonEntropy r ≤ shannonEntropy (r.map Prod.fst) + shannonEntropy (r.map Prod.snd) :=
    shannonEntropy_le_add r
  have hr : shannonEntropy r = shannonEntropy q := shannonEntropy_map_equiv q agreeEquiv
  have hsnd : r.map Prod.snd = q.map Prod.snd := by
    rw [PMF.map_comp]
    rfl
  have hfst : shannonEntropy (r.map Prod.fst) = Real.binEntropy p / Real.log 2 := by
    rw [shannonEntropy_eq_binEntropy_div_log_two (r.map Prod.fst), toReal_agree_fst_true q hp]
  rw [hr, hsnd, hfst] at hsub
  have hmi : finiteMutualInformation q =
      1 + shannonEntropy (q.map Prod.snd) - shannonEntropy q := by
    rw [finiteMutualInformation_eq q, shannonEntropy_fst_eq_one q hX]
  linarith

end InformationTheory
