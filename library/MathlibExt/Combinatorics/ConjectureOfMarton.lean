/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

module `LeanEval.Combinatorics.ConjectureOfMarton` of leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, problem `annals_conjecture_of_marton` (manifest
`manifests/problems/annals_conjecture_of_marton.toml`, rev 1, submitter Thomas Browning, status
archived), whose statement is taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
`AnnalsChallenge/AnnalsOfMathematics/2025-201-2-ConjectureOfMarton.lean`. Source: W. T. Gowers,
B. Green, F. Manners, and T. Tao, `On a conjecture of Marton`, Annals of Math, 201 (2) 2025.
Copyright 2026 Lean FRO, LLC.
Author (problem submitter): Thomas Browning.

Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Attribution and modification notice (Apache License 2.0, Section 4): the adapted portions are `F`
and the statement and docstring of `theorem_1_2`. ATLAS converted the `@[eval_problem]` theorem
into a Batteries `theorem_wanted`, replaced `EvalTools.Markers` with `Batteries.Util.ProofWanted`,
inlined any `LeanEval` helper modules and placed the declarations in the
`MathlibExt.Combinatorics.ConjectureOfMartonWanted` namespace. ATLAS subsequently moved them to
this module and supplied the proof. Mathematical statements are unchanged.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.CovBySMul
import Mathlib.Algebra.Module.ZMod
import Mathlib.Combinatorics.Additive.RuzsaCovering
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.MixedPayoffProductMeasure
import MathlibExt.InformationTheory.ConditionalXorSmallEntropy
import MathlibExt.InformationTheory.EntropyReduction

/-!
# The polynomial Freiman–Ruzsa theorem over the field with two elements

`ConjectureOfMartonWanted.ConjectureOfMarton.theorem_1_2`: a nonempty subset `A` of `𝔽₂ⁿ` with
`|A + A| ≤ K |A|` is covered by at most `2 K ^ 12` cosets of a subgroup with at most `|A|`
elements.

The theorem and the entropy method of its proof are due to W. T. Gowers, B. Green, F. Manners and
T. Tao, *On a conjecture of Marton*, Ann. of Math. 201 (2025), no. 2, 515–549 (not read;
unverified). Random variables are laws (`PMF`) on finite types and entropies are in bits.
-/

namespace MathlibExt.Combinatorics.ConjectureOfMarton

open InformationTheory Real Convexity
open scoped ENNReal Pointwise

-- `ℍ p` is the entropy, in bits, of a law `p`, and `ℍ[X; μ]` that of a random variable `X` on a
-- probability space with law `μ`.
local notation "ℍ" => shannonEntropy
local notation "ℍ[" X "; " μ "]" => shannonEntropy (PMF.map X μ)

-- Unfolds the given laws and rewrites them as iterated `PMF.bind`s.
local macro "simp_laws" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$defs,*, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind,
    PMF.pure_bind, PMF.bind_const, PMF.bind_pure])

/-! ### Entropy of random variables on a finite probability space -/

section Entropy

variable {α β γ δ Ω : Type*}

private lemma map_comp_congr {μ : PMF α} {ν : PMF β} {X : α → γ} {Y : β → γ}
    (h : μ.map X = ν.map Y) (f : γ → δ) : (μ.map fun a ↦ f (X a)) = ν.map fun b ↦ f (Y b) := by
  simpa only [PMF.map_comp, Function.comp_def] using congrArg (PMF.map f) h

private lemma map_apply_of_injective (p : PMF α) {f : α → β} (hf : f.Injective) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a fun b hb ↦ by simp [hf.eq_iff, hb.symm]]
  simp

private lemma bind_congr_support {p : PMF α} {f g : α → PMF β} (h : ∀ a, p a ≠ 0 → f a = g a) :
    p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : p a = 0
  · rw [ha, zero_mul, zero_mul]
  · rw [h a ha]

private lemma channelJoint_snd (κ : α → PMF β) (ρ : PMF α) :
    (channelJoint κ ρ).map Prod.snd = ρ.bind κ := by
  simp only [channelJoint, PMF.map_bind, PMF.map_comp]
  congr 1
  funext a
  exact PMF.map_id _

-- A law on `α × β` is given by its first marginal and conditional rows.
private lemma exists_channelJoint_eq [Finite α] [Finite β] (J : PMF (α × β)) :
    ∃ κ : α → PMF β, channelJoint κ (J.map Prod.fst) = J := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨⟨-, b₀⟩, -⟩ := J.support_nonempty
  have hsum (a : α) : (J.map Prod.fst) a = ∑' b, J (a, b) := by
    rw [PMF.map_fst_apply, tsum_fintype]
  have hne (a : α) : ∑' b, J (a, b) ≠ ∞ := hsum a ▸ PMF.apply_ne_top _ a
  refine ⟨fun a ↦ if h : ∑' b, J (a, b) = 0 then PMF.pure b₀ else
    PMF.normalize (fun b ↦ J (a, b)) h (hne a), PMF.ext fun ⟨a, b⟩ ↦ ?_⟩
  rw [channelJoint_apply, hsum]
  split_ifs with h
  · rw [h, zero_mul]
    exact (tsum_eq_zero_iff.mp h b).symm
  · rw [PMF.normalize_apply, mul_left_comm, ENNReal.mul_inv_cancel h (hne a), mul_one]

variable [Fintype α] [Fintype β] [Fintype γ]

private lemma sum_toReal (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, ← tsum_fintype (L := .unconditional α),
    p.tsum_coe, ENNReal.toReal_one]

-- Random variables that determine each other have the same entropy.
private lemma entropy_congr (μ : PMF Ω) {X : Ω → α} {Y : Ω → β} (f : α → β) (g : β → α)
    (hf : ∀ ω, f (X ω) = Y ω) (hg : ∀ ω, g (Y ω) = X ω) : ℍ[X; μ] = ℍ[Y; μ] := by
  have h₁ : (μ.map X).map f = μ.map Y := by rw [PMF.map_comp]; congr 1; funext ω; exact hf ω
  have h₂ : (μ.map Y).map g = μ.map X := by rw [PMF.map_comp]; congr 1; funext ω; exact hg ω
  exact le_antisymm (h₂ ▸ shannonEntropy_map_le _ g) (h₁ ▸ shannonEntropy_map_le _ f)

-- Submodularity: `H(X, Y, Z) + H(Z) ≤ H(X, Z) + H(Y, Z)`.
private lemma entropy_submodular (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    ℍ[fun ω ↦ (X ω, Y ω, Z ω); μ] + ℍ[Z; μ] ≤
      ℍ[fun ω ↦ (X ω, Z ω); μ] + ℍ[fun ω ↦ (Y ω, Z ω); μ] := by
  have h := finiteConditionalMutualInformation_nonneg (μ.map fun ω ↦ (X ω, Y ω, Z ω))
  rw [finiteConditionalMutualInformation_eq] at h
  simp only [PMF.map_comp, Function.comp_def] at h
  linarith

private lemma entropy_channelJoint (κ : α → PMF β) (ρ : PMF α) :
    ℍ (channelJoint κ ρ) = ℍ ρ + ∑ a, (ρ a).toReal * ℍ (κ a) := by
  rw [shannonEntropy_eq_add_finiteConditionalEntropy, channelJoint_fst,
    ConditionalXorSmallEntropy.entropy_observed]

private lemma sum_mul_entropy_le (κ : α → PMF β) (ρ : PMF α) :
    ∑ a, (ρ a).toReal * ℍ (κ a) ≤ ℍ (ρ.bind κ) := by
  rw [← ConditionalXorSmallEntropy.entropy_observed, ← channelJoint_snd]
  exact finiteConditionalEntropy_le _

private lemma entropy_prodJoint (p : PMF α) (q : PMF β) :
    ℍ (prodJoint p q) = ℍ p + ℍ q := by
  have h := entropy_channelJoint (fun _ ↦ q) p
  rwa [← Finset.sum_mul, sum_toReal, one_mul] at h

private lemma entropy_le_logb_card {p : PMF α} {s : Finset α} (h : ∀ a, p a ≠ 0 → a ∈ s) :
    ℍ p ≤ logb 2 s.card := by
  have hs {M : Type} [AddCommMonoid M] {f : α → M} (hf : ∀ a, p a = 0 → f a = 0) :
      ∑ a : s, f a = ∑ a, f a := by
    rw [Finset.sum_coe_sort s f]
    exact Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ hf a (not_not.mp (mt (h a) ha))
  have hsum : ∑ a : s, p a = 1 := by
    rw [hs fun a ha ↦ ha, ← tsum_fintype (L := .unconditional α), p.tsum_coe]
  have hle := shannonEntropy_le_logb_card (PMF.ofFintype (fun a : s ↦ p a) hsum)
  rw [Fintype.card_coe] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [shannonEntropy, shannonEntropy]
  congr 1
  exact (hs (f := fun a ↦ negMulLog (p a).toReal) fun a ha ↦ by simp [ha]).symm

private lemma entropy_uniformFinset (s : Finset α) (hs : s.Nonempty) :
    ℍ (PMF.uniformFinset s hs) = logb 2 s.card := by
  refine le_antisymm (entropy_le_logb_card fun a ha ↦ ?_) ?_
  · by_contra h
    simp [h] at ha
  · have h := negLogb_le_shannonEntropy (PMF.uniformFinset s hs) (M := (s.card : ℝ)⁻¹) fun a ↦ by
      rw [PMF.uniformFinset_apply]
      split_ifs <;> simp
    rwa [logb_inv, neg_neg] at h

end Entropy

/-! ### Sums of independent random variables and the entropic Ruzsa distance

Over an elementary abelian 2-group sums and differences coincide, so the entropic Ruzsa distance
`H(X - Y) - H(X) / 2 - H(Y) / 2` of independent `X` and `Y` is written with `X + Y`. -/

section Distance

variable {G : Type*} [AddCommGroup G]

-- The law of `X + Y` for independent `X` and `Y` with laws `p` and `q`.
private noncomputable def addLaw (p q : PMF G) : PMF G := p.bind fun x ↦ q.map (x + ·)

-- The joint law of three independent variables.
private noncomputable def tripleLaw (p q r : PMF G) : PMF (G × G × G) :=
  p.bind fun x ↦ q.bind fun y ↦ r.map fun z ↦ (x, y, z)

private lemma addLaw_comm (p q : PMF G) : addLaw p q = addLaw q p := by
  simp_laws [addLaw]
  rw [PMF.bind_comm]
  simp only [add_comm]

private lemma addLaw_assoc (p q r : PMF G) : addLaw (addLaw p q) r = addLaw p (addLaw q r) := by
  simp_laws [addLaw, add_assoc]

private lemma map_add_apply (q : PMF G) (x z : G) : (q.map (x + ·)) z = q (z - x) := by
  conv_lhs => rw [← add_sub_cancel x z]
  exact map_apply_of_injective q (add_right_injective x) (z - x)

variable [Fintype G]

private lemma toReal_addLaw_apply (p q : PMF G) (z : G) :
    (addLaw p q z).toReal = ∑ x, (p x).toReal * (q (z - x)).toReal := by
  rw [addLaw, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, map_add_apply]

private lemma entropy_le_addLaw_right (p q : PMF G) : ℍ q ≤ ℍ (addLaw p q) := by
  refine le_trans (le_of_eq ?_) (sum_mul_entropy_le _ _)
  simp only [shannonEntropy_map_of_injective q _ (add_right_injective _), ← Finset.sum_mul,
    sum_toReal, one_mul]

private lemma entropy_le_addLaw_left (p q : PMF G) : ℍ p ≤ ℍ (addLaw p q) :=
  addLaw_comm q p ▸ entropy_le_addLaw_right q p

-- `H(X + Y + Z) + H(Y) ≤ H(X + Y) + H(Y + Z)` for independent `X`, `Y` and `Z`.
private lemma entropy_addLaw_addLaw_add_le (p q r : PMF G) :
    ℍ (addLaw (addLaw p q) r) + ℍ q ≤ ℍ (addLaw p q) + ℍ (addLaw q r) := by
  have h := entropy_submodular (tripleLaw p q r) (fun w ↦ w.1) (fun w ↦ w.2.2)
    (fun w ↦ w.1 + w.2.1 + w.2.2)
  have e₁ : ℍ[fun w ↦ (w.1, w.2.2, w.1 + w.2.1 + w.2.2); tripleLaw p q r] = ℍ p + (ℍ q + ℍ r) := by
    rw [← entropy_prodJoint q r, ← entropy_prodJoint p, entropy_congr (Y := fun w ↦ w) _
      (fun w ↦ (w.1, w.2.2 - w.1 - w.2.1, w.2.1)) (fun w ↦ (w.1, w.2.2, w.1 + w.2.1 + w.2.2))
      (fun w ↦ by ext <;> simp [add_assoc]) (fun w ↦ rfl)]
    simp_laws [tripleLaw, prodJoint]
  have e₂ : (tripleLaw p q r).map (fun w ↦ w.1 + w.2.1 + w.2.2) = addLaw (addLaw p q) r := by
    simp_laws [tripleLaw, addLaw]
  have e₃ : ℍ[fun w ↦ (w.1, w.1 + w.2.1 + w.2.2); tripleLaw p q r] = ℍ p + ℍ (addLaw q r) := by
    rw [← entropy_prodJoint, entropy_congr (Y := fun w ↦ (w.1, w.2.1 + w.2.2)) _
      (fun w ↦ (w.1, w.2 - w.1)) (fun w ↦ (w.1, w.1 + w.2))
      (fun w ↦ by simp [add_assoc]) (fun w ↦ by simp [add_assoc])]
    simp_laws [tripleLaw, addLaw, prodJoint]
  have e₄ : ℍ[fun w ↦ (w.2.2, w.1 + w.2.1 + w.2.2); tripleLaw p q r] = ℍ (addLaw p q) + ℍ r := by
    rw [← entropy_prodJoint, entropy_congr (Y := fun w ↦ (w.1 + w.2.1, w.2.2)) _
      (fun w ↦ (w.2 - w.1, w.1)) (fun w ↦ (w.2, w.1 + w.2)) (fun w ↦ by simp) (fun w ↦ by simp)]
    simp_laws [tripleLaw, addLaw, prodJoint]
  rw [e₁, e₂, e₃, e₄] at h
  linarith

-- The entropic Ruzsa distance of two laws.
private noncomputable def ruzsaDist (p q : PMF G) : ℝ :=
  ℍ (addLaw p q) - ℍ p / 2 - ℍ q / 2

private lemma ruzsaDist_comm (p q : PMF G) : ruzsaDist p q = ruzsaDist q p := by
  rw [ruzsaDist, ruzsaDist, addLaw_comm]
  ring

private lemma ruzsaDist_nonneg (p q : PMF G) : 0 ≤ ruzsaDist p q := by
  rw [ruzsaDist]
  linarith [entropy_le_addLaw_left p q, entropy_le_addLaw_right p q]

private lemma ruzsaDist_triangle [Module (ZMod 2) G] (p q r : PMF G) :
    ruzsaDist p r ≤ ruzsaDist p q + ruzsaDist q r := by
  have h := entropy_submodular (tripleLaw p q r) (fun w ↦ w.1 + w.2.1) (fun w ↦ w.1)
    (fun w ↦ w.1 + w.2.2)
  have e₁ : ℍ[fun w ↦ (w.1 + w.2.1, w.1, w.1 + w.2.2); tripleLaw p q r] = ℍ p + (ℍ q + ℍ r) := by
    rw [← entropy_prodJoint q r, ← entropy_prodJoint p, entropy_congr (Y := fun w ↦ w) _
      (fun w ↦ (w.2.1, w.1 - w.2.1, w.2.2 - w.2.1)) (fun w ↦ (w.1 + w.2.1, w.1, w.1 + w.2.2))
      (fun w ↦ by simp) (fun w ↦ rfl)]
    simp_laws [tripleLaw, prodJoint]
  have e₂ : (tripleLaw p q r).map (fun w ↦ w.1 + w.2.2) = addLaw p r := by
    simp_laws [tripleLaw, addLaw]
  have e₃ : ℍ[fun w ↦ (w.1, w.1 + w.2.2); tripleLaw p q r] = ℍ p + ℍ r := by
    rw [← entropy_prodJoint, entropy_congr (Y := fun w ↦ (w.1, w.2.2)) _
      (fun w ↦ (w.1, w.2 - w.1)) (fun w ↦ (w.1, w.1 + w.2)) (fun w ↦ by simp) (fun w ↦ by simp)]
    simp_laws [tripleLaw, prodJoint]
  have e₄ : ℍ[fun w ↦ (w.1 + w.2.1, w.1 + w.2.2); tripleLaw p q r] ≤
      ℍ (addLaw p q) + ℍ (addLaw q r) := by
    rw [entropy_congr (Y := fun w ↦ (w.1 + w.2.1, w.2.1 + w.2.2)) _
      (fun w ↦ (w.1, w.1 + w.2)) (fun w ↦ (w.1, w.1 + w.2))
      (fun w ↦ by simp [add_comm w.1 w.2.1, ZModModule.add_add_add_cancel])
      (fun w ↦ by simp [ZModModule.add_add_add_cancel])]
    refine (shannonEntropy_le_add _).trans (le_of_eq ?_)
    congr 2 <;> simp_laws [tripleLaw, addLaw]
  rw [e₁, e₂, e₃] at h
  rw [ruzsaDist, ruzsaDist, ruzsaDist]
  linarith

private lemma ruzsaDist_addLaw_le (p₀ p r : PMF G) :
    ruzsaDist p₀ (addLaw p r) ≤ ruzsaDist p₀ p + (ℍ (addLaw p r) - ℍ p) / 2 := by
  have h := entropy_addLaw_addLaw_add_le p₀ p r
  rw [addLaw_assoc] at h
  rw [ruzsaDist, ruzsaDist]
  linarith

-- Conditioning on a variable raises the distance by at most half the mutual information.
private lemma sum_ruzsaDist_le {T : Type*} [Fintype T] (p₀ : PMF G) (κ : T → PMF G) (ρ : PMF T) :
    ∑ c, (ρ c).toReal * ruzsaDist p₀ (κ c) ≤ ruzsaDist p₀ (ρ.bind κ) +
      (ℍ (ρ.bind κ) - ∑ c, (ρ c).toReal * ℍ (κ c)) / 2 := by
  have h := sum_mul_entropy_le (fun c ↦ addLaw p₀ (κ c)) ρ
  have e₁ : (ρ.bind fun c ↦ addLaw p₀ (κ c)) = addLaw p₀ (ρ.bind κ) := by
    simp_laws [addLaw]
    rw [PMF.bind_comm]
  have e₂ : ∑ c, (ρ c).toReal * ruzsaDist p₀ (κ c) =
      ∑ c, (ρ c).toReal * ℍ (addLaw p₀ (κ c)) - ℍ p₀ / 2 -
        (∑ c, (ρ c).toReal * ℍ (κ c)) / 2 := by
    simp only [ruzsaDist, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
      Finset.sum_div, mul_div_assoc]
  rw [e₂, ruzsaDist, ← e₁]
  linarith

end Distance

/-! ### Pairs of laws that minimise the functional `tau` -/

section Minimiser

variable {G : Type*} [AddCommGroup G] [Fintype G]

-- The functional of `(p, q)` whose minimum over all pairs of laws the proof uses.
private noncomputable def tau (η : ℝ) (p₀ q₀ p q : PMF G) : ℝ :=
  ruzsaDist p q + η * (ruzsaDist p₀ p + ruzsaDist q₀ q)

private lemma exists_tau_le (η : ℝ) (p₀ q₀ : PMF G) :
    ∃ p q : PMF G, ∀ p' q' : PMF G, tau η p₀ q₀ p q ≤ tau η p₀ q₀ p' q' := by
  classical
  have hcont : Continuous fun w : StdSimplex ℝ G × StdSimplex ℝ G ↦
      tau η p₀ q₀ w.1.toPMF w.2.toPMF := by
    simp only [tau, ruzsaDist, shannonEntropy, toReal_addLaw_apply, StdSimplex.toReal_toPMF_apply]
    fun_prop
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMinOn
    ⟨(StdSimplex.single 0, StdSimplex.single 0), Set.mem_univ _⟩ hcont.continuousOn
  have surj (p : PMF G) : ∃ v : StdSimplex ℝ G, v.toPMF = p := by
    refine ⟨StdSimplex.ofWeights (fun x ↦ (p x).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (sum_toReal p), PMF.ext fun x ↦ ?_⟩
    rw [StdSimplex.toPMF_apply, StdSimplex.ofWeights_weights,
      ENNReal.ofReal_toReal (p.apply_ne_top x)]
  refine ⟨w.1.toPMF, w.2.toPMF, fun p' q' ↦ ?_⟩
  obtain ⟨u, rfl⟩ := surj p'
  obtain ⟨v, rfl⟩ := surj q'
  have h := hw (Set.mem_univ (u, v))
  exact h

variable {η : ℝ} {p₀ q₀ p q : PMF G}

-- Minimality, applied to the conditional laws `κ₁ c` and `κ₂ c` and averaged over `c`.
private lemma ruzsaDist_le_of_rows (hη : 0 ≤ η)
    (hmin : ∀ p' q' : PMF G, tau η p₀ q₀ p q ≤ tau η p₀ q₀ p' q')
    {T : Type*} [Fintype T] (ρ : PMF T) (κ₁ κ₂ : T → PMF G)
    (h₁ : ruzsaDist p₀ (ρ.bind κ₁) ≤ ruzsaDist p₀ p + (ℍ (ρ.bind κ₁) - ℍ p) / 2)
    (h₂ : ruzsaDist q₀ (ρ.bind κ₂) ≤ ruzsaDist q₀ q + (ℍ (ρ.bind κ₂) - ℍ q) / 2) :
    ruzsaDist p q ≤ ∑ c, (ρ c).toReal * ℍ (addLaw (κ₁ c) (κ₂ c)) -
        (∑ c, (ρ c).toReal * ℍ (κ₁ c)) / 2 - (∑ c, (ρ c).toReal * ℍ (κ₂ c)) / 2 +
      η / 2 * (2 * ℍ (ρ.bind κ₁) - ℍ p - ∑ c, (ρ c).toReal * ℍ (κ₁ c)) +
      η / 2 * (2 * ℍ (ρ.bind κ₂) - ℍ q - ∑ c, (ρ c).toReal * ℍ (κ₂ c)) := by
  have key : tau η p₀ q₀ p q ≤ ∑ c, (ρ c).toReal * tau η p₀ q₀ (κ₁ c) (κ₂ c) := by
    calc tau η p₀ q₀ p q = ∑ c, (ρ c).toReal * tau η p₀ q₀ p q := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (hmin _ _) ENNReal.toReal_nonneg
  have e : ∑ c, (ρ c).toReal * tau η p₀ q₀ (κ₁ c) (κ₂ c) =
      ∑ c, (ρ c).toReal * ℍ (addLaw (κ₁ c) (κ₂ c)) -
        (∑ c, (ρ c).toReal * ℍ (κ₁ c)) / 2 - (∑ c, (ρ c).toReal * ℍ (κ₂ c)) / 2 +
        η * (∑ c, (ρ c).toReal * ruzsaDist p₀ (κ₁ c)) +
        η * (∑ c, (ρ c).toReal * ruzsaDist q₀ (κ₂ c)) := by
    rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [tau, ruzsaDist]
    ring
  rw [e, tau] at key
  linarith [mul_le_mul_of_nonneg_left (sum_ruzsaDist_le p₀ κ₁ ρ) hη,
    mul_le_mul_of_nonneg_left (sum_ruzsaDist_le q₀ κ₂ ρ) hη,
    mul_le_mul_of_nonneg_left h₁ hη, mul_le_mul_of_nonneg_left h₂ hη]

-- Minimality, applied to `A` and `B` conditioned on `(A + B, S)`. The two conditional laws are
-- made independent and their sum is controlled by submodularity.
private lemma ruzsaDist_le_of_fibre [Module (ZMod 2) G] (hη : 0 ≤ η)
    (hmin : ∀ p' q' : PMF G, tau η p₀ q₀ p q ≤ tau η p₀ q₀ p' q')
    {Ω R : Type*} [Fintype R] (μ : PMF Ω) (A B : Ω → G) (S : Ω → R)
    (hA : ruzsaDist p₀ (μ.map A) ≤ ruzsaDist p₀ p + (ℍ[A; μ] - ℍ p) / 2)
    (hB : ruzsaDist q₀ (μ.map B) ≤ ruzsaDist q₀ q + (ℍ[B; μ] - ℍ q) / 2) :
    ruzsaDist p q ≤ 2 * ℍ[fun ω ↦ (A ω, S ω); μ] + 2 * ℍ[fun ω ↦ (B ω, S ω); μ] +
        2 * ℍ[fun ω ↦ (A ω + B ω, S ω); μ] - 3 * ℍ[S; μ] - 3 * ℍ[fun ω ↦ (A ω, B ω, S ω); μ] +
      η / 2 * (2 * ℍ[A; μ] - ℍ p - ℍ[fun ω ↦ (A ω, B ω, S ω); μ] +
        ℍ[fun ω ↦ (A ω + B ω, S ω); μ]) +
      η / 2 * (2 * ℍ[B; μ] - ℍ q - ℍ[fun ω ↦ (A ω, B ω, S ω); μ] +
        ℍ[fun ω ↦ (A ω + B ω, S ω); μ]) := by
  -- the law `J` of `((A + B, S), A)`, its first marginal `ρ` and its rows `κ`
  obtain ⟨J, hJ⟩ : ∃ J : PMF ((G × R) × G), J = μ.map fun ω ↦ ((A ω + B ω, S ω), A ω) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ := exists_channelJoint_eq J
  obtain ⟨ρ, hρ⟩ : ∃ ρ : PMF (G × R), ρ = J.map Prod.fst := ⟨_, rfl⟩
  rw [← hρ] at hκ
  have hρ' : ρ = μ.map fun ω ↦ (A ω + B ω, S ω) := by rw [hρ, hJ, PMF.map_comp]; rfl
  have hAB (ω : Ω) : A ω + (A ω + B ω) = B ω := by
    rw [← add_assoc, ZModModule.add_self, zero_add]
  have lA : ρ.bind κ = μ.map A := by rw [← channelJoint_snd, hκ, hJ, PMF.map_comp]; rfl
  have lB : (ρ.bind fun c ↦ (κ c).map (· + c.1)) = μ.map B := by
    have h : (channelJoint κ ρ).map (fun x ↦ x.2 + x.1.1) = μ.map B := by
      rw [hκ, hJ, PMF.map_comp]
      simp only [Function.comp_def, hAB]
    rw [← h]
    simp_laws [channelJoint]
  have key := ruzsaDist_le_of_rows hη hmin ρ κ (fun c ↦ (κ c).map (· + c.1)) (by rwa [lA])
    (by rwa [lB])
  simp only [lA, lB, shannonEntropy_map_of_injective _ _ (add_left_injective _)] at key
  -- the law `ν` of two copies of `A` that are independent given `(A + B, S)`
  obtain ⟨ν, hν⟩ : ∃ ν : PMF ((G × R) × G × G),
    ν = ρ.bind fun c ↦ (κ c).bind fun a ↦ (κ c).map fun a' ↦ (c, a, a') := ⟨_, rfl⟩
  have hν₁ : (ν.map fun w ↦ (w.1, w.2.1)) = μ.map fun ω ↦ ((A ω + B ω, S ω), A ω) := by
    rw [← hJ, ← hκ, hν]
    simp_laws [channelJoint]
  have hν₂ : (ν.map fun w ↦ (w.1, w.2.2)) = μ.map fun ω ↦ ((A ω + B ω, S ω), A ω) := by
    rw [← hJ, ← hκ, hν]
    simp_laws [channelJoint]
  have hν₀ : (ν.map fun w ↦ (w.1.1, w.1.2)) = ρ := by
    rw [hρ']
    exact map_comp_congr hν₁ Prod.fst
  have lS : (ν.map fun w ↦ w.1.2) = μ.map S := map_comp_congr hν₁ fun x ↦ x.1.2
  have lAS₁ : (ν.map fun w ↦ (w.2.1, w.1.2)) = μ.map fun ω ↦ (A ω, S ω) :=
    map_comp_congr hν₁ fun x ↦ (x.2, x.1.2)
  have lAS₂ : (ν.map fun w ↦ (w.2.2, w.1.2)) = μ.map fun ω ↦ (A ω, S ω) :=
    map_comp_congr hν₂ fun x ↦ (x.2, x.1.2)
  have lBS₁ : (ν.map fun w ↦ (w.2.1 + w.1.1, w.1.2)) = μ.map fun ω ↦ (B ω, S ω) := by
    simpa only [hAB] using map_comp_congr hν₁ fun x ↦ (x.2 + x.1.1, x.1.2)
  have lBS₂ : (ν.map fun w ↦ (w.2.2 + w.1.1, w.1.2)) = μ.map fun ω ↦ (B ω, S ω) := by
    simpa only [hAB] using map_comp_congr hν₂ fun x ↦ (x.2 + x.1.1, x.1.2)
  -- entropies expressed through the rows
  have eJ : ℍ[fun ω ↦ (A ω, B ω, S ω); μ] = ℍ ρ + ∑ c, (ρ c).toReal * ℍ (κ c) := by
    rw [← entropy_channelJoint, hκ, hJ]
    exact entropy_congr μ (fun x ↦ ((x.1 + x.2.1, x.2.2), x.1))
      (fun x ↦ (x.2, x.2 + x.1.1, x.1.2)) (fun ω ↦ rfl) (fun ω ↦ by simp only [hAB])
  have eV : ℍ[fun w ↦ (w.2.1 + (w.2.2 + w.1.1), w.1.1, w.1.2); ν] =
      ℍ ρ + ∑ c, (ρ c).toReal * ℍ (addLaw (κ c) ((κ c).map (· + c.1))) := by
    rw [← entropy_channelJoint, entropy_congr (Y := fun w ↦ (w.1, w.2.1 + (w.2.2 + w.1.1))) ν
      (fun x ↦ (x.2, x.1)) (fun x ↦ (x.2, x.1)) (fun w ↦ rfl) (fun w ↦ rfl), hν]
    simp_laws [channelJoint, addLaw]
  have eν : ℍ[fun w ↦ (w.2.1, w.2.1 + w.1.1, w.2.1 + (w.2.2 + w.1.1), w.1.2); ν] =
      ℍ ρ + 2 * ∑ c, (ρ c).toReal * ℍ (κ c) := by
    have h : ν = channelJoint (fun c ↦ prodJoint (κ c) (κ c)) ρ := by
      rw [hν]
      simp_laws [channelJoint, prodJoint]
    rw [shannonEntropy_map_of_injective ν _ (Function.LeftInverse.injective
      (g := fun x ↦ ((x.2.1 - x.1, x.2.2.2), x.1, x.2.2.1 - x.2.1)) fun w ↦ by simp), h,
      entropy_channelJoint, Finset.mul_sum]
    simp only [entropy_prodJoint, ← two_mul, mul_left_comm]
  -- submodularity, four times
  have s₁ := entropy_submodular ν (fun w ↦ w.2.1 + (w.2.2 + w.1.1)) (fun w ↦ w.1.1) (fun w ↦ w.1.2)
  have s₂ := entropy_submodular ν (fun w ↦ w.2.1) (fun w ↦ w.2.1 + w.1.1)
    (fun w ↦ (w.2.1 + (w.2.2 + w.1.1), w.1.2))
  have s₃ := entropy_submodular ν (fun w ↦ w.2.1) (fun w ↦ w.2.2 + w.1.1) (fun w ↦ w.1.2)
  have s₄ := entropy_submodular ν (fun w ↦ w.2.1 + w.1.1) (fun w ↦ w.2.2) (fun w ↦ w.1.2)
  have r₃ : ℍ[fun w ↦ (w.2.1, w.2.1 + (w.2.2 + w.1.1), w.1.2); ν] =
      ℍ[fun w ↦ (w.2.1, w.2.2 + w.1.1, w.1.2); ν] :=
    entropy_congr ν (fun x ↦ (x.1, x.2.1 - x.1, x.2.2)) (fun x ↦ (x.1, x.1 + x.2.1, x.2.2))
      (fun w ↦ by simp) (fun w ↦ rfl)
  have r₄ : ℍ[fun w ↦ (w.2.1 + w.1.1, w.2.1 + (w.2.2 + w.1.1), w.1.2); ν] =
      ℍ[fun w ↦ (w.2.1 + w.1.1, w.2.2, w.1.2); ν] :=
    entropy_congr ν (fun x ↦ (x.1, x.2.1 - x.1, x.2.2)) (fun x ↦ (x.1, x.1 + x.2.1, x.2.2))
      (fun w ↦ by simp) (fun w ↦ by simp [add_assoc, add_comm w.1.1])
  rw [eV, hν₀, lS] at s₁
  rw [eν, r₃, r₄] at s₂
  rw [lS, lAS₁, lBS₂] at s₃
  rw [lS, lAS₂, lBS₁] at s₄
  rw [← hρ', eJ]
  linarith

-- The joint law of four independent variables.
private noncomputable def quadLaw (p q r s : PMF G) : PMF (G × G × G × G) :=
  p.bind fun x ↦ q.bind fun y ↦ r.bind fun z ↦ s.map fun t ↦ (x, y, z, t)

omit [Fintype G] in
private lemma quadLaw_map_pair (p q r s : PMF G) :
    (quadLaw p q r s).map (fun w ↦ (w.1 + w.2.1, w.2.2.1 + w.2.2.2)) =
      prodJoint (addLaw p q) (addLaw r s) := by
  simp_laws [quadLaw, prodJoint, addLaw]

omit [Fintype G] in
private lemma quadLaw_map_sum (p q r s : PMF G) :
    (quadLaw p q r s).map (fun w ↦ w.1 + w.2.1 + (w.2.2.1 + w.2.2.2)) =
      addLaw (addLaw p q) (addLaw r s) := by
  simp_laws [quadLaw, addLaw]

omit [AddCommGroup G] [Fintype G] in
private lemma quadLaw_swap_left (p q r s : PMF G) :
    (quadLaw p q r s).map (fun w ↦ (w.2.1, w.1, w.2.2.1, w.2.2.2)) = quadLaw q p r s := by
  simp_laws [quadLaw]
  rw [PMF.bind_comm]

omit [AddCommGroup G] [Fintype G] in
private lemma quadLaw_swap_mid (p q r s : PMF G) :
    (quadLaw p q r s).map (fun w ↦ (w.1, w.2.2.1, w.2.1, w.2.2.2)) = quadLaw p r q s := by
  simp_laws [quadLaw]
  congr 1
  funext x
  rw [PMF.bind_comm]

omit [AddCommGroup G] [Fintype G] in
private lemma quadLaw_swap_right (p q r s : PMF G) :
    (quadLaw p q r s).map (fun w ↦ (w.1, w.2.1, w.2.2.2, w.2.2.1)) = quadLaw p q s r := by
  simp_laws [quadLaw]
  congr 1
  funext x
  congr 1
  funext y
  rw [PMF.bind_comm]

-- The conditional laws of `X` given `X + Y`, for independent `X` and `Y` with laws `p` and `q`.
private lemma exists_rows (p q : PMF G) : ∃ κ : G → PMF G,
    channelJoint κ (addLaw p q) = (prodJoint p q).map (fun w ↦ (w.1 + w.2, w.1)) ∧
      (addLaw p q).bind κ = p ∧
        ∑ c, (addLaw p q c).toReal * ℍ (κ c) = ℍ p + ℍ q - ℍ (addLaw p q) := by
  have h₁ : ((prodJoint p q).map fun w ↦ (w.1 + w.2, w.1)).map Prod.fst = addLaw p q := by
    simp_laws [prodJoint, addLaw]
  obtain ⟨κ, hκ⟩ := exists_channelJoint_eq ((prodJoint p q).map fun w ↦ (w.1 + w.2, w.1))
  rw [h₁] at hκ
  refine ⟨κ, hκ, ?_, ?_⟩
  · rw [← channelJoint_snd, hκ]
    simp_laws [prodJoint]
  · have h₂ := entropy_channelJoint κ (addLaw p q)
    rw [hκ, shannonEntropy_map_of_injective _ _ (Function.LeftInverse.injective
      (g := fun x ↦ (x.2, x.1 - x.2)) fun w ↦ by simp), entropy_prodJoint] at h₂
    linarith

-- Minimality, applied to `X` conditioned on `X + X'` and `Y` conditioned on `Y + Y'`, where `X`,
-- `X'`, `Y`, `Y'` are independent with laws `p`, `p'`, `q`, `q'`.
private lemma ruzsaDist_le_of_pairs (hη : 0 ≤ η)
    (hmin : ∀ p' q' : PMF G, tau η p₀ q₀ p q ≤ tau η p₀ q₀ p' q') (p' q' : PMF G) :
    ruzsaDist p q ≤
        ℍ[fun w ↦ ((w.1 + w.2.1, w.2.2.1 + w.2.2.2), w.1 + w.2.2.1); quadLaw p p' q q'] -
        (ℍ p + ℍ q + ℍ p' + ℍ q' + ℍ (addLaw p p') + ℍ (addLaw q q')) / 2 +
      η / 2 * (ℍ (addLaw p p') - ℍ p') + η / 2 * (ℍ (addLaw q q') - ℍ q') := by
  obtain ⟨κ₁, hκ₁, b₁, e₁⟩ := exists_rows p p'
  obtain ⟨κ₂, hκ₂, b₂, e₂⟩ := exists_rows q q'
  have lV : channelJoint (fun c : G × G ↦ addLaw (κ₁ c.1) (κ₂ c.2))
      (prodJoint (addLaw p p') (addLaw q q')) = (quadLaw p p' q q').map fun w ↦
        ((w.1 + w.2.1, w.2.2.1 + w.2.2.2), w.1 + w.2.2.1) := by
    have h : channelJoint (fun c : G × G ↦ addLaw (κ₁ c.1) (κ₂ c.2))
        (prodJoint (addLaw p p') (addLaw q q')) = (channelJoint κ₁ (addLaw p p')).bind fun u ↦
          (channelJoint κ₂ (addLaw q q')).map fun v ↦ ((u.1, v.1), u.2 + v.2) := by
      generalize addLaw p p' = ρ₁
      generalize addLaw q q' = ρ₂
      simp_laws [channelJoint, prodJoint, addLaw]
      congr 1
      funext c
      rw [PMF.bind_comm]
    rw [h, hκ₁, hκ₂]
    simp_laws [quadLaw, prodJoint]
  generalize addLaw p p' = ρ₁ at *
  generalize addLaw q q' = ρ₂ at *
  have m₁ : (prodJoint ρ₁ ρ₂).map Prod.fst = ρ₁ := by simp_laws [prodJoint]
  have m₂ : (prodJoint ρ₁ ρ₂).map Prod.snd = ρ₂ := by simp_laws [prodJoint]
  have b₁' : ((prodJoint ρ₁ ρ₂).bind fun c ↦ κ₁ c.1) = p :=
    (PMF.bind_map _ Prod.fst κ₁).symm.trans (m₁.symm ▸ b₁)
  have b₂' : ((prodJoint ρ₁ ρ₂).bind fun c ↦ κ₂ c.2) = q :=
    (PMF.bind_map _ Prod.snd κ₂).symm.trans (m₂.symm ▸ b₂)
  have key := ruzsaDist_le_of_rows hη hmin (prodJoint ρ₁ ρ₂) (fun c ↦ κ₁ c.1) (fun c ↦ κ₂ c.2)
    (by rw [b₁']; simp) (by rw [b₂']; simp)
  have eV := entropy_channelJoint (fun c : G × G ↦ addLaw (κ₁ c.1) (κ₂ c.2)) (prodJoint ρ₁ ρ₂)
  rw [lV, entropy_prodJoint] at eV
  rw [b₁', b₂', sum_toReal_mul_comp _ Prod.fst fun c ↦ ℍ (κ₁ c),
    sum_toReal_mul_comp _ Prod.snd fun c ↦ ℍ (κ₂ c), m₁, m₂, e₁, e₂] at key
  linarith

-- The seven bounds found in `ruzsaDist_eq_zero`, added with nonnegative weights.
private lemma nonpos_of_bounds {η k h₁ h₂ a b₁ b₂ s J : ℝ} (hη : 0 ≤ η)
    (hη' : η ^ 2 + 8 * η < 1) (ha : a = k + h₁ / 2 + h₂ / 2)
    (m₁ : k ≤ s - a + η * ((a - h₁) / 2 + (a - h₂) / 2))
    (m₂ : k ≤ J - (h₁ + h₂ + h₂ + h₁ + a + a) / 2 + η / 2 * (a - h₂) + η / 2 * (a - h₁))
    (m₃ : k ≤ s - b₁ / 2 - b₂ / 2 + η * ((b₁ - h₁) / 2 + (b₂ - h₂) / 2))
    (m₄ : k ≤ J - (h₁ + h₂ + h₁ + h₂ + b₁ + b₂) / 2 + η / 2 * (b₁ - h₁) + η / 2 * (b₂ - h₂))
    (e₁ : k ≤ 2 * (b₁ + b₂) + 2 * (2 * a) + 2 * (2 * a) - 3 * s - 3 * J +
      η / 2 * (2 * b₁ - h₁ - J + 2 * a) + η / 2 * (2 * a - h₂ - J + 2 * a))
    (e₂ : k ≤ 2 * (2 * a) + 2 * (b₁ + b₂) + 2 * (2 * a) - 3 * s - 3 * J +
      η / 2 * (2 * a - h₁ - J + 2 * a) + η / 2 * (2 * b₂ - h₂ - J + 2 * a))
    (e₃ : k ≤ 2 * (2 * a) + 2 * (2 * a) + 2 * (b₁ + b₂) - 3 * s - 3 * J +
      η / 2 * (2 * a - h₁ - J + (b₁ + b₂)) + η / 2 * (2 * a - h₂ - J + (b₁ + b₂))) :
    k ≤ 0 := by
  subst ha
  have hη₁ : 0 < 1 - η := by nlinarith
  have key : (1 - η) * (1 - 8 * η - η ^ 2) * k ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left m₁ (by nlinarith : 0 ≤ 1 - 11 * η / 3),
      mul_le_mul_of_nonneg_left m₂ (by nlinarith : 0 ≤ 1 - 8 * η / 3 - η ^ 2),
      mul_le_mul_of_nonneg_left m₃ (by positivity : 0 ≤ 2 + 2 * η / 3),
      mul_le_mul_of_nonneg_left m₄ (by positivity : 0 ≤ 2 + 2 * η / 3),
      mul_le_mul_of_nonneg_left e₁ hη₁.le, mul_le_mul_of_nonneg_left e₂ hη₁.le,
      mul_le_mul_of_nonneg_left e₃ hη₁.le]
  exact nonpos_of_mul_nonpos_right key (mul_pos hη₁ (by linarith))

-- A minimising pair is at distance zero. Below, `(x₁, x₂, y₁, y₂)` has law `quadLaw p q p q`.
private lemma ruzsaDist_eq_zero [Module (ZMod 2) G] (hη : 0 ≤ η) (hη' : η ^ 2 + 8 * η < 1)
    (hmin : ∀ p' q' : PMF G, tau η p₀ q₀ p q ≤ tau η p₀ q₀ p' q') : ruzsaDist p q = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : PMF (G × G × G × G), μ = quadLaw p q p q := ⟨_, rfl⟩
  -- permutations of the four variables
  have hμ₂₃ : (μ.map fun w ↦ (w.1, w.2.2.1, w.2.1, w.2.2.2)) = quadLaw p p q q := by
    rw [hμ, quadLaw_swap_mid]
  have hμ₂₄ : (μ.map fun w ↦ (w.1, w.2.2.2, w.2.1, w.2.2.1)) = quadLaw p q q p := by
    rw [← quadLaw_swap_mid, ← quadLaw_swap_right, hμ, PMF.map_comp]; rfl
  have hμ₁₃ : (μ.map fun w ↦ (w.2.2.1, w.2.1, w.1, w.2.2.2)) = quadLaw p q p q := by
    rw [← quadLaw_swap_mid, ← quadLaw_swap_left, ← quadLaw_swap_mid, hμ, PMF.map_comp,
      PMF.map_comp]
    rfl
  -- the sum `S` of all four variables
  obtain ⟨S, hS⟩ : ∃ S : G × G × G × G → G, S = fun w ↦ w.1 + w.2.1 + (w.2.2.1 + w.2.2.2) :=
    ⟨_, rfl⟩
  have S₁ : addLaw (addLaw p q) (addLaw q p) = μ.map S := by
    rw [← quadLaw_map_sum, ← hμ₂₄, PMF.map_comp, hS]
    congr 1; funext w; simp only [Function.comp_def]; abel
  have S₂ : addLaw (addLaw p p) (addLaw q q) = μ.map S := by
    rw [← quadLaw_map_sum, ← hμ₂₃, PMF.map_comp, hS]
    congr 1; funext w; simp only [Function.comp_def]; abel
  -- the sums of two variables
  have hc : addLaw q p = addLaw p q := addLaw_comm q p
  have L₁ : (μ.map fun w ↦ w.1 + w.2.1) = addLaw p q := by
    rw [hμ]
    simp_laws [quadLaw, addLaw]
  have L₂ : (μ.map fun w ↦ w.2.2.1 + w.2.1) = addLaw q p := by
    rw [hμ]
    simp_laws [quadLaw, addLaw, add_comm]
  have L₃ : (μ.map fun w ↦ w.1 + w.2.2.1) = addLaw p p := by
    rw [hμ]
    simp_laws [quadLaw, addLaw]
  have L₄ : (μ.map fun w ↦ w.2.1 + w.2.2.2) = addLaw q q := by
    rw [hμ]
    simp_laws [quadLaw, addLaw]
  -- pairs of complementary sums are independent
  have P₁ : ℍ[fun w ↦ (w.1 + w.2.1, w.2.2.1 + w.2.2.2); μ] = 2 * ℍ (addLaw p q) := by
    rw [two_mul, ← entropy_prodJoint, hμ, quadLaw_map_pair]
  have P₂ : ℍ[fun w ↦ (w.2.2.1 + w.2.1, w.1 + w.2.2.2); μ] = 2 * ℍ (addLaw p q) := by
    rw [two_mul, ← entropy_prodJoint, ← quadLaw_map_pair, ← hμ₁₃, PMF.map_comp]; rfl
  have P₃ : ℍ[fun w ↦ (w.1 + w.2.2.1, w.2.1 + w.2.2.2); μ] = ℍ (addLaw p p) + ℍ (addLaw q q) := by
    rw [← entropy_prodJoint, ← quadLaw_map_pair, ← hμ₂₃, PMF.map_comp]; rfl
  have C₁ : ℍ[fun w ↦ (w.1 + w.2.1, S w); μ] = 2 * ℍ (addLaw p q) := by
    rw [← P₁, hS]
    exact entropy_congr μ (fun u ↦ (u.1, u.2 - u.1)) (fun u ↦ (u.1, u.1 + u.2))
      (fun w ↦ by simp) (fun w ↦ rfl)
  have C₂ : ℍ[fun w ↦ (w.2.2.1 + w.2.2.2, S w); μ] = 2 * ℍ (addLaw p q) := by
    rw [← P₁, hS]
    exact entropy_congr μ (fun u ↦ (u.2 - u.1, u.1)) (fun u ↦ (u.2, u.1 + u.2))
      (fun w ↦ by simp) (fun w ↦ rfl)
  have C₃ : ℍ[fun w ↦ (w.2.2.1 + w.2.1, S w); μ] = 2 * ℍ (addLaw p q) := by
    rw [← P₂, hS]
    exact entropy_congr μ (fun u ↦ (u.1, u.2 - u.1)) (fun u ↦ (u.1, u.1 + u.2))
      (fun w ↦ by ext <;> simp; abel) (fun w ↦ by ext <;> simp; abel)
  have C₄ : ℍ[fun w ↦ (w.1 + w.2.2.1, S w); μ] = ℍ (addLaw p p) + ℍ (addLaw q q) := by
    rw [← P₃, hS]
    exact entropy_congr μ (fun u ↦ (u.1, u.2 - u.1)) (fun u ↦ (u.1, u.1 + u.2))
      (fun w ↦ by ext <;> simp; abel) (fun w ↦ by ext <;> simp; abel)
  have C₅ : ℍ[fun w ↦ (w.2.1 + w.2.2.2, S w); μ] = ℍ (addLaw p p) + ℍ (addLaw q q) := by
    rw [← P₃, hS]
    exact entropy_congr μ (fun u ↦ (u.2 - u.1, u.1)) (fun u ↦ (u.2, u.1 + u.2))
      (fun w ↦ by ext <;> simp; abel) (fun w ↦ by ext <;> simp; abel)
  -- the entropy `J` of `(x₁ + x₂, y₁ + x₂, S)`, which determines each triple in `D₁`, …, `D₄` and
  -- is determined by it
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ℍ[fun w ↦ (w.1 + w.2.1, w.2.2.1 + w.2.1, S w); μ] := ⟨_, rfl⟩
  have q₁ (w : G × G × G × G) : w.1 + w.2.2.1 + (w.2.2.1 + w.2.1) = w.1 + w.2.1 :=
    ZModModule.add_add_add_cancel _ _ _
  have q₂ (w : G × G × G × G) : w.2.2.1 + w.2.1 + (w.2.1 + w.2.2.2) = w.2.2.1 + w.2.2.2 :=
    ZModModule.add_add_add_cancel _ _ _
  have q₃ (w : G × G × G × G) : w.1 + w.2.1 + (w.2.2.1 + w.2.1) = w.1 + w.2.2.1 := by
    rw [add_comm w.2.2.1, ZModModule.add_add_add_cancel]
  have D₁ : ℍ[fun w ↦ (w.1 + w.2.2.1, w.2.2.1 + w.2.1, S w); μ] = J := by
    rw [hJ]
    exact entropy_congr μ (fun u ↦ (u.1 + u.2.1, u.2)) (fun u ↦ (u.1 + u.2.1, u.2))
      (fun w ↦ by simp only [q₁]) (fun w ↦ by simp only [q₃])
  have D₂ : ℍ[fun w ↦ (w.2.2.1 + w.2.1, w.2.1 + w.2.2.2, S w); μ] = J := by
    rw [hJ, hS]
    exact entropy_congr μ (fun u ↦ (u.2.2 - (u.1 + u.2.1), u.1, u.2.2))
      (fun u ↦ (u.2.1, u.2.2 - u.1 + u.2.1, u.2.2)) (fun w ↦ by simp [q₂])
      (fun w ↦ by simp [add_comm w.2.2.1 w.2.2.2, add_comm w.2.1, ZModModule.add_add_add_cancel])
  have D₃ : ℍ[fun w ↦ ((w.1 + w.2.2.2, w.2.1 + w.2.2.1), w.1 + w.2.1); μ] = J := by
    rw [hJ, hS]
    exact entropy_congr μ (fun u ↦ (u.2, u.1.2, u.1.1 + u.1.2))
      (fun u ↦ ((u.2.2 - u.2.1, u.2.1), u.1))
      (fun w ↦ by ext <;> simp <;> abel) (fun w ↦ by ext <;> simp <;> abel)
  have D₄ : ℍ[fun w ↦ ((w.1 + w.2.2.1, w.2.1 + w.2.2.2), w.1 + w.2.1); μ] = J := by
    rw [hJ, hS]
    exact entropy_congr μ (fun u ↦ (u.2, u.2 + u.1.1, u.1.1 + u.1.2))
      (fun u ↦ ((u.1 + u.2.1, u.2.2 - (u.1 + u.2.1)), u.1))
      (fun w ↦ by simp only [add_comm w.1 w.2.1, ZModModule.add_add_add_cancel,
        add_comm w.2.1 w.2.2.1, add_add_add_comm w.1 w.2.2.1])
      (fun w ↦ by simp only [q₃, add_add_add_comm w.1 w.2.1, add_sub_cancel_left])
  -- minimality for independent pairs
  have hS₁ : ruzsaDist (addLaw p q) (addLaw q p) = ℍ[S; μ] - ℍ (addLaw p q) := by
    rw [ruzsaDist, S₁, hc]
    ring
  have hS₂ : ruzsaDist (addLaw p p) (addLaw q q) =
      ℍ[S; μ] - ℍ (addLaw p p) / 2 - ℍ (addLaw q q) / 2 := by
    rw [ruzsaDist, S₂]
  have m₁ := hmin (addLaw p q) (addLaw q p)
  have m₂ := ruzsaDist_le_of_pairs hη hmin q p
  have m₃ := hmin (addLaw p p) (addLaw q q)
  have m₄ := ruzsaDist_le_of_pairs hη hmin p q
  have n₁ := mul_le_mul_of_nonneg_left
    (add_le_add (ruzsaDist_addLaw_le p₀ p q) (ruzsaDist_addLaw_le q₀ q p)) hη
  have n₃ := mul_le_mul_of_nonneg_left
    (add_le_add (ruzsaDist_addLaw_le p₀ p p) (ruzsaDist_addLaw_le q₀ q q)) hη
  rw [tau, tau, hS₁, hc] at m₁
  rw [← hμ₂₄, PMF.map_comp] at m₂
  rw [tau, tau, hS₂] at m₃
  rw [← hμ₂₃, PMF.map_comp] at m₄
  simp only [Function.comp_def] at m₂ m₄
  rw [D₃, hc] at m₂
  rw [D₄] at m₄
  rw [hc] at n₁
  -- minimality for conditionally independent pairs
  have e₁ := ruzsaDist_le_of_fibre hη hmin μ (fun w ↦ w.1 + w.2.2.1) (fun w ↦ w.2.2.1 + w.2.1) S
    (by rw [L₃]; exact ruzsaDist_addLaw_le p₀ p p) (by rw [L₂]; exact ruzsaDist_addLaw_le q₀ q p)
  have e₂ := ruzsaDist_le_of_fibre hη hmin μ (fun w ↦ w.2.2.1 + w.2.1) (fun w ↦ w.2.1 + w.2.2.2) S
    (by rw [L₂, hc]; exact ruzsaDist_addLaw_le p₀ p q)
    (by rw [L₄]; exact ruzsaDist_addLaw_le q₀ q q)
  have e₃ := ruzsaDist_le_of_fibre hη hmin μ (fun w ↦ w.1 + w.2.1) (fun w ↦ w.2.2.1 + w.2.1) S
    (by rw [L₁]; exact ruzsaDist_addLaw_le p₀ p q) (by rw [L₂]; exact ruzsaDist_addLaw_le q₀ q p)
  simp only [q₁, C₄, C₃, C₁, D₁, L₃, L₂, hc] at e₁
  simp only [q₂, C₃, C₅, C₂, D₂, L₂, L₄, hc] at e₂
  simp only [q₃, C₁, C₃, C₄, ← hJ, L₁, L₂, hc] at e₃
  refine le_antisymm (nonpos_of_bounds (h₁ := ℍ p) (h₂ := ℍ q) (a := ℍ (addLaw p q))
    (b₁ := ℍ (addLaw p p)) (b₂ := ℍ (addLaw q q)) (s := ℍ[S; μ]) (J := J) hη hη'
    ?_ ?_ ?_ ?_ ?_ e₁ e₂ e₃) (ruzsaDist_nonneg p q)
  · rw [ruzsaDist]
    ring
  all_goals linarith

end Minimiser

/-! ### Laws at distance zero and the entropic theorem -/

section Subgroup

variable {G : Type*} [AddCommGroup G] [Fintype G]

-- The uniform law on a subgroup.
private noncomputable def subgroupLaw (H : AddSubgroup G) : PMF G :=
  PMF.uniformFinset (H : Set G).toFinite.toFinset
    ((H : Set G).toFinite.toFinset_nonempty.mpr ⟨0, H.zero_mem⟩)

private lemma entropy_subgroupLaw (H : AddSubgroup G) :
    ℍ (subgroupLaw H) = logb 2 (Nat.card H) := by
  rw [subgroupLaw, entropy_uniformFinset, ← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
  rfl

open Classical in
private lemma subgroupLaw_apply (H : AddSubgroup G) (x : G) :
    subgroupLaw H x = if x ∈ H then (Nat.card H : ℝ≥0∞)⁻¹ else 0 := by
  rw [subgroupLaw, PMF.uniformFinset_apply, ← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
  simp only [Set.Finite.mem_toFinset, SetLike.mem_coe]
  rfl

private lemma subgroupLaw_sub (H : AddSubgroup G) {u : G} (hu : u ∈ H) (x : G) :
    subgroupLaw H (x - u) = subgroupLaw H x := by
  classical
  rw [subgroupLaw_apply, subgroupLaw_apply]
  exact ite_congr (propext <| by rw [← H.add_mem_cancel_right hu, sub_add_cancel])
    (fun _ ↦ rfl) fun _ ↦ rfl

-- If `H(X + Y) = H(X)` for independent `X` and `Y`, then `X + y` has the law of `X + Y` for every
-- possible value `y` of `Y`.
private lemma apply_sub_eq_of_entropy_eq {p q : PMF G} (h : ℍ (addLaw p q) = ℍ p) {y : G}
    (hy : q y ≠ 0) (z : G) : p (z - y) = addLaw p q z := by
  obtain ⟨μ, hμ⟩ : ∃ μ : PMF (G × G), μ = channelJoint (fun y ↦ p.map (y + ·)) q := ⟨_, rfl⟩
  have h₁ : μ.map Prod.fst = q := hμ ▸ channelJoint_fst _ _
  have h₂ : μ.map Prod.snd = addLaw p q := by rw [hμ, channelJoint_snd, addLaw_comm, addLaw]
  have hinj : Function.Injective fun u : G × G ↦ (u.2, u.1, ()) :=
    Function.LeftInverse.injective (g := fun x ↦ (x.2.1, x.1)) fun _ ↦ rfl
  have hunit (X : G × G → G) : ℍ[fun u ↦ (X u, ()); μ] = ℍ[X; μ] :=
    entropy_congr μ Prod.fst (fun x ↦ (x, ())) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hI : finiteConditionalMutualInformation (μ.map fun u ↦ (u.2, u.1, ())) = 0 := by
    have e₁ := hunit Prod.fst
    have e₂ := hunit Prod.snd
    have e₃ : ℍ μ = ℍ q + ℍ p := by
      rw [hμ, entropy_channelJoint]
      simp only [shannonEntropy_map_of_injective p _ (add_right_injective _), ← Finset.sum_mul,
        sum_toReal, one_mul]
    have e₄ := shannonEntropy_map_const μ ()
    rw [h₁] at e₁
    rw [h₂] at e₂
    rw [finiteConditionalMutualInformation_eq, PMF.map_comp, PMF.map_comp, PMF.map_comp,
      shannonEntropy_map_of_injective μ _ hinj, e₃]
    simp only [Function.comp_def, Function.const_def] at e₄ ⊢
    rw [e₁, e₂, e₄, h]
    ring
  have key := (finiteConditionalMutualInformation_eq_zero_iff _).mp hI z y ()
  have k₁ : (μ.map fun u ↦ (u.2, u.1, ())) (z, y, ()) = q y * p (z - y) := by
    rw [map_apply_of_injective μ hinj (y, z), hμ, channelJoint_apply, map_add_apply]
  have k₂ (r : PMF Unit) : r () = 1 := by
    rw [← r.tsum_coe, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have k₃ (X : G × G → G) (x : G) : (μ.map fun u ↦ (X u, ())) (x, ()) = (μ.map X) x := by
    rw [← map_apply_of_injective (μ.map X) (f := fun x ↦ (x, ()))
      (fun a b hab ↦ congrArg Prod.fst hab) x, PMF.map_comp]
    rfl
  have k₄ := k₃ Prod.fst y
  have k₅ := k₃ Prod.snd z
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp] at key
  simp only [Function.comp_def] at key
  rw [k₁, k₂, mul_one, k₄, k₅, h₁, h₂, mul_comm] at key
  exact (ENNReal.mul_left_inj hy (PMF.apply_ne_top q y)).mp key

private lemma exists_addSubgroup_of_ruzsaDist_eq_zero [Module (ZMod 2) G] {p q : PMF G}
    (h : ruzsaDist p q = 0) :
    ∃ H : AddSubgroup G, ruzsaDist p (subgroupLaw H) = 0 ∧ ruzsaDist q (subgroupLaw H) = 0 := by
  have h₀ := h
  have h₁ := entropy_le_addLaw_left p q
  have h₂ := entropy_le_addLaw_right p q
  rw [ruzsaDist] at h₀
  have e₁ : ℍ (addLaw p q) = ℍ p := by linarith
  -- the subgroup of the periods of `p`
  obtain ⟨H, hH⟩ : ∃ H : AddSubgroup G, ∀ u, u ∈ H ↔ ∀ z, p (z + u) = p z :=
    ⟨{  carrier := {u | ∀ z, p (z + u) = p z}
        zero_mem' := fun z ↦ by rw [add_zero]
        add_mem' := fun {a b} ha hb z ↦ by rw [← add_assoc, hb, ha]
        neg_mem' := fun {a} ha z ↦ by simpa using (ha (z + -a)).symm }, fun _ ↦ Iff.rfl⟩
  obtain ⟨y₀, hy₀⟩ := q.support_nonempty
  rw [PMF.mem_support_iff] at hy₀
  have hq (y : G) (hy : q y ≠ 0) : y - y₀ ∈ H := by
    rw [hH]
    intro z
    have a₁ := apply_sub_eq_of_entropy_eq e₁ hy₀ (z + y)
    have a₂ := apply_sub_eq_of_entropy_eq e₁ hy (z + y)
    rw [add_sub_assoc] at a₁
    rw [a₁, ← a₂, add_sub_cancel_right]
  have hpH : addLaw p (subgroupLaw H) = p := by
    rw [addLaw_comm, addLaw, bind_congr_support (g := fun _ ↦ p), PMF.bind_const]
    intro u hu
    ext z
    have huH : u ∈ H := by
      by_contra h'
      classical
      exact hu (by rw [subgroupLaw_apply, ite_eq_right h'])
    rw [map_add_apply, sub_eq_add_neg]
    exact (hH _).mp (H.neg_mem huH) z
  have hqH : addLaw q (subgroupLaw H) = (subgroupLaw H).map (y₀ + ·) := by
    rw [addLaw, bind_congr_support (g := fun _ ↦ (subgroupLaw H).map (y₀ + ·)), PMF.bind_const]
    intro y hy
    ext z
    rw [map_add_apply, map_add_apply, ← subgroupLaw_sub H (hq y hy) (z - y₀)]
    congr 1
    abel
  have hqle : ℍ q ≤ logb 2 (Nat.card H) := by
    have h := entropy_le_addLaw_left q (subgroupLaw H)
    rwa [hqH, shannonEntropy_map_of_injective _ _ (add_right_injective y₀),
      entropy_subgroupLaw] at h
  have hp : ruzsaDist p (subgroupLaw H) = 0 := by
    refine le_antisymm ?_ (ruzsaDist_nonneg _ _)
    rw [ruzsaDist, hpH, entropy_subgroupLaw]
    linarith
  refine ⟨H, hp, le_antisymm ?_ (ruzsaDist_nonneg _ _)⟩
  have h₃ := ruzsaDist_triangle q p (subgroupLaw H)
  rwa [ruzsaDist_comm q p, h, hp, add_zero] at h₃

-- The entropic polynomial Freiman–Ruzsa theorem.
private lemma exists_addSubgroup_ruzsaDist_le [Module (ZMod 2) G] {η : ℝ} (hη : 0 < η)
    (hη' : η ^ 2 + 8 * η < 1) (p₀ q₀ : PMF G) :
    ∃ H : AddSubgroup G, ruzsaDist p₀ (subgroupLaw H) + ruzsaDist q₀ (subgroupLaw H) ≤
      (η⁻¹ + 2) * ruzsaDist p₀ q₀ := by
  obtain ⟨p, q, hmin⟩ := exists_tau_le η p₀ q₀
  have h₀ := ruzsaDist_eq_zero hη.le hη' hmin
  obtain ⟨H, hp, hq⟩ := exists_addSubgroup_of_ruzsaDist_eq_zero h₀
  refine ⟨H, le_of_mul_le_mul_left ?_ hη⟩
  have h₁ := hmin q₀ p₀
  rw [tau, tau, h₀, ruzsaDist_comm q₀ p₀] at h₁
  have h₂ := ruzsaDist_triangle p₀ p (subgroupLaw H)
  have h₃ := ruzsaDist_triangle q₀ q (subgroupLaw H)
  calc η * (ruzsaDist p₀ (subgroupLaw H) + ruzsaDist q₀ (subgroupLaw H))
      ≤ η * (ruzsaDist p₀ p + ruzsaDist q₀ q) := by gcongr <;> linarith
    _ ≤ ruzsaDist p₀ q₀ + η * (ruzsaDist p₀ q₀ + ruzsaDist p₀ q₀) := by linarith
    _ = η * ((η⁻¹ + 2) * ruzsaDist p₀ q₀) := by field_simp; ring

end Subgroup

/-! ### From the entropic theorem to coset covers -/

section Covering

variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma covByVAdd_of_ncard_add_le {S B : Set G} {H : AddSubgroup G} (hB : B.Nonempty)
    (hBH : ∀ b ∈ B, ∀ b' ∈ B, b - b' ∈ H) {T : ℝ} (hT : ((S + B).ncard : ℝ) ≤ T * B.ncard) :
    CovByVAdd G T S (H : Set G) := by
  obtain ⟨F, -, hF, hSF, hfin⟩ := Set.ruzsa_covering_add S.toFinite B.toFinite hB
    (by rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq])
  refine ⟨hfin.toFinset, by rwa [← Set.ncard_eq_toFinset_card F hfin], fun a ha ↦ ?_⟩
  obtain ⟨f, hf, d, ⟨b, hb, b', hb', rfl⟩, rfl⟩ := hSF ha
  exact ⟨f, by simpa using hf, _, hBH b hb b' hb', rfl⟩

private lemma exists_covByVAdd_of_ruzsaDist_le [Fintype G] [Module (ZMod 2) G] {A : Finset G}
    (hA : A.Nonempty) {K : ℝ} (hK0 : 0 < K)
    (hK : (((A : Set G) + (A : Set G)).ncard : ℝ) ≤ K * A.card) (H : AddSubgroup G)
    (hH : 2 * ruzsaDist (PMF.uniformFinset A hA) (subgroupLaw H) ≤ 11 * logb 2 K) :
    ∃ H' : AddSubgroup G, Nat.card H' ≤ A.card ∧
      CovByVAdd G (2 * K ^ 12) (A : Set G) (H' : Set G) := by
  classical
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hH0 : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = K ^ 11 := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ pow_pos hK0 11
  have hKL : K ^ 12 = L * K := by rw [hL, ← pow_succ]
  have hlogL : logb 2 L = 11 * logb 2 K := by rw [hL, logb_pow, Nat.cast_ofNat]
  -- the sizes of `A` and `H` are comparable
  have eA := entropy_uniformFinset A hA
  have eH := entropy_subgroupLaw H
  have eAH : ℍ (addLaw (PMF.uniformFinset A hA) (subgroupLaw H)) =
      ruzsaDist (PMF.uniformFinset A hA) (subgroupLaw H) + logb 2 A.card / 2 +
        logb 2 (Nat.card H) / 2 := by
    rw [ruzsaDist, eA, eH]
    ring
  have hHA : (Nat.card H : ℝ) ≤ L * A.card := by
    have h := entropy_le_addLaw_right (PMF.uniformFinset A hA) (subgroupLaw H)
    rw [eAH, eH] at h
    refine (logb_le_logb one_lt_two hH0 (mul_pos hL0 hA0)).mp ?_
    rw [logb_mul hL0.ne' hA0.ne', hlogL]
    linarith
  have hAH : (A.card : ℝ) ≤ L * Nat.card H := by
    have h := entropy_le_addLaw_left (PMF.uniformFinset A hA) (subgroupLaw H)
    rw [eAH, eA] at h
    refine (logb_le_logb one_lt_two hA0 (mul_pos hL0 hH0)).mp ?_
    rw [logb_mul hL0.ne' hH0.ne', hlogL]
    linarith
  -- some translate of `H` meets `A` in a large set `B`
  obtain ⟨x, hx⟩ := Finite.exists_max fun x ↦
    (addLaw (PMF.uniformFinset A hA) (subgroupLaw H) x).toReal
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
    M = (addLaw (PMF.uniformFinset A hA) (subgroupLaw H) x).toReal := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    obtain ⟨a, ha⟩ := (addLaw (PMF.uniformFinset A hA) (subgroupLaw H)).support_nonempty
    exact hM ▸ (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha)
      (PMF.apply_ne_top _ a)).trans_le (hx a)
  have hlogM := negLogb_le_shannonEntropy _ hx
  rw [← hM, eAH] at hlogM
  obtain ⟨B, hB⟩ : ∃ B : Finset G, B = A.filter fun a ↦ x - a ∈ H := ⟨_, rfl⟩
  have hMB : M * (A.card * Nat.card H) = B.card := by
    have h (a : G) : (PMF.uniformFinset A hA a).toReal * (subgroupLaw H (x - a)).toReal =
        if a ∈ B then (A.card : ℝ)⁻¹ * (Nat.card H : ℝ)⁻¹ else 0 := by
      simp only [PMF.uniformFinset_apply, subgroupLaw_apply, hB, Finset.mem_filter]
      by_cases h₁ : a ∈ A <;> by_cases h₂ : x - a ∈ H <;> simp [h₁, h₂]
    rw [hM, toReal_addLaw_apply]
    simp only [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hB0 : (0 : ℝ) < B.card := hMB ▸ mul_pos hM0 (mul_pos hA0 hH0)
  have hBL : (A.card : ℝ) * Nat.card H ≤ L * (B.card : ℝ) ^ 2 := by
    have h : logb 2 1 ≤ logb 2 (L * (A.card * Nat.card H * M ^ 2)) := by
      rw [logb_one, logb_mul hL0.ne' (by positivity), logb_mul (by positivity) (by positivity),
        logb_mul hA0.ne' hH0.ne', logb_pow, hlogL]
      push_cast
      linarith
    calc (A.card : ℝ) * Nat.card H = A.card * Nat.card H * 1 := (mul_one _).symm
      _ ≤ A.card * Nat.card H * (L * (A.card * Nat.card H * M ^ 2)) := by
        gcongr
        exact (logb_le_logb one_lt_two one_pos (by positivity)).mp h
      _ = L * (B.card : ℝ) ^ 2 := by rw [← hMB]; ring
  -- few translates of `H` cover `A`
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = K * A.card / B.card := ⟨_, rfl⟩
  have hTB : T * B.card = K * A.card := by rw [hT, div_mul_cancel₀ _ hB0.ne']
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hcov : CovByVAdd G T (A : Set G) (H : Set G) := by
    have hBA : (B : Set G) ⊆ A := by rw [hB]; exact_mod_cast Finset.filter_subset _ A
    refine covByVAdd_of_ncard_add_le (B := (B : Set G))
      (Finset.coe_nonempty.mpr (Finset.card_pos.mp (Nat.cast_pos.mp hB0)))
      (fun b hb b' hb' ↦ ?_) ?_
    · rw [Finset.mem_coe, hB, Finset.mem_filter] at hb hb'
      simpa using H.sub_mem hb'.2 hb.2
    · rw [Set.ncard_coe_finset, hTB]
      exact le_trans (Nat.cast_le.mpr
        (Set.ncard_le_ncard (Set.add_subset_add_left hBA) (Set.toFinite _))) hK
  have hTH : T ^ 2 * Nat.card H ≤ K ^ 2 * L * A.card := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hB0 2)
    calc T ^ 2 * Nat.card H * (B.card : ℝ) ^ 2 = (T * B.card) ^ 2 * Nat.card H := by ring
      _ = K ^ 2 * A.card * (A.card * Nat.card H) := by rw [hTB]; ring
      _ ≤ K ^ 2 * A.card * (L * (B.card : ℝ) ^ 2) := by gcongr
      _ = K ^ 2 * L * A.card * (B.card : ℝ) ^ 2 := by ring
  rw [hKL]
  rcases le_or_gt (Nat.card H) A.card with hle | hlt
  · refine ⟨H, hle, hcov.mono ?_⟩
    have h : T ^ 2 ≤ (L * K) ^ 2 := by
      refine le_of_mul_le_mul_right (hTH.trans ?_) hH0
      calc K ^ 2 * L * A.card ≤ K ^ 2 * L * (L * Nat.card H) := by gcongr
        _ = (L * K) ^ 2 * Nat.card H := by ring
    have h' := (pow_le_pow_iff_left₀ hT0 (by positivity) two_ne_zero).mp h
    linarith [mul_pos hL0 hK0]
  · -- a subgroup of `H` of size between `|A| / 2` and `|A|`
    obtain ⟨H', h₁, h₂, h₃⟩ := ZModModule.exists_submodule_subset_card_le Nat.prime_two
      (AddSubgroup.toZModSubmodule 2 H) (k := A.card) hlt.le hA.card_pos.ne'
    have hH'0 : (0 : ℝ) < Nat.card H' := Nat.cast_pos.mpr Nat.card_pos
    have h₂' : (A.card : ℝ) ≤ 2 * Nat.card H' := by exact_mod_cast h₂.le
    have hcov' : CovByVAdd G ((Nat.card H : ℝ) / Nat.card H') (H : Set G)
        (H'.toAddSubgroup : Set G) := by
      refine covByVAdd_of_ncard_add_le (B := (H' : Set G)) ⟨0, H'.zero_mem⟩
        (fun b hb b' hb' ↦ H'.sub_mem hb hb') ?_
      have hsub : (H : Set G) + (H' : Set G) ⊆ H := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact H.add_mem ha (h₃ hb)
      rw [← Nat.card_coe_set_eq (H' : Set G)]
      change _ ≤ (Nat.card H : ℝ) / Nat.card H' * Nat.card H'
      rw [div_mul_cancel₀ _ hH'0.ne']
      exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
    refine ⟨H'.toAddSubgroup, h₁, (hcov.trans hcov').mono ?_⟩
    have h : (T * Nat.card H) ^ 2 ≤ (L * K * A.card) ^ 2 := by
      calc (T * Nat.card H) ^ 2 = T ^ 2 * Nat.card H * Nat.card H := by ring
        _ ≤ K ^ 2 * L * A.card * (L * A.card) := by gcongr
        _ = (L * K * A.card) ^ 2 := by ring
    have h' := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h
    rw [← mul_div_assoc, div_le_iff₀ hH'0]
    calc T * Nat.card H ≤ L * K * A.card := h'
      _ ≤ L * K * (2 * Nat.card H') := by gcongr
      _ = 2 * (L * K) * Nat.card H' := by ring

-- The theorem for a subset of any finite vector space over `𝔽₂`.
private lemma exists_addSubgroup_covByVAdd [Module (ZMod 2) G] {A : Set G} (hA : A.Nonempty)
    {K : ℝ} (hK : ((A + A).ncard : ℝ) ≤ K * A.ncard) :
    ∃ H : AddSubgroup G, Nat.card H ≤ A.ncard ∧ CovByVAdd G (2 * K ^ 12) A (H : Set G) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨A, rfl⟩ := A.toFinite.exists_finset_coe
  replace hA : A.Nonempty := Finset.coe_nonempty.mp hA
  rw [Set.ncard_coe_finset] at hK ⊢
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hAA0 : (0 : ℝ) < ((A : Set G) + (A : Set G)).ncard := by
    rw [← Finset.coe_add, Set.ncard_coe_finset]
    exact Nat.cast_pos.mpr (hA.add hA).card_pos
  have hK0 : 0 < K := pos_of_mul_pos_left (hAA0.trans_le hK) hA0.le
  obtain ⟨H, hH⟩ := exists_addSubgroup_ruzsaDist_le (η := 1 / 9) (by norm_num) (by norm_num)
    (PMF.uniformFinset A hA) (PMF.uniformFinset A hA)
  rw [show (1 / 9 : ℝ)⁻¹ + 2 = 11 by norm_num] at hH
  -- the distance of the uniform law on `A` to itself
  have hd : ruzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset A hA) ≤ logb 2 K := by
    have h : ℍ (addLaw (PMF.uniformFinset A hA) (PMF.uniformFinset A hA)) ≤
        logb 2 ((A : Set G) + (A : Set G)).ncard := by
      rw [← Finset.coe_add, Set.ncard_coe_finset]
      refine entropy_le_logb_card fun x hx ↦ ?_
      rw [← PMF.mem_support_iff, addLaw, PMF.mem_support_bind_iff] at hx
      obtain ⟨a, ha, hx⟩ := hx
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      rw [PMF.mem_support_iff, PMF.uniformFinset_apply] at ha hb
      exact Finset.add_mem_add (by by_contra h; simp [h] at ha) (by by_contra h; simp [h] at hb)
    have h' := h.trans ((logb_le_logb one_lt_two hAA0 (by positivity)).mpr hK)
    rw [logb_mul hK0.ne' hA0.ne'] at h'
    rw [ruzsaDist, entropy_uniformFinset]
    linarith
  exact exists_covByVAdd_of_ruzsaDist_le hA hK0 hK H (by linarith)

end Covering

end MathlibExt.Combinatorics.ConjectureOfMarton

@[expose] public section

namespace MathlibExt.Combinatorics.ConjectureOfMartonWanted
namespace ConjectureOfMarton

open Pointwise

variable (n : ℕ)

/-- **The vector space $\mathbb{F}_2^n$.** For a natural number $n$, $\mathbb{F}_2^n$ is the
space of functions from $\{0, \dots, n - 1\}$ to the field $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z}$
with two elements, the $n$-dimensional vector space over $\mathbb{F}_2$. -/
abbrev F := Fin n → ZMod 2

/--
**Polynomial Freiman–Ruzsa theorem over $\mathbb{F}_2$.** Let $n$ be a natural number, let
$A$ be a nonempty subset of $\mathbb{F}_2^n$, and let $K$ be a real number such that the sumset
$A + A = \{a + b : a, b \in A\}$ satisfies $|A + A| \le K |A|$. Then there is a subgroup $H$ of
$\mathbb{F}_2^n$ with $|H| \le |A|$ such that $A$ is covered by at most $2K^{12}$ cosets of $H$:
there is a finite set $T \subseteq \mathbb{F}_2^n$ with $|T| \le 2K^{12}$ and $A \subseteq T + H$.

The set $A$ must be nonempty, which the paper leaves implicit.

Source: W. T. Gowers, B. Green, F. Manners, and T. Tao, `On a conjecture of Marton`, Annals of Math, 201 (2) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2025-201-2-ConjectureOfMarton.lean Via leanprover/lean-eval@38361be, problem `annals_conjecture_of_marton`.
-/
public theorem theorem_1_2 (A : Set (F n)) (K : ℝ) (h₀ : A.Nonempty) (h : (A + A).ncard ≤ K * A.ncard) :
    ∃ H : AddSubgroup (F n), Nat.card H ≤ A.ncard ∧ CovByVAdd (F n) (2 * K ^ 12) A H :=
  MathlibExt.Combinatorics.ConjectureOfMarton.exists_addSubgroup_covByVAdd h₀ h

end ConjectureOfMarton
end MathlibExt.Combinatorics.ConjectureOfMartonWanted
