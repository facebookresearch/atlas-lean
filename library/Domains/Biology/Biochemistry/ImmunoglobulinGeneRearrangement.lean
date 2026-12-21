/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial diversity of immunoglobulin gene rearrangement

A heavy-chain choice uses one V, one D and one J gene. A light-chain choice uses one V and one
J gene from the same locus, either kappa or lambda.

`card_combinations` proves the counting model for positive gene counts: the heavy-chain,
light-chain and pairing counts are the products and sums of the gene counts, each count is
strictly increasing in each of its inputs with the others fixed, one more heavy-chain V gene adds
`dH * jH` choices, and for the human gene counts the counts lie in the stated ranges. The theorem
keeps its name `WantedExt.Biology.Biochemistry.ImmunoglobulinGeneRearrangement.card_combinations`,
which the graph links.
-/

namespace WantedExt.Biology.Biochemistry.ImmunoglobulinGeneRearrangement

/-- In one haploid genome, let the positive integers `vH`, `dH`, `jH` count usable heavy-chain
V, D and J genes, and let `vK`, `jK` and `vL`, `jL` count usable V and J genes at the kappa and
lambda loci. Count each choice of one gene of each required kind once, ignoring junctional
diversity, somatic hypermutation, pseudogenes and differences between haplotypes. All such
choices are allowed. A light-chain choice is tagged by its locus and never mixes the two loci.

The heavy-chain count is `vH * dH * jH`, the light-chain count is `vK * jK + vL * jL`, and the
number of heavy–light pairings is the product of the two counts. Each of these three counts is
strictly increasing when any one of its input counts ranges over positive integers with all
others fixed. Adding one heavy-chain V gene adds `dH * jH` heavy-chain choices.

For `38 ≤ vH ≤ 46`, `dH = 23` and `jH = 6`, the heavy-chain count is between 5,244 and 6,348.
For `31 ≤ vK ≤ 35` and `jK = 5`, the kappa count is between 155 and 175. With both sets of
ranges, the heavy–kappa pairing count is between 812,820 and 1,110,900. All bounds are inclusive.

Human gene counts: M.-P. Lefranc and G. Lefranc, *Immunoglobulins or antibodies: IMGT® bridging
genes, structures and functions*, Biomedicines 8(9) (2020), 319, §2.5 and the potential genomic
IGH and IGK repertoires, <https://doi.org/10.3390/biomedicines8090319>. The product-of-counts
convention is discussed by K. J. L. Jackson, M. J. Kidd, Y. Wang and A. M. Collins, *The shape of
the lymphocyte receptor repertoire: lessons from the B cell receptor*, Frontiers in Immunology 4
(2013), 263, section “Biases in combinatorial diversity and the shaping of the repertoire”,
<https://doi.org/10.3389/fimmu.2013.00263>. The conclusions are derived from this counting model;
the sources do not prove the combined statement. -/
public theorem card_combinations (vH dH jH vK jK vL jL : ℕ)
    (hvH : 0 < vH) (hdH : 0 < dH) (hjH : 0 < jH) (hvK : 0 < vK) (hjK : 0 < jK)
    (hvL : 0 < vL) (hjL : 0 < jL) :
    let heavy := fun (v d j : ℕ) => Fin v × Fin d × Fin j
    let lightAtLocus := fun (v j : ℕ) => Fin v × Fin j
    let light := fun vK jK vL jL => lightAtLocus vK jK ⊕ lightAtLocus vL jL
    let heavyCount := fun v d j => Fintype.card (heavy v d j)
    let lightCount := fun vK jK vL jL => Fintype.card (light vK jK vL jL)
    let pairingCount := fun vH dH jH vK jK vL jL =>
      Fintype.card (heavy vH dH jH × light vK jK vL jL)
    let H := heavyCount vH dH jH
    let L := lightCount vK jK vL jL
    let positive : Set ℕ := Set.Ioi 0
    let humanHeavy := 38 ≤ vH ∧ vH ≤ 46 ∧ dH = 23 ∧ jH = 6
    let humanKappa := 31 ≤ vK ∧ vK ≤ 35 ∧ jK = 5
    H = vH * dH * jH ∧
    L = vK * jK + vL * jL ∧
    pairingCount vH dH jH vK jK vL jL = H * L ∧
    StrictMonoOn (fun v => heavyCount v dH jH) positive ∧
    StrictMonoOn (fun d => heavyCount vH d jH) positive ∧
    StrictMonoOn (fun j => heavyCount vH dH j) positive ∧
    StrictMonoOn (fun v => lightCount v jK vL jL) positive ∧
    StrictMonoOn (fun j => lightCount vK j vL jL) positive ∧
    StrictMonoOn (fun v => lightCount vK jK v jL) positive ∧
    StrictMonoOn (fun j => lightCount vK jK vL j) positive ∧
    StrictMonoOn (fun v => pairingCount v dH jH vK jK vL jL) positive ∧
    StrictMonoOn (fun d => pairingCount vH d jH vK jK vL jL) positive ∧
    StrictMonoOn (fun j => pairingCount vH dH j vK jK vL jL) positive ∧
    StrictMonoOn (fun v => pairingCount vH dH jH v jK vL jL) positive ∧
    StrictMonoOn (fun j => pairingCount vH dH jH vK j vL jL) positive ∧
    StrictMonoOn (fun v => pairingCount vH dH jH vK jK v jL) positive ∧
    StrictMonoOn (fun j => pairingCount vH dH jH vK jK vL j) positive ∧
    heavyCount (vH + 1) dH jH = H + dH * jH ∧
    (humanHeavy → 5244 ≤ H ∧ H ≤ 6348) ∧
    (humanKappa →
      let K := Fintype.card (lightAtLocus vK jK)
      155 ≤ K ∧ K ≤ 175) ∧
    (humanHeavy → humanKappa →
      let HK := Fintype.card (heavy vH dH jH × lightAtLocus vK jK)
      812820 ≤ HK ∧ HK ≤ 1110900) := by
  intro heavy lightAtLocus light heavyCount lightCount pairingCount H L positive humanHeavy
    humanKappa
  have hheavy (v d j : ℕ) : heavyCount v d j = v * d * j := by
    simp only [heavyCount, heavy, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]
  have hlight (a b c e : ℕ) : lightCount a b c e = a * b + c * e := by
    simp only [lightCount, light, lightAtLocus, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin]
  have hpair (a d j b c e f : ℕ) :
      pairingCount a d j b c e f = heavyCount a d j * lightCount b c e f := by
    simp only [pairingCount, heavyCount, lightCount, Fintype.card_prod]
  have hH : H = vH * dH * jH := hheavy vH dH jH
  have hL : L = vK * jK + vL * jL := hlight vK jK vL jL
  have hHpos : 0 < heavyCount vH dH jH := by rw [hheavy]; positivity
  have hLpos : 0 < lightCount vK jK vL jL := by rw [hlight]; positivity
  -- A function of the form `v ↦ v * k + c` with `0 < k` is strictly increasing.
  have mono (f : ℕ → ℕ) (k c : ℕ) (hk : 0 < k) (hf : ∀ v, f v = v * k + c) :
      StrictMonoOn f positive := by
    intro a _ b _ hab
    rw [hf, hf]
    have := Nat.mul_lt_mul_of_pos_right hab hk
    omega
  refine ⟨hH, hL, by rw [hpair], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hheavy, hH]; ring, ?_, ?_, ?_⟩
  · exact mono _ (dH * jH) 0 (by positivity) fun v => by rw [hheavy]; ring
  · exact mono _ (vH * jH) 0 (by positivity) fun d => by rw [hheavy]; ring
  · exact mono _ (vH * dH) 0 (by positivity) fun j => by rw [hheavy]; ring
  · exact mono _ jK (vL * jL) hjK fun v => by rw [hlight]
  · exact mono _ vK (vL * jL) hvK fun j => by rw [hlight]; ring
  · exact mono _ jL (vK * jK) hjL fun v => by rw [hlight]; ring
  · exact mono _ vL (vK * jK) hvL fun j => by rw [hlight]; ring
  · exact mono _ (dH * jH * lightCount vK jK vL jL) 0 (by positivity) fun v => by
      rw [hpair, hheavy]; ring
  · exact mono _ (vH * jH * lightCount vK jK vL jL) 0 (by positivity) fun d => by
      rw [hpair, hheavy]; ring
  · exact mono _ (vH * dH * lightCount vK jK vL jL) 0 (by positivity) fun j => by
      rw [hpair, hheavy]; ring
  · exact mono _ (heavyCount vH dH jH * jK) (heavyCount vH dH jH * (vL * jL)) (by positivity)
      fun v => by rw [hpair, hlight]; ring
  · exact mono _ (heavyCount vH dH jH * vK) (heavyCount vH dH jH * (vL * jL)) (by positivity)
      fun j => by rw [hpair, hlight]; ring
  · exact mono _ (heavyCount vH dH jH * jL) (heavyCount vH dH jH * (vK * jK)) (by positivity)
      fun v => by rw [hpair, hlight]; ring
  · exact mono _ (heavyCount vH dH jH * vL) (heavyCount vH dH jH * (vK * jK)) (by positivity)
      fun j => by rw [hpair, hlight]; ring
  · rintro ⟨h₁, h₂, rfl, rfl⟩
    rw [hH]
    omega
  · rintro ⟨h₁, h₂, rfl⟩
    simp only [lightAtLocus, Fintype.card_prod, Fintype.card_fin]
    omega
  · rintro ⟨h₁, h₂, rfl, rfl⟩ ⟨h₃, h₄, rfl⟩
    simp only [heavy, lightAtLocus, Fintype.card_prod, Fintype.card_fin]
    have hlo := Nat.mul_le_mul h₁ h₃
    have hhi := Nat.mul_le_mul h₂ h₄
    constructor <;> nlinarith

end WantedExt.Biology.Biochemistry.ImmunoglobulinGeneRearrangement
