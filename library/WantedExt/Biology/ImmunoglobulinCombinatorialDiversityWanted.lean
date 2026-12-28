/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Monotone.Defs

/-! # Combinatorial diversity of immunoglobulin gene rearrangement

Gene combinations of the heavy-chain locus (one V, one D and one J gene), of the two light-chain
loci (one V and one J gene of the kappa or of the lambda locus) and their pairings, counted as
elements of products and sums of finite types; how the counts grow with the gene counts; and the
counts for the human gene numbers of the first source.

Source: M.-P. Lefranc and G. Lefranc, *Immunoglobulins or antibodies: IMGT® bridging genes,
structures and functions*, Biomedicines 8(9) (2020) 319, Section 2.5,
<https://doi.org/10.3390/biomedicines8090319> (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.ImmunoglobulinCombinatorialDiversity

/-- **Combinatorial diversity of immunoglobulin gene rearrangement.** Let `VH`, `DH`, `JH` be the
finite sets of usable V, D and J genes of the heavy-chain locus, `Vk`, `Jk` those of V and J genes
of the kappa locus and `Vl`, `Jl` those of the lambda locus. A heavy-chain combination is an
element of `VH × DH × JH`, a light-chain combination an element of `(Vk × Jk) ⊕ (Vl × Jl)` (one V
and one J gene of the same light-chain locus) and a pairing an element of their product. Then:

1. there are `|VH| |DH| |JH|` heavy-chain combinations and `|Vk| |Jk| + |Vl| |Jl|` light-chain
   combinations;
2. there are (`|VH| |DH| |JH|`)(`|Vk| |Jk| + |Vl| |Jl|`) pairings;
3. on gene counts that are all at least `1`, the heavy-chain count `vH dH jH`, the light-chain
   count `vκ jκ + vλ jλ` and the pairing count, their product, are strictly increasing for the
   coordinatewise order of the gene counts, so in particular strictly increasing in each gene count;
   one more heavy-chain V gene adds `dH jH` heavy-chain combinations: `(vH + 1) dH jH =
   vH dH jH + dH jH` for all natural numbers;
4. for `38 ≤ vH ≤ 46`, `dH = 23` and `jH = 6`, the heavy-chain count lies between `5244` and
   `6348`; for `31 ≤ vκ ≤ 35` and `jκ = 5`, the kappa count `vκ jκ` lies between `155` and `175`;
   and the heavy-and-kappa pairing count, their product, lies between `812820` and `1110900`.

Items 1 and 2 hold for all finite gene sets, including empty ones.

Source: M.-P. Lefranc and G. Lefranc, *Immunoglobulins or antibodies: IMGT® bridging genes,
structures and functions*, Biomedicines 8(9) (2020) 319, Section 2.5 (the gene numbers of item 4)
(not read; unverified). Items 1–4 are derived here. -/
theorem_wanted combinatorial_diversity :
    (∀ (VH DH JH Vk Jk Vl Jl : Type) [Fintype VH] [Fintype DH] [Fintype JH] [Fintype Vk]
        [Fintype Jk] [Fintype Vl] [Fintype Jl],
      Fintype.card (VH × DH × JH) = Fintype.card VH * Fintype.card DH * Fintype.card JH ∧
      Fintype.card ((Vk × Jk) ⊕ (Vl × Jl)) =
        Fintype.card Vk * Fintype.card Jk + Fintype.card Vl * Fintype.card Jl ∧
      Fintype.card ((VH × DH × JH) × ((Vk × Jk) ⊕ (Vl × Jl))) =
        (Fintype.card VH * Fintype.card DH * Fintype.card JH) *
          (Fintype.card Vk * Fintype.card Jk + Fintype.card Vl * Fintype.card Jl)) ∧
    StrictMonoOn (fun g : Fin 3 → ℕ => g 0 * g 1 * g 2) {g | ∀ i, 1 ≤ g i} ∧
    StrictMonoOn (fun g : Fin 4 → ℕ => g 0 * g 1 + g 2 * g 3) {g | ∀ i, 1 ≤ g i} ∧
    StrictMonoOn (fun g : Fin 7 → ℕ => (g 0 * g 1 * g 2) * (g 3 * g 4 + g 5 * g 6))
      {g | ∀ i, 1 ≤ g i} ∧
    (∀ vH dH jH : ℕ, (vH + 1) * dH * jH = vH * dH * jH + dH * jH) ∧
    (∀ vH : ℕ, 38 ≤ vH → vH ≤ 46 → 5244 ≤ vH * 23 * 6 ∧ vH * 23 * 6 ≤ 6348) ∧
    (∀ vk : ℕ, 31 ≤ vk → vk ≤ 35 → 155 ≤ vk * 5 ∧ vk * 5 ≤ 175) ∧
    (∀ vH vk : ℕ, 38 ≤ vH → vH ≤ 46 → 31 ≤ vk → vk ≤ 35 →
      812820 ≤ (vH * 23 * 6) * (vk * 5) ∧ (vH * 23 * 6) * (vk * 5) ≤ 1110900)

end WantedExt.Biology.ImmunoglobulinCombinatorialDiversity
