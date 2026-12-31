/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.Internal.CycleShannonBoundsTandon2026Words
public import MathlibExt.Combinatorics.Coding.Internal.CycleShannonBoundsTandon2026Data

/-!
# Tandon's dimension-500 code for the seven-cycle

Tandon's dimension-500 code size $M^*$ is the square of a natural number $H$, and the code is
assembled from an independent code of length $250$ with at least $H$ words: the concatenations of
two of its words form an independent code with at least $H^2 = M^*$ words, and any subset of an
independent code is independent. Its rate gives Tandon's lower bound $(M^*)^{1/500}$ on the
Shannon capacity of the seven-cycle (`tandon2026LowerBound`).

The code of length $250$ follows Tandon's construction, with the labelled families of
`MathlibExt.Combinatorics.Coding.Internal.CycleShannonBoundsTandon2026Families`: starting from the
word classes of `MathlibExt.Combinatorics.Coding.Internal.CycleShannonBoundsTandon2026Words`, the
ordinary and heterogeneous products of gadgets, the splits counted by Tandon's four certificates,
the passage to seven families and the ternary rule are products of labelled families along the
rules of `MathlibExt.Combinatorics.Coding.Internal.CycleShannonBoundsTandon2026Data`, each checked
by the kernel. A binary terminal code on two copies of the final 125-dimensional representation
gives at least $H$ words.

Source: Ravi Tandon, *Strengthening Recursive Constructions for Zero-Error Shannon Capacity*,
arXiv:2608.30273v1 (2026), Section 3 (the heterogeneous product), Section 4.2 (the construction)
and Appendices A–B (the rules, the eight exchanges and the four counts). The base gadget is that
of Buys–Polak–Zuiddam, arXiv:2607.29681, built on the 367-word Polak–Schrijver code,
arXiv:1808.07438.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open Tandon2026

set_option linter.style.longLine false in
/-- **Tandon's dimension-500 code size.** Tandon's dimension-500 code size is the natural number
$M^*$ with $257$ decimal digits given by
$$
M^* = 33964672918117456943408517573718333225317390754651100605971152590324909277046876400440
35395842835926298962152039473727668119665577675838633047083277330855915999031707610213
1413374061066595834823529274560988950698158729501949866486079791784996498585401881281
$$

Source: Tandon, arXiv:2608.30273, the printed Mstar value. -/
def tandon2026Mstar : ℕ :=
  33964672918117456943408517573718333225317390754651100605971152590324909277046876400440353958428359262989621520394737276681196655776758386330470832773308559159990317076102131413374061066595834823529274560988950698158729501949866486079791784996498585401881281

set_option linter.style.longLine false in
/-- The natural number whose square is `tandon2026Mstar`. -/
private def halfSize : ℕ :=
  184295070249091190777273901713372122091244412725895261328919253906182408718249070401366817852579570094531308353462475434622207841

private theorem tandon2026Mstar_eq_sq : tandon2026Mstar = halfSize ^ 2 := by
  decide +kernel

/-- Concatenating the words of two independent codes gives an independent code whose size is the
product of their sizes. -/
private theorem exists_append_code {q m n : ℕ} {A : Finset (Fin m → ZMod q)}
    {B : Finset (Fin n → ZMod q)} (hA : IsCycleCode q A) (hB : IsCycleCode q B) :
    ∃ C : Finset (Fin (m + n) → ZMod q), IsCycleCode q C ∧ C.card = A.card * B.card := by
  have hinj : Function.Injective fun x : (Fin m → ZMod q) × (Fin n → ZMod q) =>
      Fin.append x.1 x.2 := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have hl : a = a' := funext fun i => by simpa using congrFun h (Fin.castAdd n i)
    have hr : b = b' := funext fun i => by simpa using congrFun h (Fin.natAdd m i)
    rw [hl, hr]
  refine ⟨(A ×ˢ B).image fun x => Fin.append x.1 x.2, ?_, ?_⟩
  · refine isCycleCode_iff_eq_of_confusable.mpr ?_
    intro u hu v hv huv
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨a', b'⟩, hab', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hab'
    have e₁ : a = a' := isCycleCode_iff_eq_of_confusable.mp hA a ha a' ha' fun i => by
      simpa using huv (Fin.castAdd n i)
    have e₂ : b = b' := isCycleCode_iff_eq_of_confusable.mp hB b hb b' hb' fun i => by
      simpa using huv (Fin.natAdd m i)
    rw [e₁, e₂]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_product]

/-- An independent code with at least `M` words contains an independent code with exactly `M`
words. -/
private theorem exists_code_card_eq {q n M : ℕ} {A : Finset (Fin n → ZMod q)}
    (hA : IsCycleCode q A) (hM : M ≤ A.card) :
    ∃ C : Finset (Fin n → ZMod q), IsCycleCode q C ∧ C.card = M := by
  obtain ⟨C, hCA, hC⟩ := Finset.exists_subset_card_eq hM
  refine ⟨C, ?_, hC⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩ h
  exact hA _ ⟨a, hCA ha, b, hCA hb, rfl⟩ h






/-! ### Tandon's construction -/

set_option maxRecDepth 100000

/-! ### Data: classes of five-letter words -/
private def a0 : ℕ → ℕ → Bool := tblAdj baseTable 39
private noncomputable def n5 : LFam 5 := base5 wordClasses 39
private def adj5 : ℕ → ℕ → Bool := adj2 a0 39
private noncomputable def m5 := mem5 wordClasses a0 39
private theorem a0_symm : ∀ x y, a0 x y = a0 y x := tblAdj_symm (by decide +kernel)
private theorem hKb : ∀ c ∈ wordClasses, c.1 < 39 := by decide +kernel
private theorem sepCb : (baseFam wordClasses).Sep a0 := sep_baseH a0_symm wordClasses_sep
private theorem sep5 : n5.Sep adj5 :=
  LFam.sep_union sepCb (LFam.sep_map sepCb fun _ _ => close_of_close_T5) (fun _ => hKb _
      (List.getElem_mem _))
private theorem smem5 : n5.SMem m5 := smem_base5 sepCb hKb wordClasses_pat
private def cv5 : List ℕ := counts.getD 0 []
private theorem cnt5 : ∀ l, n5.count l = cv5.getD l 0 := base5_count_eq (by decide +kernel)

/-- A list that equals the computed histogram of the family `n5` represents it. If the histogram
of the words of `wordClasses` and of their images under `T5`, over the labels in `Λ` and with the
certificate bits for `S`, equals `h` (`hcalc`), then `h` represents `n5` with its certificates
`m5` on `Λ` and `S`. -/
private theorem rep5_eq {Λ S : List ℕ} {h : List ((ℕ × ℕ) × ℕ)}
    (hcalc : hBase0 wordClasses a0 39 Λ S ++ mergeH (hBase1 wordClasses 39 Λ S) = h) :
    n5.Rep m5 Λ S h :=
  hcalc ▸ rep_base5 wordClasses a0 39 Λ S

/-- A list that equals the computed histogram of a product along a rule `ρ` represents it. Let `h₁`
represent `F` with certificates `m₁` on `Λ₁` and `S₁` (`r₁`), let `h₂` represent `G` with
certificates `m₂` on `Λ₂` and `S₂` (`r₂`), and let the merged product of `h₁` and `h₂` along `ρ`,
computed with `idx`, equal `h` (`hcalc`). Suppose that each entry of `ρ` with output label in `Λ`
has its input labels in `Λ₁` and `Λ₂` (`hΛ`), that each entry with output label in `S` has its input
labels in `S₁` and `S₂` (`hS`), and that `idx` lists the positions in `S₁` and `S₂` of the input
labels of the entries giving each label of `S` (`hidx`). Then `h` represents the product, with the
product certificates, on `Λ` and `S`. By default the kernel decides `hΛ`, `hS` and `hidx`. -/
private theorem rep_prod_eq {m n : ℕ} {F : LFam m} {G : LFam n} {ρ : Rule} {m₁ : F.ι → ℕ → Bool}
    {m₂ : G.ι → ℕ → Bool} {Λ₁ Λ₂ Λ S₁ S₂ S : List ℕ} {h₁ h₂ h : List ((ℕ × ℕ) × ℕ)}
    (idx : List (List (ℕ × ℕ))) (r₁ : F.Rep m₁ Λ₁ S₁ h₁) (r₂ : G.Rep m₂ Λ₂ S₂ h₂)
    (hcalc : mergeH (hProd ρ Λ (combN idx) h₁ h₂) = h)
    (hΛ : ∀ e ∈ ρ, e.2.2 ∈ Λ → e.1 ∈ Λ₁ ∧ e.2.1 ∈ Λ₂ := by decide +kernel)
    (hS : ∀ e ∈ ρ, e.2.2 ∈ S → e.1 ∈ S₁ ∧ e.2.1 ∈ S₂ := by decide +kernel)
    (hidx : idxOf ρ S S₁ S₂ = idx := by decide +kernel) :
    (F.prod G ρ).Rep (prodMem ρ m₁ m₂) Λ S h :=
  hcalc ▸ (LFam.rep_prod r₁ r₂ hΛ hS hidx).merge

/-! #### 10 -/
private def rho10 : Rule := rules.getD 0 []
private def adj10 : ℕ → ℕ → Bool := tblAdj (tables.getD 0 0) 34
private noncomputable def n10 := n5.prod n5 rho10
private theorem adm10_0 : (rho10.zipIdx.take 110).all (fun e => rho10.zipIdx.all (admPair adj5
    adj5 adj10 e)) = true := by
  decide +kernel
private theorem adm10_1 : ((rho10.zipIdx.drop 110).take 110).all (fun e => rho10.zipIdx.all (admPair
    adj5 adj5 adj10 e)) = true := by
  decide +kernel
private theorem adm10_2 : ((rho10.zipIdx.drop 220).take 110).all (fun e => rho10.zipIdx.all (admPair
    adj5 adj5 adj10 e)) = true := by
  decide +kernel
private theorem adm10_3 : (rho10.zipIdx.drop 330).all (fun e => rho10.zipIdx.all (admPair adj5 adj5
    adj10 e)) = true := by
  decide +kernel
private theorem adm10 : (rho10.zipIdx).all (fun e => rho10.zipIdx.all (admPair adj5 adj5 adj10 e)) =
    true := by
  conv_lhs => arg 1; rw [← List.take_append_drop 110 rho10.zipIdx]
  rw [List.all_append, adm10_0, Bool.true_and]
  conv_lhs => arg 1; rw [← List.take_append_drop 110 (rho10.zipIdx.drop 110)]
  rw [List.all_append, adm10_1, Bool.true_and]
  simp only [List.drop_drop, Nat.reduceAdd]
  conv_lhs => arg 1; rw [← List.take_append_drop 110 (rho10.zipIdx.drop 220)]
  rw [List.all_append, adm10_2, Bool.true_and]
  simp only [List.drop_drop, Nat.reduceAdd]
  exact adm10_3
private theorem sep10 : n10.Sep adj10 := LFam.sep_prod sep5 sep5 adm10
private noncomputable def m10 := prodMem rho10 m5 m5
private theorem smem10 : n10.SMem m10 := LFam.smem_prod smem5 smem5
private def cv10 : List ℕ := counts.getD 1 []
private theorem cnt10 : ∀ l, n10.count l = cv10.getD l 0 :=
  LFam.count_prod_eq cnt5 cnt5 (by decide +kernel)

/-! #### 15 -/
private def rho15 : Rule := rules.getD 1 []
private def adj15 : ℕ → ℕ → Bool := tblAdj (tables.getD 1 0) 45
private noncomputable def n15 := n10.prod n5 rho15
private theorem sep15 : n15.Sep adj15 := LFam.sep_prod sep10 sep5 (by decide +kernel)
private noncomputable def m15 := prodMem rho15 m10 m5
private theorem smem15 : n15.SMem m15 := LFam.smem_prod smem10 smem5
private def cv15 : List ℕ := counts.getD 2 []
private theorem cnt15 : ∀ l, n15.count l = cv15.getD l 0 :=
  LFam.count_prod_eq cnt10 cnt5 (by decide +kernel)
private theorem lab15 : ∀ i, n15.lab i < 45 := LFam.lab_lt_prod _ _ (by decide +kernel)

/-! #### 15s0 -/
private noncomputable def n15s0 := n15.split1 m15 42 45 46 15
private noncomputable def m15s0 : n15s0.ι → ℕ → Bool := fun i μ => m15 i (sOrig 42 45 46 μ)
private def adj15s0 : ℕ → ℕ → Bool := sAdj adj15 42 45 46 15
private theorem fresh15s0 : ∀ i, n15.lab i ≠ 45 ∧ n15.lab i ≠ 46 :=
  fun i => ⟨by have := lab15 i; omega, by have := lab15 i; omega⟩
private theorem sep15s0 : n15s0.Sep adj15s0 := LFam.sep_split1 sep15 smem15 (by decide) fresh15s0
private theorem smem15s0 : n15s0.SMem m15s0 := LFam.smem_split1 smem15 fresh15s0
private theorem lab15s0 : ∀ i, n15s0.lab i < 47 := LFam.lab_lt_split1 lab15 (by decide) (by decide)
private def lr0 : List ((ℕ × ℕ) × ℕ) := histograms.getD 0 []
private theorem r0l : n5.Rep m5 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7] lr0 :=
  rep5_eq (by decide +kernel)
private def lr1 : List ((ℕ × ℕ) × ℕ) := histograms.getD 1 []
private theorem r1l : n10.Rep m10 [22] [15, 16, 17, 18, 19] lr1 :=
  rep_prod_eq (indices.getD 0 []) r0l r0l (by decide +kernel)
private def lr2 : List ((ℕ × ℕ) × ℕ) := histograms.getD 2 []
private theorem r2l : n5.Rep m5 [40, 44] [5, 6, 7] lr2 := rep5_eq (by decide +kernel)
private def lr3 : List ((ℕ × ℕ) × ℕ) := histograms.getD 3 []
private theorem r3l : n5.Rep m5 [41, 44] [5, 6, 7] lr3 := rep5_eq (by decide +kernel)
private def lr4 : List ((ℕ × ℕ) × ℕ) := histograms.getD 4 []
private theorem r4l : n10.Rep m10 [23] [15, 16, 17, 18, 19] lr4 :=
  rep_prod_eq (indices.getD 1 []) r2l r3l (by decide +kernel)
private def lr5 : List ((ℕ × ℕ) × ℕ) := histograms.getD 5 []
private theorem r5l : n10.Rep m10 [24] [15, 16, 17, 18, 19] lr5 :=
  rep_prod_eq (indices.getD 2 []) r3l r2l (by decide +kernel)
private def lr6 : List ((ℕ × ℕ) × ℕ) := histograms.getD 6 []
private theorem r6l : n5.Rep m5 [42, 44] [5, 6, 7] lr6 := rep5_eq (by decide +kernel)
private def lr7 : List ((ℕ × ℕ) × ℕ) := histograms.getD 7 []
private theorem r7l : n5.Rep m5 [43, 44] [5, 6, 7] lr7 := rep5_eq (by decide +kernel)
private def lr8 : List ((ℕ × ℕ) × ℕ) := histograms.getD 8 []
private theorem r8l : n10.Rep m10 [25] [15, 16, 17, 18, 19] lr8 :=
  rep_prod_eq (indices.getD 3 []) r6l r7l (by decide +kernel)
private def lr9 : List ((ℕ × ℕ) × ℕ) := histograms.getD 9 []
private theorem r9l : n10.Rep m10 [26] [15, 16, 17, 18, 19] lr9 :=
  rep_prod_eq (indices.getD 4 []) r7l r6l (by decide +kernel)
private def lr10 : List ((ℕ × ℕ) × ℕ) := histograms.getD 10 []
private theorem r10l : n5.Rep m5 [45] [5, 6, 7] lr10 := rep5_eq (by decide +kernel)
private def lr11 : List ((ℕ × ℕ) × ℕ) := histograms.getD 11 []
private theorem r11l : n5.Rep m5 [44] [5, 6, 7] lr11 := rep5_eq (by decide +kernel)
private def lr12 : List ((ℕ × ℕ) × ℕ) := histograms.getD 12 []
private theorem r12l : n10.Rep m10 [28] [15, 16, 17, 18, 19] lr12 :=
  rep_prod_eq (indices.getD 5 []) r10l r11l (by decide +kernel)
private def lr13 : List ((ℕ × ℕ) × ℕ) := histograms.getD 13 []
private theorem r13l : n5.Rep m5 [46] [5, 6, 7] lr13 := rep5_eq (by decide +kernel)
private def lr14 : List ((ℕ × ℕ) × ℕ) := histograms.getD 14 []
private theorem r14l : n10.Rep m10 [29] [15, 16, 17, 18, 19] lr14 :=
  rep_prod_eq (indices.getD 6 []) r11l r13l (by decide +kernel)
private def lr15 : List ((ℕ × ℕ) × ℕ) := histograms.getD 15 []
private theorem r15l : n10.Rep m10 [30] [15, 16, 17, 18, 19] lr15 :=
  rep_prod_eq (indices.getD 7 []) r13l r11l (by decide +kernel)
private def lr16 : List ((ℕ × ℕ) × ℕ) := histograms.getD 16 []
private theorem r16l : n10.Rep m10 [31] [15, 16, 17, 18, 19] lr16 :=
  rep_prod_eq (indices.getD 8 []) r11l r10l (by decide +kernel)
private theorem r17 : n10.Rep m10 ([22] ++ ([23] ++ ([24] ++ ([25] ++ ([26] ++ ([28] ++ ([29] ++
    ([30] ++ [31])))))))) [15, 16, 17, 18, 19] (lr1 ++ (lr4 ++ (lr5 ++ (lr8 ++ (lr9 ++ (lr12 ++
    (lr14 ++ (lr15 ++ lr16)))))))) :=
  (LFam.Rep.append r1l (LFam.Rep.append r4l (LFam.Rep.append r5l (LFam.Rep.append r8l
      (LFam.Rep.append r9l (LFam.Rep.append r12l (LFam.Rep.append r14l (LFam.Rep.append r15l r16l
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private def lr18 : List ((ℕ × ℕ) × ℕ) := histograms.getD 17 []
private theorem r18l : n15.Rep m15 [42] [15] lr18 :=
  rep_prod_eq (indices.getD 9 []) r17 r0l (by decide +kernel)
private def cv15s0 : List ℕ := counts.getD 3 []
private theorem cnt15s0 : ∀ x, n15s0.count x = cv15s0.getD x 0 :=
  LFam.count_split1_list cnt15 r18l fresh15s0 (by decide) (by decide) (by decide)
      (by decide +kernel)

/-! #### 15s1 -/
private noncomputable def n15s1 := n15s0.split1 m15s0 43 47 48 15
private noncomputable def m15s1 : n15s1.ι → ℕ → Bool := fun i μ => m15s0 i (sOrig 43 47 48 μ)
private def adj15s1 : ℕ → ℕ → Bool := sAdj adj15s0 43 47 48 15
private theorem fresh15s1 : ∀ i, n15s0.lab i ≠ 47 ∧ n15s0.lab i ≠ 48 :=
  fun i => ⟨by have := lab15s0 i; omega, by have := lab15s0 i; omega⟩
private theorem sep15s1 : n15s1.Sep adj15s1 := LFam.sep_split1 sep15s0 smem15s0 (by decide)
    fresh15s1
private theorem smem15s1 : n15s1.SMem m15s1 := LFam.smem_split1 smem15s0 fresh15s1
private theorem lab15s1 : ∀ i, n15s1.lab i < 49 := LFam.lab_lt_split1 lab15s0 (by decide)
    (by decide)
private def lr19 : List ((ℕ × ℕ) × ℕ) := histograms.getD 18 []
private theorem r19l : n5.Rep m5 [44, 45, 46] [5, 6, 7] lr19 := rep5_eq (by decide +kernel)
private def lr20 : List ((ℕ × ℕ) × ℕ) := histograms.getD 19 []
private theorem r20l : n10.Rep m10 [27] [15, 16, 17, 18, 19] lr20 :=
  rep_prod_eq (indices.getD 10 []) r19l r19l (by decide +kernel)
private theorem r21 : n10.Rep m10 ([23] ++ [27]) [15, 16, 17, 18, 19] (lr4 ++ lr20) :=
  (LFam.Rep.append r4l r20l (by decide +kernel))
private def lr22 : List ((ℕ × ℕ) × ℕ) := histograms.getD 20 []
private theorem r22l : n15.Rep m15 [43] [15] lr22 :=
  rep_prod_eq (indices.getD 11 []) r21 r3l (by decide +kernel)
private theorem r23 : n15s0.Rep m15s0 [43] [15] lr22 :=
  LFam.rep_split1 r22l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def cv15s1 : List ℕ := counts.getD 4 []
private theorem cnt15s1 : ∀ x, n15s1.count x = cv15s1.getD x 0 :=
  LFam.count_split1_list cnt15s0 r23 fresh15s1 (by decide) (by decide) (by decide)
      (by decide +kernel)

/-! #### 15s2 -/
private noncomputable def n15s2 := n15s1.split1 m15s1 44 49 50 15
private noncomputable def m15s2 : n15s2.ι → ℕ → Bool := fun i μ => m15s1 i (sOrig 44 49 50 μ)
private def adj15s2 : ℕ → ℕ → Bool := sAdj adj15s1 44 49 50 15
private theorem fresh15s2 : ∀ i, n15s1.lab i ≠ 49 ∧ n15s1.lab i ≠ 50 :=
  fun i => ⟨by have := lab15s1 i; omega, by have := lab15s1 i; omega⟩
private theorem sep15s2 : n15s2.Sep adj15s2 := LFam.sep_split1 sep15s1 smem15s1 (by decide)
    fresh15s2
private theorem smem15s2 : n15s2.SMem m15s2 := LFam.smem_split1 smem15s1 fresh15s2
private theorem lab15s2 : ∀ i, n15s2.lab i < 51 := LFam.lab_lt_split1 lab15s1 (by decide)
    (by decide)
private theorem r24 : n10.Rep m10 ([24] ++ [27]) [15, 16, 17, 18, 19] (lr5 ++ lr20) :=
  (LFam.Rep.append r5l r20l (by decide +kernel))
private def lr25 : List ((ℕ × ℕ) × ℕ) := histograms.getD 21 []
private theorem r25l : n15.Rep m15 [44] [15] lr25 :=
  rep_prod_eq (indices.getD 12 []) r24 r2l (by decide +kernel)
private theorem r26 : n15s0.Rep m15s0 [44] [15] lr25 :=
  LFam.rep_split1 r25l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r27 : n15s1.Rep m15s1 [44] [15] lr25 :=
  LFam.rep_split1 r26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def cv15s2 : List ℕ := counts.getD 5 []
private theorem cnt15s2 : ∀ x, n15s2.count x = cv15s2.getD x 0 :=
  LFam.count_split1_list cnt15s1 r27 fresh15s2 (by decide) (by decide) (by decide)
      (by decide +kernel)

/-! #### 15s3 -/
private noncomputable def n15s3 := n15s2.split1 m15s2 25 51 52 15
private noncomputable def m15s3 : n15s3.ι → ℕ → Bool := fun i μ => m15s2 i (sOrig 25 51 52 μ)
private def adj15s3 : ℕ → ℕ → Bool := sAdj adj15s2 25 51 52 15
private theorem fresh15s3 : ∀ i, n15s2.lab i ≠ 51 ∧ n15s2.lab i ≠ 52 :=
  fun i => ⟨by have := lab15s2 i; omega, by have := lab15s2 i; omega⟩
private theorem sep15s3 : n15s3.Sep adj15s3 := LFam.sep_split1 sep15s2 smem15s2 (by decide)
    fresh15s3
private theorem smem15s3 : n15s3.SMem m15s3 := LFam.smem_split1 smem15s2 fresh15s3
private theorem lab15s3 : ∀ i, n15s3.lab i < 53 := LFam.lab_lt_split1 lab15s2 (by decide)
    (by decide)
private def lr28 : List ((ℕ × ℕ) × ℕ) := histograms.getD 22 []
private theorem r28l : n5.Rep m5 [5, 6, 7] [5, 6, 7] lr28 := rep5_eq (by decide +kernel)
private def lr29 : List ((ℕ × ℕ) × ℕ) := histograms.getD 23 []
private theorem r29l : n10.Rep m10 [15] [15, 16, 17, 18, 19] lr29 :=
  rep_prod_eq (indices.getD 13 []) r28l r28l (by decide +kernel)
private def lr30 : List ((ℕ × ℕ) × ℕ) := histograms.getD 24 []
private theorem r30l : n5.Rep m5 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 29, 35,
    36] [5, 6, 7] lr30 :=
  rep5_eq (by decide +kernel)
private def lr31 : List ((ℕ × ℕ) × ℕ) := histograms.getD 25 []
private theorem r31l : n5.Rep m5 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 29, 37,
    38] [5, 6, 7] lr31 :=
  rep5_eq (by decide +kernel)
private def lr32 : List ((ℕ × ℕ) × ℕ) := histograms.getD 26 []
private theorem r32l : n10.Rep m10 [21] [15, 16, 17, 18, 19] lr32 :=
  rep_prod_eq (indices.getD 14 []) r30l r31l (by decide +kernel)
private theorem r33 : n10.Rep m10 ([15] ++ [21]) [15, 16, 17, 18, 19] (lr29 ++ lr32) :=
  (LFam.Rep.append r29l r32l (by decide +kernel))
private def lr34 : List ((ℕ × ℕ) × ℕ) := histograms.getD 27 []
private theorem r34l : n15.Rep m15 [25] [15] lr34 :=
  rep_prod_eq (indices.getD 15 []) r33 r28l (by decide +kernel)
private theorem r35 : n15s0.Rep m15s0 [25] [15] lr34 :=
  LFam.rep_split1 r34l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r36 : n15s1.Rep m15s1 [25] [15] lr34 :=
  LFam.rep_split1 r35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r37 : n15s2.Rep m15s2 [25] [15] lr34 :=
  LFam.rep_split1 r36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def cv15s3 : List ℕ := counts.getD 6 []
private theorem cnt15s3 : ∀ x, n15s3.count x = cv15s3.getD x 0 :=
  LFam.count_split1_list cnt15s2 r37 fresh15s3 (by decide) (by decide) (by decide)
      (by decide +kernel)

/-! #### 15s4 -/
private noncomputable def n15s4 := n15s3.split1 m15s3 26 53 54 15
private noncomputable def m15s4 : n15s4.ι → ℕ → Bool := fun i μ => m15s3 i (sOrig 26 53 54 μ)
private def adj15s4 : ℕ → ℕ → Bool := sAdj adj15s3 26 53 54 15
private theorem fresh15s4 : ∀ i, n15s3.lab i ≠ 53 ∧ n15s3.lab i ≠ 54 :=
  fun i => ⟨by have := lab15s3 i; omega, by have := lab15s3 i; omega⟩
private theorem sep15s4 : n15s4.Sep adj15s4 := LFam.sep_split1 sep15s3 smem15s3 (by decide)
    fresh15s4
private theorem smem15s4 : n15s4.SMem m15s4 := LFam.smem_split1 smem15s3 fresh15s4
private theorem lab15s4 : ∀ i, n15s4.lab i < 55 := LFam.lab_lt_split1 lab15s3 (by decide)
    (by decide)
private def lr38 : List ((ℕ × ℕ) × ℕ) := histograms.getD 28 []
private theorem r38l : n5.Rep m5 [6] [5, 6, 7] lr38 := rep5_eq (by decide +kernel)
private def lr39 : List ((ℕ × ℕ) × ℕ) := histograms.getD 29 []
private theorem r39l : n5.Rep m5 [5] [5, 6, 7] lr39 := rep5_eq (by decide +kernel)
private def lr40 : List ((ℕ × ℕ) × ℕ) := histograms.getD 30 []
private theorem r40l : n10.Rep m10 [16] [15, 16, 17, 18, 19] lr40 :=
  rep_prod_eq (indices.getD 16 []) r38l r39l (by decide +kernel)
private def lr41 : List ((ℕ × ℕ) × ℕ) := histograms.getD 31 []
private theorem r41l : n5.Rep m5 [7] [5, 6, 7] lr41 := rep5_eq (by decide +kernel)
private def lr42 : List ((ℕ × ℕ) × ℕ) := histograms.getD 32 []
private theorem r42l : n10.Rep m10 [17] [15, 16, 17, 18, 19] lr42 :=
  rep_prod_eq (indices.getD 17 []) r39l r41l (by decide +kernel)
private def lr43 : List ((ℕ × ℕ) × ℕ) := histograms.getD 33 []
private theorem r43l : n5.Rep m5 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [5, 6, 7] lr43 :=
  rep5_eq (by decide +kernel)
private def lr44 : List ((ℕ × ℕ) × ℕ) := histograms.getD 34 []
private theorem r44l : n10.Rep m10 [20] [15, 16, 17, 18, 19] lr44 :=
  rep_prod_eq (indices.getD 18 []) r43l r43l (by decide +kernel)
private theorem r45 : n10.Rep m10 ([16] ++ ([17] ++ [20])) [15, 16, 17, 18, 19] (lr40 ++ (lr42 ++
    lr44)) :=
  (LFam.Rep.append r40l (LFam.Rep.append r42l r44l (by decide +kernel)) (by decide +kernel))
private def lr46 : List ((ℕ × ℕ) × ℕ) := histograms.getD 35 []
private theorem r46l : n5.Rep m5 [5, 7] [5, 6, 7] lr46 := rep5_eq (by decide +kernel)
private def lr47 : List ((ℕ × ℕ) × ℕ) := histograms.getD 36 []
private theorem r47l : n15.Rep m15 [26] [15] lr47 :=
  rep_prod_eq (indices.getD 19 []) r45 r46l (by decide +kernel)
private theorem r48 : n15s0.Rep m15s0 [26] [15] lr47 :=
  LFam.rep_split1 r47l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r49 : n15s1.Rep m15s1 [26] [15] lr47 :=
  LFam.rep_split1 r48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r50 : n15s2.Rep m15s2 [26] [15] lr47 :=
  LFam.rep_split1 r49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r51 : n15s3.Rep m15s3 [26] [15] lr47 :=
  LFam.rep_split1 r50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def cv15s4 : List ℕ := counts.getD 7 []
private theorem cnt15s4 : ∀ x, n15s4.count x = cv15s4.getD x 0 :=
  LFam.count_split1_list cnt15s3 r51 fresh15s4 (by decide) (by decide) (by decide)
      (by decide +kernel)

/-! #### 15s5 -/
private noncomputable def n15s5 := n15s4.split1 m15s4 27 55 56 15
private noncomputable def m15s5 : n15s5.ι → ℕ → Bool := fun i μ => m15s4 i (sOrig 27 55 56 μ)
private def adj15s5 : ℕ → ℕ → Bool := sAdj adj15s4 27 55 56 15
private theorem fresh15s5 : ∀ i, n15s4.lab i ≠ 55 ∧ n15s4.lab i ≠ 56 :=
  fun i => ⟨by have := lab15s4 i; omega, by have := lab15s4 i; omega⟩
private theorem sep15s5 : n15s5.Sep adj15s5 := LFam.sep_split1 sep15s4 smem15s4 (by decide)
    fresh15s5
private theorem smem15s5 : n15s5.SMem m15s5 := LFam.smem_split1 smem15s4 fresh15s5
private def lr52 : List ((ℕ × ℕ) × ℕ) := histograms.getD 37 []
private theorem r52l : n10.Rep m10 [18] [15, 16, 17, 18, 19] lr52 :=
  rep_prod_eq (indices.getD 20 []) r41l r39l (by decide +kernel)
private def lr53 : List ((ℕ × ℕ) × ℕ) := histograms.getD 38 []
private theorem r53l : n10.Rep m10 [19] [15, 16, 17, 18, 19] lr53 :=
  rep_prod_eq (indices.getD 21 []) r39l r38l (by decide +kernel)
private theorem r54 : n10.Rep m10 ([18] ++ ([19] ++ [20])) [15, 16, 17, 18, 19] (lr52 ++ (lr53 ++
    lr44)) :=
  (LFam.Rep.append r52l (LFam.Rep.append r53l r44l (by decide +kernel)) (by decide +kernel))
private def lr55 : List ((ℕ × ℕ) × ℕ) := histograms.getD 39 []
private theorem r55l : n5.Rep m5 [5, 6] [5, 6, 7] lr55 := rep5_eq (by decide +kernel)
private def lr56 : List ((ℕ × ℕ) × ℕ) := histograms.getD 40 []
private theorem r56l : n15.Rep m15 [27] [15] lr56 :=
  rep_prod_eq (indices.getD 22 []) r54 r55l (by decide +kernel)
private theorem r57 : n15s0.Rep m15s0 [27] [15] lr56 :=
  LFam.rep_split1 r56l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r58 : n15s1.Rep m15s1 [27] [15] lr56 :=
  LFam.rep_split1 r57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r59 : n15s2.Rep m15s2 [27] [15] lr56 :=
  LFam.rep_split1 r58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r60 : n15s3.Rep m15s3 [27] [15] lr56 :=
  LFam.rep_split1 r59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r61 : n15s4.Rep m15s4 [27] [15] lr56 :=
  LFam.rep_split1 r60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def cv15s5 : List ℕ := counts.getD 8 []
private theorem cnt15s5 : ∀ x, n15s5.count x = cv15s5.getD x 0 :=
  LFam.count_split1_list cnt15s4 r61 fresh15s5 (by decide) (by decide) (by decide)
      (by decide +kernel)

/-- The six splits that turn `n15` into `n15s5` keep a histogram away from the split labels. If `h`
represents `n15` with its certificates `m15` on `Λ` and `S` (`r`), no split label (42, 43, 44, 25,
26, 27) and no new label (45 to 56) lies in `Λ` (`hΛ`), and no new label lies in `S` (`hS`), then
`h` represents `n15s5` with its certificates `m15s5` on `Λ` and `S`. -/
private theorem rep15s5 {Λ S : List ℕ} {h : List ((ℕ × ℕ) × ℕ)} (r : n15.Rep m15 Λ S h)
    (hΛ : ∀ l ∈ [42, 43, 44, 25, 26, 27, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], l ∉ Λ)
    (hS : ∀ l ∈ [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], l ∉ S) :
    n15s5.Rep m15s5 Λ S h := by
  iterate 6
    refine LFam.rep_split1 ?_ (hΛ _ (by decide)) (hΛ _ (by decide)) (hΛ _ (by decide))
      (hS _ (by decide)) (hS _ (by decide))
  exact r

/-! #### 25 -/
private def rho25 : Rule := rules.getD 2 []
private def adj25 : ℕ → ℕ → Bool := tblAdj (tables.getD 2 0) 11
private noncomputable def n25 := n15s5.prod n10 rho25
private theorem sep25 : n25.Sep adj25 := LFam.sep_prod sep15s5 sep10 (by decide +kernel)
private def cv25 : List ℕ := counts.getD 9 []
private theorem cnt25 : ∀ l, n25.count l = cv25.getD l 0 :=
  LFam.count_prod_eq cnt15s5 cnt10 (by decide +kernel)

/-! #### 30 -/
private def rho30 : Rule := rules.getD 3 []
private def adj30 : ℕ → ℕ → Bool := tblAdj (tables.getD 3 0) 22
private noncomputable def n30 := n15s5.prod n15s5 rho30
private theorem sep30 : n30.Sep adj30 := LFam.sep_prod sep15s5 sep15s5 (by decide +kernel)
private noncomputable def m30 := prodMem rho30 m15s5 m15s5
private theorem smem30 : n30.SMem m30 := LFam.smem_prod smem15s5 smem15s5
private def cv30 : List ℕ := counts.getD 10 []
private theorem cnt30 : ∀ l, n30.count l = cv30.getD l 0 :=
  LFam.count_prod_eq cnt15s5 cnt15s5 (by decide +kernel)
private theorem lab30 : ∀ i, n30.lab i < 22 := LFam.lab_lt_prod _ _ (by decide +kernel)

/-! #### 30s0 -/
private noncomputable def n30s0 := n30.split1 m30 19 22 23 13
private noncomputable def m30s0 : n30s0.ι → ℕ → Bool := fun i μ => m30 i (sOrig 19 22 23 μ)
private def adj30s0 : ℕ → ℕ → Bool := sAdj adj30 19 22 23 13
private theorem fresh30s0 : ∀ i, n30.lab i ≠ 22 ∧ n30.lab i ≠ 23 :=
  fun i => ⟨by have := lab30 i; omega, by have := lab30 i; omega⟩
private theorem sep30s0 : n30s0.Sep adj30s0 := LFam.sep_split1 sep30 smem30 (by decide) fresh30s0
private theorem smem30s0 : n30s0.SMem m30s0 := LFam.smem_split1 smem30 fresh30s0
private theorem lab30s0 : ∀ i, n30s0.lab i < 24 := LFam.lab_lt_split1 lab30 (by decide) (by decide)
private def lr62 : List ((ℕ × ℕ) × ℕ) := histograms.getD 41 []
private theorem r62l : n5.Rep m5 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7] lr62 :=
  rep5_eq (by decide +kernel)
private def lr63 : List ((ℕ × ℕ) × ℕ) := histograms.getD 42 []
private theorem r63l : n10.Rep m10 [32] [15, 16, 17, 18, 19] lr63 :=
  rep_prod_eq (indices.getD 23 []) r62l r62l (by decide +kernel)
private theorem r64 : n10.Rep m10 ([22] ++ ([23] ++ ([24] ++ ([25] ++ ([26] ++ ([27] ++ ([28] ++
    ([29] ++ ([30] ++ ([31] ++ [32])))))))))) [15, 16, 17, 18, 19] (lr1 ++ (lr4 ++ (lr5 ++ (lr8 ++
    (lr9 ++ (lr20 ++ (lr12 ++ (lr14 ++ (lr15 ++ (lr16 ++ lr63)))))))))) :=
  (LFam.Rep.append r1l (LFam.Rep.append r4l (LFam.Rep.append r5l (LFam.Rep.append r8l
      (LFam.Rep.append r9l (LFam.Rep.append r20l (LFam.Rep.append r12l (LFam.Rep.append r14l
      (LFam.Rep.append r15l (LFam.Rep.append r16l r63l (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private def lr65 : List ((ℕ × ℕ) × ℕ) := histograms.getD 43 []
private theorem r65l : n5.Rep m5 [39, 40, 41, 42, 43, 44, 45, 46] [5, 6, 7] lr65 :=
  rep5_eq (by decide +kernel)
private def lr66 : List ((ℕ × ℕ) × ℕ) := histograms.getD 44 []
-- The three largest product histograms (`er66`, `er74`, `er93`) are computed in declarations of
-- their own: together with the checks in `rep_prod_eq` they exceed, or nearly reach, the
-- default heartbeat limit.
private theorem er66 : mergeH (hProd rho15 [34, 35, 36, 37, 38, 40, 41] (combN (indices.getD 24 []))
    (lr1 ++ (lr4 ++ (lr5 ++ (lr8 ++ (lr9 ++ (lr20 ++ (lr12 ++ (lr14 ++ (lr15 ++ (lr16 ++
    lr63)))))))))) lr65) = lr66 := by
  decide +kernel
private theorem r66l : n15.Rep m15 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21] lr66 :=
  rep_prod_eq (indices.getD 24 []) r64 r65l er66
private theorem r72 : n15s5.Rep m15s5 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21]
    lr66 :=
  rep15s5 r66l (by decide +kernel) (by decide +kernel)
private def lr73 : List ((ℕ × ℕ) × ℕ) := histograms.getD 45 []
private theorem r73l : n5.Rep m5 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
    lr73 :=
  rep5_eq (by decide +kernel)
private def lr74 : List ((ℕ × ℕ) × ℕ) := histograms.getD 46 []
private theorem er74 : mergeH (hProd rho10 [22] (combN (indices.getD 25 [])) lr73 lr73) = lr74 := by
  decide +kernel
private theorem r74l : n10.Rep m10 [22] [15, 16, 17, 18, 19, 20, 21] lr74 :=
  rep_prod_eq (indices.getD 25 []) r73l r73l er74
private def lr75 : List ((ℕ × ℕ) × ℕ) := histograms.getD 47 []
private theorem r75l : n5.Rep m5 [40, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr75 :=
  rep5_eq (by decide +kernel)
private def lr76 : List ((ℕ × ℕ) × ℕ) := histograms.getD 48 []
private theorem r76l : n5.Rep m5 [41, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr76 :=
  rep5_eq (by decide +kernel)
private def lr77 : List ((ℕ × ℕ) × ℕ) := histograms.getD 49 []
private theorem r77l : n10.Rep m10 [23] [15, 16, 17, 18, 19, 20, 21] lr77 :=
  rep_prod_eq (indices.getD 26 []) r75l r76l (by decide +kernel)
private def lr78 : List ((ℕ × ℕ) × ℕ) := histograms.getD 50 []
private theorem r78l : n10.Rep m10 [24] [15, 16, 17, 18, 19, 20, 21] lr78 :=
  rep_prod_eq (indices.getD 27 []) r76l r75l (by decide +kernel)
private def lr79 : List ((ℕ × ℕ) × ℕ) := histograms.getD 51 []
private theorem r79l : n5.Rep m5 [42, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr79 :=
  rep5_eq (by decide +kernel)
private def lr80 : List ((ℕ × ℕ) × ℕ) := histograms.getD 52 []
private theorem r80l : n5.Rep m5 [43, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr80 :=
  rep5_eq (by decide +kernel)
private def lr81 : List ((ℕ × ℕ) × ℕ) := histograms.getD 53 []
private theorem r81l : n10.Rep m10 [25] [15, 16, 17, 18, 19, 20, 21] lr81 :=
  rep_prod_eq (indices.getD 28 []) r79l r80l (by decide +kernel)
private def lr82 : List ((ℕ × ℕ) × ℕ) := histograms.getD 54 []
private theorem r82l : n10.Rep m10 [26] [15, 16, 17, 18, 19, 20, 21] lr82 :=
  rep_prod_eq (indices.getD 29 []) r80l r79l (by decide +kernel)
private def lr83 : List ((ℕ × ℕ) × ℕ) := histograms.getD 55 []
private theorem r83l : n5.Rep m5 [44, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr83 :=
  rep5_eq (by decide +kernel)
private def lr84 : List ((ℕ × ℕ) × ℕ) := histograms.getD 56 []
private theorem r84l : n10.Rep m10 [27] [15, 16, 17, 18, 19, 20, 21] lr84 :=
  rep_prod_eq (indices.getD 30 []) r83l r83l (by decide +kernel)
private def lr85 : List ((ℕ × ℕ) × ℕ) := histograms.getD 57 []
private theorem r85l : n5.Rep m5 [45] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr85 :=
  rep5_eq (by decide +kernel)
private def lr86 : List ((ℕ × ℕ) × ℕ) := histograms.getD 58 []
private theorem r86l : n5.Rep m5 [44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr86 :=
  rep5_eq (by decide +kernel)
private def lr87 : List ((ℕ × ℕ) × ℕ) := histograms.getD 59 []
private theorem r87l : n10.Rep m10 [28] [15, 16, 17, 18, 19, 20, 21] lr87 :=
  rep_prod_eq (indices.getD 31 []) r85l r86l (by decide +kernel)
private def lr88 : List ((ℕ × ℕ) × ℕ) := histograms.getD 60 []
private theorem r88l : n5.Rep m5 [46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr88 :=
  rep5_eq (by decide +kernel)
private def lr89 : List ((ℕ × ℕ) × ℕ) := histograms.getD 61 []
private theorem r89l : n10.Rep m10 [29] [15, 16, 17, 18, 19, 20, 21] lr89 :=
  rep_prod_eq (indices.getD 32 []) r86l r88l (by decide +kernel)
private def lr90 : List ((ℕ × ℕ) × ℕ) := histograms.getD 62 []
private theorem r90l : n10.Rep m10 [30] [15, 16, 17, 18, 19, 20, 21] lr90 :=
  rep_prod_eq (indices.getD 33 []) r88l r86l (by decide +kernel)
private def lr91 : List ((ℕ × ℕ) × ℕ) := histograms.getD 63 []
private theorem r91l : n10.Rep m10 [31] [15, 16, 17, 18, 19, 20, 21] lr91 :=
  rep_prod_eq (indices.getD 34 []) r86l r85l (by decide +kernel)
private def lr92 : List ((ℕ × ℕ) × ℕ) := histograms.getD 64 []
private theorem r92l : n5.Rep m5 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr92 :=
  rep5_eq (by decide +kernel)
private def lr93 : List ((ℕ × ℕ) × ℕ) := histograms.getD 65 []
private theorem er93 : mergeH (hProd rho10 [32] (combN (indices.getD 35 [])) lr92 lr92) = lr93 := by
  decide +kernel
private theorem r93l : n10.Rep m10 [32] [15, 16, 17, 18, 19, 20, 21] lr93 :=
  rep_prod_eq (indices.getD 35 []) r92l r92l er93
private theorem r94 : n10.Rep m10 ([22] ++ ([23] ++ ([24] ++ ([25] ++ ([26] ++ ([27] ++ ([28] ++
    ([29] ++ ([30] ++ ([31] ++ [32])))))))))) [15, 16, 17, 18, 19, 20, 21] (lr74 ++ (lr77 ++
    (lr78 ++ (lr81 ++ (lr82 ++ (lr84 ++ (lr87 ++ (lr89 ++ (lr90 ++ (lr91 ++ lr93)))))))))) :=
  (LFam.Rep.append r74l (LFam.Rep.append r77l (LFam.Rep.append r78l (LFam.Rep.append r81l
      (LFam.Rep.append r82l (LFam.Rep.append r84l (LFam.Rep.append r87l (LFam.Rep.append r89l
      (LFam.Rep.append r90l (LFam.Rep.append r91l r93l (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private def lr95 : List ((ℕ × ℕ) × ℕ) := histograms.getD 66 []
private theorem r95l : n15.Rep m15 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] lr95 :=
  rep_prod_eq (indices.getD 36 []) r94 r65l (by decide +kernel)
private theorem r101 : n15s5.Rep m15s5 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] lr95 :=
  rep15s5 r95l (by decide +kernel) (by decide +kernel)
private def lr102 : List ((ℕ × ℕ) × ℕ) := histograms.getD 67 []
private theorem r102l : n30.Rep m30 [19] [13] lr102 :=
  rep_prod_eq (indices.getD 37 []) r72 r101 (by decide +kernel)
private def cv30s0 : List ℕ := counts.getD 11 []
private theorem cnt30s0 : ∀ x, n30s0.count x = cv30s0.getD x 0 :=
  LFam.count_split1_list cnt30 r102l fresh30s0 (by decide) (by decide) (by decide)
      (by decide +kernel)

/-! #### 30s1 -/
private noncomputable def n30s1 := n30s0.split1 m30s0 20 24 25 13
private noncomputable def m30s1 : n30s1.ι → ℕ → Bool := fun i μ => m30s0 i (sOrig 20 24 25 μ)
private def adj30s1 : ℕ → ℕ → Bool := sAdj adj30s0 20 24 25 13
private theorem fresh30s1 : ∀ i, n30s0.lab i ≠ 24 ∧ n30s0.lab i ≠ 25 :=
  fun i => ⟨by have := lab30s0 i; omega, by have := lab30s0 i; omega⟩
private theorem sep30s1 : n30s1.Sep adj30s1 := LFam.sep_split1 sep30s0 smem30s0 (by decide)
    fresh30s1
private theorem smem30s1 : n30s1.SMem m30s1 := LFam.smem_split1 smem30s0 fresh30s1
private theorem lab30s1 : ∀ i, n30s1.lab i < 26 := LFam.lab_lt_split1 lab30s0 (by decide)
    (by decide)
private def lr103 : List ((ℕ × ℕ) × ℕ) := histograms.getD 68 []
private theorem r103l : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    74, 75] [5, 6, 7] lr103 :=
  rep5_eq (by decide +kernel)
private def lr104 : List ((ℕ × ℕ) × ℕ) := histograms.getD 69 []
private theorem r104l : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    76, 77] [5, 6, 7] lr104 :=
  rep5_eq (by decide +kernel)
private def lr105 : List ((ℕ × ℕ) × ℕ) := histograms.getD 70 []
private theorem r105l : n10.Rep m10 [33] [15, 16, 17, 18, 19] lr105 :=
  rep_prod_eq (indices.getD 38 []) r103l r104l (by decide +kernel)
private theorem r106 : n10.Rep m10 ([23] ++ ([27] ++ [33])) [15, 16, 17, 18, 19] (lr4 ++ (lr20 ++
    lr105)) :=
  (LFam.Rep.append r4l (LFam.Rep.append r20l r105l (by decide +kernel)) (by decide +kernel))
private def lr107 : List ((ℕ × ℕ) × ℕ) := histograms.getD 71 []
private theorem r107l : n5.Rep m5 [41, 44, 45, 46] [5, 6, 7] lr107 := rep5_eq (by decide +kernel)
private def lr108 : List ((ℕ × ℕ) × ℕ) := histograms.getD 72 []
private theorem r108l : n15.Rep m15 [35, 39] [15, 16, 17, 18, 19, 20, 21] lr108 :=
  rep_prod_eq (indices.getD 39 []) r106 r107l (by decide +kernel)
private theorem r114 : n15s5.Rep m15s5 [35, 39] [15, 16, 17, 18, 19, 20, 21] lr108 :=
  rep15s5 r108l (by decide +kernel) (by decide +kernel)
private def lr115 : List ((ℕ × ℕ) × ℕ) := histograms.getD 73 []
private theorem r115l : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    74, 75] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr115 :=
  rep5_eq (by decide +kernel)
private def lr116 : List ((ℕ × ℕ) × ℕ) := histograms.getD 74 []
private theorem r116l : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr116 :=
  rep5_eq (by decide +kernel)
private def lr117 : List ((ℕ × ℕ) × ℕ) := histograms.getD 75 []
private theorem r117l : n10.Rep m10 [33] [15, 16, 17, 18, 19, 20, 21] lr117 :=
  rep_prod_eq (indices.getD 40 []) r115l r116l (by decide +kernel)
private theorem r118 : n10.Rep m10 ([24] ++ ([27] ++ [33])) [15, 16, 17, 18, 19, 20, 21] (lr78 ++
    (lr84 ++ lr117)) :=
  (LFam.Rep.append r78l (LFam.Rep.append r84l r117l (by decide +kernel)) (by decide +kernel))
private def lr119 : List ((ℕ × ℕ) × ℕ) := histograms.getD 76 []
private theorem r119l : n5.Rep m5 [40, 44, 45, 46] [5, 6, 7] lr119 := rep5_eq (by decide +kernel)
private def lr120 : List ((ℕ × ℕ) × ℕ) := histograms.getD 77 []
private theorem r120l : n15.Rep m15 [36, 39] [28, 29, 30] lr120 :=
  rep_prod_eq (indices.getD 41 []) r118 r119l (by decide +kernel)
private theorem r126 : n15s5.Rep m15s5 [36, 39] [28, 29, 30] lr120 :=
  rep15s5 r120l (by decide +kernel) (by decide +kernel)
private def lr127 : List ((ℕ × ℕ) × ℕ) := histograms.getD 78 []
private theorem r127l : n30.Rep m30 [20] [13] lr127 :=
  rep_prod_eq (indices.getD 42 []) r114 r126 (by decide +kernel)
private theorem r128 : n30s0.Rep m30s0 [20] [13] lr127 :=
  LFam.rep_split1 r127l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def cv30s1 : List ℕ := counts.getD 12 []
private theorem cnt30s1 : ∀ x, n30s1.count x = cv30s1.getD x 0 :=
  LFam.count_split1_list cnt30s0 r128 fresh30s1 (by decide) (by decide) (by decide)
      (by decide +kernel)

/-! #### 30s2 -/
private noncomputable def n30s2 := n30s1.split1 m30s1 21 26 27 13
private def adj30s2 : ℕ → ℕ → Bool := sAdj adj30s1 21 26 27 13
private theorem fresh30s2 : ∀ i, n30s1.lab i ≠ 26 ∧ n30s1.lab i ≠ 27 :=
  fun i => ⟨by have := lab30s1 i; omega, by have := lab30s1 i; omega⟩
private theorem sep30s2 : n30s2.Sep adj30s2 := LFam.sep_split1 sep30s1 smem30s1 (by decide)
    fresh30s2
private theorem r129 : n10.Rep m10 ([24] ++ ([27] ++ [33])) [15, 16, 17, 18, 19] (lr5 ++ (lr20 ++
    lr105)) :=
  (LFam.Rep.append r5l (LFam.Rep.append r20l r105l (by decide +kernel)) (by decide +kernel))
private def lr130 : List ((ℕ × ℕ) × ℕ) := histograms.getD 79 []
private theorem r130l : n15.Rep m15 [36, 39] [15, 16, 17, 18, 19, 20, 21] lr130 :=
  rep_prod_eq (indices.getD 43 []) r129 r119l (by decide +kernel)
private theorem r136 : n15s5.Rep m15s5 [36, 39] [15, 16, 17, 18, 19, 20, 21] lr130 :=
  rep15s5 r130l (by decide +kernel) (by decide +kernel)
private theorem r137 : n10.Rep m10 ([23] ++ ([27] ++ [33])) [15, 16, 17, 18, 19, 20, 21] (lr77 ++
    (lr84 ++ lr117)) :=
  (LFam.Rep.append r77l (LFam.Rep.append r84l r117l (by decide +kernel)) (by decide +kernel))
private def lr138 : List ((ℕ × ℕ) × ℕ) := histograms.getD 80 []
private theorem r138l : n15.Rep m15 [35, 39] [28, 29, 30] lr138 :=
  rep_prod_eq (indices.getD 44 []) r137 r107l (by decide +kernel)
private theorem r144 : n15s5.Rep m15s5 [35, 39] [28, 29, 30] lr138 :=
  rep15s5 r138l (by decide +kernel) (by decide +kernel)
private def lr145 : List ((ℕ × ℕ) × ℕ) := histograms.getD 81 []
private theorem r145l : n30.Rep m30 [21] [13] lr145 :=
  rep_prod_eq (indices.getD 45 []) r136 r144 (by decide +kernel)
private theorem r146 : n30s0.Rep m30s0 [21] [13] lr145 :=
  LFam.rep_split1 r145l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r147 : n30s1.Rep m30s1 [21] [13] lr145 :=
  LFam.rep_split1 r146 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def cv30s2 : List ℕ := counts.getD 13 []
private theorem cnt30s2 : ∀ x, n30s2.count x = cv30s2.getD x 0 :=
  LFam.count_split1_list cnt30s1 r147 fresh30s2 (by decide) (by decide) (by decide)
      (by decide +kernel)

/-! #### 40 -/
private def rho40 : Rule := rules.getD 4 []
private def adj40 : ℕ → ℕ → Bool := tblAdj (tables.getD 4 0) 8
private noncomputable def n40 := n15s5.prod n25 rho40
private theorem sep40 : n40.Sep adj40 := LFam.sep_prod sep15s5 sep25 (by decide +kernel)
private def cv40 : List ℕ := counts.getD 14 []
private theorem cnt40 : ∀ l, n40.count l = cv40.getD l 0 :=
  LFam.count_prod_eq cnt15s5 cnt25 (by decide +kernel)

/-! #### 55 -/
private def rho55 : Rule := rules.getD 5 []
private def adj55 : ℕ → ℕ → Bool := tblAdj (tables.getD 5 0) 8
private noncomputable def n55 := n30s2.prod n25 rho55
private theorem sep55 : n55.Sep adj55 := LFam.sep_prod sep30s2 sep25 (by decide +kernel)
private def cv55 : List ℕ := counts.getD 15 []
private theorem cnt55 : ∀ l, n55.count l = cv55.getD l 0 :=
  LFam.count_prod_eq cnt30s2 cnt25 (by decide +kernel)

/-! #### R30 -/
private def rhoR30 : Rule := rules.getD 6 []
private def adjR30 : ℕ → ℕ → Bool := tblAdj (tables.getD 6 0) 7
private noncomputable def nR30 := n30s2.prod unitFam rhoR30
private theorem sepR30 : nR30.Sep adjR30 := LFam.sep_prod (a := adj30s2) (b := (fun _ _ => false))
    sep30s2 unitFam_sep (by decide +kernel)
private def cvR30 : List ℕ := counts.getD 16 []
private theorem cntR30 : ∀ l, nR30.count l = cvR30.getD l 0 :=
  LFam.count_prod_eq cnt30s2 unitFam_count (by decide +kernel)

/-! #### R40 -/
private def rhoR40 : Rule := rules.getD 7 []
private def adjR40 : ℕ → ℕ → Bool := tblAdj (tables.getD 7 0) 7
private noncomputable def nR40 := n40.prod unitFam rhoR40
private theorem sepR40 : nR40.Sep adjR40 := LFam.sep_prod (a := adj40) (b := (fun _ _ => false))
    sep40 unitFam_sep (by decide +kernel)
private def cvR40 : List ℕ := counts.getD 17 []
private theorem cntR40 : ∀ l, nR40.count l = cvR40.getD l 0 :=
  LFam.count_prod_eq cnt40 unitFam_count (by decide +kernel)

/-! #### R55 -/
private def rhoR55 : Rule := rules.getD 8 []
private def adjR55 : ℕ → ℕ → Bool := tblAdj (tables.getD 8 0) 7
private noncomputable def nR55 := n55.prod unitFam rhoR55
private theorem sepR55 : nR55.Sep adjR55 := LFam.sep_prod (a := adj55) (b := (fun _ _ => false))
    sep55 unitFam_sep (by decide +kernel)
private def cvR55 : List ℕ := counts.getD 18 []
private theorem cntR55 : ∀ l, nR55.count l = cvR55.getD l 0 :=
  LFam.count_prod_eq cnt55 unitFam_count (by decide +kernel)

/-! #### Q -/
private def rhoQ : Rule := rules.getD 9 []
private def adjQ : ℕ → ℕ → Bool := tblAdj (tables.getD 9 0) 49
private noncomputable def nQ := nR30.prod nR55 rhoQ
private theorem sepQ : nQ.Sep adjQ := LFam.sep_prod (a := adjR30) (b := adjR55) sepR30 sepR55
    (by decide +kernel)
private def cvQ : List ℕ := counts.getD 19 []
private theorem cntQ : ∀ l, nQ.count l = cvQ.getD l 0 :=
  LFam.count_prod_eq cntR30 cntR55 (by decide +kernel)

/-! #### 125 -/
private def rho125 : Rule := rules.getD 10 []
private def adj125 : ℕ → ℕ → Bool := tblAdj (tables.getD 10 0) 6
private noncomputable def n125 := nQ.prod nR40 rho125
private theorem sep125 : n125.Sep adj125 := LFam.sep_prod (a := adjQ) (b := adjR40) sepQ sepR40
    (by decide +kernel)
private def cv125 : List ℕ := counts.getD 20 []
private theorem cnt125 : ∀ l, n125.count l = cv125.getD l 0 :=
  LFam.count_prod_eq cntQ cntR40 (by decide +kernel)

/-! #### F -/
private def rhoF : Rule := rules.getD 11 []
private def adjF : ℕ → ℕ → Bool := tblAdj (tables.getD 11 0) 36
private noncomputable def nF := n125.prod n125 rhoF
private theorem sepF : nF.Sep adjF := LFam.sep_prod (a := adj125) (b := adj125) sep125 sep125
    (by decide +kernel)
private def cvF : List ℕ := counts.getD 21 []
private theorem cntF : ∀ l, nF.count l = cvF.getD l 0 :=
  LFam.count_prod_eq cnt125 cnt125 (by decide +kernel)

/-! ### The code of length 250 -/
private theorem halfSize_le : halfSize ≤ ([0, 22, 33, 17, 26, 10, 25].map nF.count).sum := by
  rw [List.map_congr_left fun l _ => cntF l]
  decide +kernel
private theorem exists_code_halfSize :
    ∃ A : Finset (Fin 250 → ZMod 7), IsCycleCode 7 A ∧ halfSize ≤ A.card := by
  obtain ⟨A, hA, hcard⟩ := nF.exists_code sepF [0, 22, 33, 17, 26, 10, 25] (by decide +kernel)
      (by decide)
  exact ⟨A, hA, hcard ▸ halfSize_le⟩

/-- **Tandon's dimension-500 code for the 7-cycle.** Let $M^*$ be Tandon's dimension-500 code
size. There is an independent code for the $7$-cycle consisting of words of length $500$ over
$\mathbb{Z}/7\mathbb{Z}$ with exactly $M^*$ codewords.

Source: Tandon, arXiv:2608.30273, exact dimension-500 construction. -/
theorem tandon2026Construction :
  ∃ A : Finset (Fin 500 → ZMod 7), IsCycleCode 7 A ∧ A.card = tandon2026Mstar := by
  obtain ⟨A, hA, hcard⟩ := exists_code_halfSize
  obtain ⟨C, hC, hCcard⟩ := exists_append_code hA hA
  refine exists_code_card_eq hC ?_
  rw [hCcard, tandon2026Mstar_eq_sq, sq]
  exact Nat.mul_le_mul hcard hcard

/-- **Tandon's lower bound for the capacity of the 7-cycle.** Let $M^*$ be Tandon's
dimension-500 code size. The Shannon capacity of the $7$-cycle is at least $(M^*)^{1/500}$.

Source: Tandon, arXiv:2608.30273, exact dimension-500 root rate. -/
theorem tandon2026LowerBound :
  ENNReal.rpow (tandon2026Mstar : ENNReal) ((500 : ℝ)⁻¹) ≤ shannonCapacityCycle 7 :=
  cycleConstruction_implies_lowerBound 7 500 tandon2026Mstar (by decide) tandon2026Construction

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
