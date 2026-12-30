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
private def hr0 := hBase0 wordClasses a0 39 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7] ++ mergeH (hBase1
    wordClasses 39 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7])
private theorem r0 : n5.Rep m5 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7] hr0 := rep_base5 wordClasses
    a0 39 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7]
private def lr0 : List ((ℕ × ℕ) × ℕ) := histograms.getD 0 []
private theorem er0 : hr0 = lr0 := by decide +kernel
private theorem r0l : n5.Rep m5 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7] lr0 := er0 ▸ r0
private def hr1 := mergeH (hProd rho10 [22] (combN (indices.getD 0 [])) lr0 lr0)
private theorem r1 : n10.Rep m10 [22] [15, 16, 17, 18, 19] hr1 :=
  (LFam.rep_prod r0l r0l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr1 : List ((ℕ × ℕ) × ℕ) := histograms.getD 1 []
private theorem er1 : hr1 = lr1 := by decide +kernel
private theorem r1l : n10.Rep m10 [22] [15, 16, 17, 18, 19] lr1 := er1 ▸ r1
private def hr2 := hBase0 wordClasses a0 39 [40, 44] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [40,
    44] [5, 6, 7])
private theorem r2 : n5.Rep m5 [40, 44] [5, 6, 7] hr2 := rep_base5 wordClasses a0 39 [40, 44] [5, 6,
    7]
private def lr2 : List ((ℕ × ℕ) × ℕ) := histograms.getD 2 []
private theorem er2 : hr2 = lr2 := by decide +kernel
private theorem r2l : n5.Rep m5 [40, 44] [5, 6, 7] lr2 := er2 ▸ r2
private def hr3 := hBase0 wordClasses a0 39 [41, 44] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [41,
    44] [5, 6, 7])
private theorem r3 : n5.Rep m5 [41, 44] [5, 6, 7] hr3 := rep_base5 wordClasses a0 39 [41, 44] [5, 6,
    7]
private def lr3 : List ((ℕ × ℕ) × ℕ) := histograms.getD 3 []
private theorem er3 : hr3 = lr3 := by decide +kernel
private theorem r3l : n5.Rep m5 [41, 44] [5, 6, 7] lr3 := er3 ▸ r3
private def hr4 := mergeH (hProd rho10 [23] (combN (indices.getD 1 [])) lr2 lr3)
private theorem r4 : n10.Rep m10 [23] [15, 16, 17, 18, 19] hr4 :=
  (LFam.rep_prod r2l r3l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr4 : List ((ℕ × ℕ) × ℕ) := histograms.getD 4 []
private theorem er4 : hr4 = lr4 := by decide +kernel
private theorem r4l : n10.Rep m10 [23] [15, 16, 17, 18, 19] lr4 := er4 ▸ r4
private def hr5 := mergeH (hProd rho10 [24] (combN (indices.getD 2 [])) lr3 lr2)
private theorem r5 : n10.Rep m10 [24] [15, 16, 17, 18, 19] hr5 :=
  (LFam.rep_prod r3l r2l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr5 : List ((ℕ × ℕ) × ℕ) := histograms.getD 5 []
private theorem er5 : hr5 = lr5 := by decide +kernel
private theorem r5l : n10.Rep m10 [24] [15, 16, 17, 18, 19] lr5 := er5 ▸ r5
private def hr6 := hBase0 wordClasses a0 39 [42, 44] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [42,
    44] [5, 6, 7])
private theorem r6 : n5.Rep m5 [42, 44] [5, 6, 7] hr6 := rep_base5 wordClasses a0 39 [42, 44] [5, 6,
    7]
private def lr6 : List ((ℕ × ℕ) × ℕ) := histograms.getD 6 []
private theorem er6 : hr6 = lr6 := by decide +kernel
private theorem r6l : n5.Rep m5 [42, 44] [5, 6, 7] lr6 := er6 ▸ r6
private def hr7 := hBase0 wordClasses a0 39 [43, 44] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [43,
    44] [5, 6, 7])
private theorem r7 : n5.Rep m5 [43, 44] [5, 6, 7] hr7 := rep_base5 wordClasses a0 39 [43, 44] [5, 6,
    7]
private def lr7 : List ((ℕ × ℕ) × ℕ) := histograms.getD 7 []
private theorem er7 : hr7 = lr7 := by decide +kernel
private theorem r7l : n5.Rep m5 [43, 44] [5, 6, 7] lr7 := er7 ▸ r7
private def hr8 := mergeH (hProd rho10 [25] (combN (indices.getD 3 [])) lr6 lr7)
private theorem r8 : n10.Rep m10 [25] [15, 16, 17, 18, 19] hr8 :=
  (LFam.rep_prod r6l r7l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr8 : List ((ℕ × ℕ) × ℕ) := histograms.getD 8 []
private theorem er8 : hr8 = lr8 := by decide +kernel
private theorem r8l : n10.Rep m10 [25] [15, 16, 17, 18, 19] lr8 := er8 ▸ r8
private def hr9 := mergeH (hProd rho10 [26] (combN (indices.getD 4 [])) lr7 lr6)
private theorem r9 : n10.Rep m10 [26] [15, 16, 17, 18, 19] hr9 :=
  (LFam.rep_prod r7l r6l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr9 : List ((ℕ × ℕ) × ℕ) := histograms.getD 9 []
private theorem er9 : hr9 = lr9 := by decide +kernel
private theorem r9l : n10.Rep m10 [26] [15, 16, 17, 18, 19] lr9 := er9 ▸ r9
private def hr10 := hBase0 wordClasses a0 39 [45] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [45]
    [5, 6, 7])
private theorem r10 : n5.Rep m5 [45] [5, 6, 7] hr10 := rep_base5 wordClasses a0 39 [45] [5, 6, 7]
private def lr10 : List ((ℕ × ℕ) × ℕ) := histograms.getD 10 []
private theorem er10 : hr10 = lr10 := by decide +kernel
private theorem r10l : n5.Rep m5 [45] [5, 6, 7] lr10 := er10 ▸ r10
private def hr11 := hBase0 wordClasses a0 39 [44] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [44]
    [5, 6, 7])
private theorem r11 : n5.Rep m5 [44] [5, 6, 7] hr11 := rep_base5 wordClasses a0 39 [44] [5, 6, 7]
private def lr11 : List ((ℕ × ℕ) × ℕ) := histograms.getD 11 []
private theorem er11 : hr11 = lr11 := by decide +kernel
private theorem r11l : n5.Rep m5 [44] [5, 6, 7] lr11 := er11 ▸ r11
private def hr12 := mergeH (hProd rho10 [28] (combN (indices.getD 5 [])) lr10 lr11)
private theorem r12 : n10.Rep m10 [28] [15, 16, 17, 18, 19] hr12 :=
  (LFam.rep_prod r10l r11l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr12 : List ((ℕ × ℕ) × ℕ) := histograms.getD 12 []
private theorem er12 : hr12 = lr12 := by decide +kernel
private theorem r12l : n10.Rep m10 [28] [15, 16, 17, 18, 19] lr12 := er12 ▸ r12
private def hr13 := hBase0 wordClasses a0 39 [46] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [46]
    [5, 6, 7])
private theorem r13 : n5.Rep m5 [46] [5, 6, 7] hr13 := rep_base5 wordClasses a0 39 [46] [5, 6, 7]
private def lr13 : List ((ℕ × ℕ) × ℕ) := histograms.getD 13 []
private theorem er13 : hr13 = lr13 := by decide +kernel
private theorem r13l : n5.Rep m5 [46] [5, 6, 7] lr13 := er13 ▸ r13
private def hr14 := mergeH (hProd rho10 [29] (combN (indices.getD 6 [])) lr11 lr13)
private theorem r14 : n10.Rep m10 [29] [15, 16, 17, 18, 19] hr14 :=
  (LFam.rep_prod r11l r13l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr14 : List ((ℕ × ℕ) × ℕ) := histograms.getD 14 []
private theorem er14 : hr14 = lr14 := by decide +kernel
private theorem r14l : n10.Rep m10 [29] [15, 16, 17, 18, 19] lr14 := er14 ▸ r14
private def hr15 := mergeH (hProd rho10 [30] (combN (indices.getD 7 [])) lr13 lr11)
private theorem r15 : n10.Rep m10 [30] [15, 16, 17, 18, 19] hr15 :=
  (LFam.rep_prod r13l r11l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr15 : List ((ℕ × ℕ) × ℕ) := histograms.getD 15 []
private theorem er15 : hr15 = lr15 := by decide +kernel
private theorem r15l : n10.Rep m10 [30] [15, 16, 17, 18, 19] lr15 := er15 ▸ r15
private def hr16 := mergeH (hProd rho10 [31] (combN (indices.getD 8 [])) lr11 lr10)
private theorem r16 : n10.Rep m10 [31] [15, 16, 17, 18, 19] hr16 :=
  (LFam.rep_prod r11l r10l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr16 : List ((ℕ × ℕ) × ℕ) := histograms.getD 16 []
private theorem er16 : hr16 = lr16 := by decide +kernel
private theorem r16l : n10.Rep m10 [31] [15, 16, 17, 18, 19] lr16 := er16 ▸ r16
private theorem r17 : n10.Rep m10 ([22] ++ ([23] ++ ([24] ++ ([25] ++ ([26] ++ ([28] ++ ([29] ++
    ([30] ++ [31])))))))) [15, 16, 17, 18, 19] (lr1 ++ (lr4 ++ (lr5 ++ (lr8 ++ (lr9 ++ (lr12 ++
    (lr14 ++ (lr15 ++ lr16)))))))) :=
  (LFam.Rep.append r1l (LFam.Rep.append r4l (LFam.Rep.append r5l (LFam.Rep.append r8l
      (LFam.Rep.append r9l (LFam.Rep.append r12l (LFam.Rep.append r14l (LFam.Rep.append r15l r16l
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private def hr18 := mergeH (hProd rho15 [42] (combN (indices.getD 9 [])) (lr1 ++ (lr4 ++ (lr5 ++
    (lr8 ++ (lr9 ++ (lr12 ++ (lr14 ++ (lr15 ++ lr16)))))))) lr0)
private theorem r18 : n15.Rep m15 [42] [15] hr18 :=
  (LFam.rep_prod r17 r0l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr18 : List ((ℕ × ℕ) × ℕ) := histograms.getD 17 []
private theorem er18 : hr18 = lr18 := by decide +kernel
private theorem r18l : n15.Rep m15 [42] [15] lr18 := er18 ▸ r18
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
private def hr19 := hBase0 wordClasses a0 39 [44, 45, 46] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39
    [44, 45, 46] [5, 6, 7])
private theorem r19 : n5.Rep m5 [44, 45, 46] [5, 6, 7] hr19 := rep_base5 wordClasses a0 39 [44, 45,
    46] [5, 6, 7]
private def lr19 : List ((ℕ × ℕ) × ℕ) := histograms.getD 18 []
private theorem er19 : hr19 = lr19 := by decide +kernel
private theorem r19l : n5.Rep m5 [44, 45, 46] [5, 6, 7] lr19 := er19 ▸ r19
private def hr20 := mergeH (hProd rho10 [27] (combN (indices.getD 10 [])) lr19 lr19)
private theorem r20 : n10.Rep m10 [27] [15, 16, 17, 18, 19] hr20 :=
  (LFam.rep_prod r19l r19l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr20 : List ((ℕ × ℕ) × ℕ) := histograms.getD 19 []
private theorem er20 : hr20 = lr20 := by decide +kernel
private theorem r20l : n10.Rep m10 [27] [15, 16, 17, 18, 19] lr20 := er20 ▸ r20
private theorem r21 : n10.Rep m10 ([23] ++ [27]) [15, 16, 17, 18, 19] (lr4 ++ lr20) :=
  (LFam.Rep.append r4l r20l (by decide +kernel))
private def hr22 := mergeH (hProd rho15 [43] (combN (indices.getD 11 [])) (lr4 ++ lr20) lr3)
private theorem r22 : n15.Rep m15 [43] [15] hr22 :=
  (LFam.rep_prod r21 r3l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr22 : List ((ℕ × ℕ) × ℕ) := histograms.getD 20 []
private theorem er22 : hr22 = lr22 := by decide +kernel
private theorem r22l : n15.Rep m15 [43] [15] lr22 := er22 ▸ r22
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
private def hr25 := mergeH (hProd rho15 [44] (combN (indices.getD 12 [])) (lr5 ++ lr20) lr2)
private theorem r25 : n15.Rep m15 [44] [15] hr25 :=
  (LFam.rep_prod r24 r2l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr25 : List ((ℕ × ℕ) × ℕ) := histograms.getD 21 []
private theorem er25 : hr25 = lr25 := by decide +kernel
private theorem r25l : n15.Rep m15 [44] [15] lr25 := er25 ▸ r25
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
private def hr28 := hBase0 wordClasses a0 39 [5, 6, 7] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39
    [5, 6, 7] [5, 6, 7])
private theorem r28 : n5.Rep m5 [5, 6, 7] [5, 6, 7] hr28 := rep_base5 wordClasses a0 39 [5, 6, 7]
    [5, 6, 7]
private def lr28 : List ((ℕ × ℕ) × ℕ) := histograms.getD 22 []
private theorem er28 : hr28 = lr28 := by decide +kernel
private theorem r28l : n5.Rep m5 [5, 6, 7] [5, 6, 7] lr28 := er28 ▸ r28
private def hr29 := mergeH (hProd rho10 [15] (combN (indices.getD 13 [])) lr28 lr28)
private theorem r29 : n10.Rep m10 [15] [15, 16, 17, 18, 19] hr29 :=
  (LFam.rep_prod r28l r28l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr29 : List ((ℕ × ℕ) × ℕ) := histograms.getD 23 []
private theorem er29 : hr29 = lr29 := by decide +kernel
private theorem r29l : n10.Rep m10 [15] [15, 16, 17, 18, 19] lr29 := er29 ▸ r29
private def hr30 := hBase0 wordClasses a0 39 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    25, 29, 35, 36] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 25, 29, 35, 36] [5, 6, 7])
private theorem r30 : n5.Rep m5 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 29, 35,
    36] [5, 6, 7] hr30 := rep_base5 wordClasses a0 39 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 25, 29, 35, 36] [5, 6, 7]
private def lr30 : List ((ℕ × ℕ) × ℕ) := histograms.getD 24 []
private theorem er30 : hr30 = lr30 := by decide +kernel
private theorem r30l : n5.Rep m5 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 29, 35,
    36] [5, 6, 7] lr30 := er30 ▸ r30
private def hr31 := hBase0 wordClasses a0 39 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    25, 29, 37, 38] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 25, 29, 37, 38] [5, 6, 7])
private theorem r31 : n5.Rep m5 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 29, 37,
    38] [5, 6, 7] hr31 := rep_base5 wordClasses a0 39 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 25, 29, 37, 38] [5, 6, 7]
private def lr31 : List ((ℕ × ℕ) × ℕ) := histograms.getD 25 []
private theorem er31 : hr31 = lr31 := by decide +kernel
private theorem r31l : n5.Rep m5 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 29, 37,
    38] [5, 6, 7] lr31 := er31 ▸ r31
private def hr32 := mergeH (hProd rho10 [21] (combN (indices.getD 14 [])) lr30 lr31)
private theorem r32 : n10.Rep m10 [21] [15, 16, 17, 18, 19] hr32 :=
  (LFam.rep_prod r30l r31l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr32 : List ((ℕ × ℕ) × ℕ) := histograms.getD 26 []
private theorem er32 : hr32 = lr32 := by decide +kernel
private theorem r32l : n10.Rep m10 [21] [15, 16, 17, 18, 19] lr32 := er32 ▸ r32
private theorem r33 : n10.Rep m10 ([15] ++ [21]) [15, 16, 17, 18, 19] (lr29 ++ lr32) :=
  (LFam.Rep.append r29l r32l (by decide +kernel))
private def hr34 := mergeH (hProd rho15 [25] (combN (indices.getD 15 [])) (lr29 ++ lr32) lr28)
private theorem r34 : n15.Rep m15 [25] [15] hr34 :=
  (LFam.rep_prod r33 r28l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr34 : List ((ℕ × ℕ) × ℕ) := histograms.getD 27 []
private theorem er34 : hr34 = lr34 := by decide +kernel
private theorem r34l : n15.Rep m15 [25] [15] lr34 := er34 ▸ r34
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
private def hr38 := hBase0 wordClasses a0 39 [6] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [6] [5,
    6, 7])
private theorem r38 : n5.Rep m5 [6] [5, 6, 7] hr38 := rep_base5 wordClasses a0 39 [6] [5, 6, 7]
private def lr38 : List ((ℕ × ℕ) × ℕ) := histograms.getD 28 []
private theorem er38 : hr38 = lr38 := by decide +kernel
private theorem r38l : n5.Rep m5 [6] [5, 6, 7] lr38 := er38 ▸ r38
private def hr39 := hBase0 wordClasses a0 39 [5] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [5] [5,
    6, 7])
private theorem r39 : n5.Rep m5 [5] [5, 6, 7] hr39 := rep_base5 wordClasses a0 39 [5] [5, 6, 7]
private def lr39 : List ((ℕ × ℕ) × ℕ) := histograms.getD 29 []
private theorem er39 : hr39 = lr39 := by decide +kernel
private theorem r39l : n5.Rep m5 [5] [5, 6, 7] lr39 := er39 ▸ r39
private def hr40 := mergeH (hProd rho10 [16] (combN (indices.getD 16 [])) lr38 lr39)
private theorem r40 : n10.Rep m10 [16] [15, 16, 17, 18, 19] hr40 :=
  (LFam.rep_prod r38l r39l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr40 : List ((ℕ × ℕ) × ℕ) := histograms.getD 30 []
private theorem er40 : hr40 = lr40 := by decide +kernel
private theorem r40l : n10.Rep m10 [16] [15, 16, 17, 18, 19] lr40 := er40 ▸ r40
private def hr41 := hBase0 wordClasses a0 39 [7] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [7] [5,
    6, 7])
private theorem r41 : n5.Rep m5 [7] [5, 6, 7] hr41 := rep_base5 wordClasses a0 39 [7] [5, 6, 7]
private def lr41 : List ((ℕ × ℕ) × ℕ) := histograms.getD 31 []
private theorem er41 : hr41 = lr41 := by decide +kernel
private theorem r41l : n5.Rep m5 [7] [5, 6, 7] lr41 := er41 ▸ r41
private def hr42 := mergeH (hProd rho10 [17] (combN (indices.getD 17 [])) lr39 lr41)
private theorem r42 : n10.Rep m10 [17] [15, 16, 17, 18, 19] hr42 :=
  (LFam.rep_prod r39l r41l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr42 : List ((ℕ × ℕ) × ℕ) := histograms.getD 32 []
private theorem er42 : hr42 = lr42 := by decide +kernel
private theorem r42l : n10.Rep m10 [17] [15, 16, 17, 18, 19] lr42 := er42 ▸ r42
private def hr43 := hBase0 wordClasses a0 39 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [5, 6, 7] ++ mergeH (hBase1
    wordClasses 39 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 36, 37, 38] [5, 6, 7])
private theorem r43 : n5.Rep m5 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [5, 6, 7] hr43 := rep_base5 wordClasses a0 39
    [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
    34, 35, 36, 37, 38] [5, 6, 7]
private def lr43 : List ((ℕ × ℕ) × ℕ) := histograms.getD 33 []
private theorem er43 : hr43 = lr43 := by decide +kernel
private theorem r43l : n5.Rep m5 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [5, 6, 7] lr43 := er43 ▸ r43
private def hr44 := mergeH (hProd rho10 [20] (combN (indices.getD 18 [])) lr43 lr43)
private theorem r44 : n10.Rep m10 [20] [15, 16, 17, 18, 19] hr44 :=
  (LFam.rep_prod r43l r43l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr44 : List ((ℕ × ℕ) × ℕ) := histograms.getD 34 []
private theorem er44 : hr44 = lr44 := by decide +kernel
private theorem r44l : n10.Rep m10 [20] [15, 16, 17, 18, 19] lr44 := er44 ▸ r44
private theorem r45 : n10.Rep m10 ([16] ++ ([17] ++ [20])) [15, 16, 17, 18, 19] (lr40 ++ (lr42 ++
    lr44)) :=
  (LFam.Rep.append r40l (LFam.Rep.append r42l r44l (by decide +kernel)) (by decide +kernel))
private def hr46 := hBase0 wordClasses a0 39 [5, 7] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [5,
    7] [5, 6, 7])
private theorem r46 : n5.Rep m5 [5, 7] [5, 6, 7] hr46 := rep_base5 wordClasses a0 39 [5, 7] [5, 6,
    7]
private def lr46 : List ((ℕ × ℕ) × ℕ) := histograms.getD 35 []
private theorem er46 : hr46 = lr46 := by decide +kernel
private theorem r46l : n5.Rep m5 [5, 7] [5, 6, 7] lr46 := er46 ▸ r46
private def hr47 := mergeH (hProd rho15 [26] (combN (indices.getD 19 [])) (lr40 ++ (lr42 ++ lr44))
    lr46)
private theorem r47 : n15.Rep m15 [26] [15] hr47 :=
  (LFam.rep_prod r45 r46l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr47 : List ((ℕ × ℕ) × ℕ) := histograms.getD 36 []
private theorem er47 : hr47 = lr47 := by decide +kernel
private theorem r47l : n15.Rep m15 [26] [15] lr47 := er47 ▸ r47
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
private def hr52 := mergeH (hProd rho10 [18] (combN (indices.getD 20 [])) lr41 lr39)
private theorem r52 : n10.Rep m10 [18] [15, 16, 17, 18, 19] hr52 :=
  (LFam.rep_prod r41l r39l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr52 : List ((ℕ × ℕ) × ℕ) := histograms.getD 37 []
private theorem er52 : hr52 = lr52 := by decide +kernel
private theorem r52l : n10.Rep m10 [18] [15, 16, 17, 18, 19] lr52 := er52 ▸ r52
private def hr53 := mergeH (hProd rho10 [19] (combN (indices.getD 21 [])) lr39 lr38)
private theorem r53 : n10.Rep m10 [19] [15, 16, 17, 18, 19] hr53 :=
  (LFam.rep_prod r39l r38l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr53 : List ((ℕ × ℕ) × ℕ) := histograms.getD 38 []
private theorem er53 : hr53 = lr53 := by decide +kernel
private theorem r53l : n10.Rep m10 [19] [15, 16, 17, 18, 19] lr53 := er53 ▸ r53
private theorem r54 : n10.Rep m10 ([18] ++ ([19] ++ [20])) [15, 16, 17, 18, 19] (lr52 ++ (lr53 ++
    lr44)) :=
  (LFam.Rep.append r52l (LFam.Rep.append r53l r44l (by decide +kernel)) (by decide +kernel))
private def hr55 := hBase0 wordClasses a0 39 [5, 6] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [5,
    6] [5, 6, 7])
private theorem r55 : n5.Rep m5 [5, 6] [5, 6, 7] hr55 := rep_base5 wordClasses a0 39 [5, 6] [5, 6,
    7]
private def lr55 : List ((ℕ × ℕ) × ℕ) := histograms.getD 39 []
private theorem er55 : hr55 = lr55 := by decide +kernel
private theorem r55l : n5.Rep m5 [5, 6] [5, 6, 7] lr55 := er55 ▸ r55
private def hr56 := mergeH (hProd rho15 [27] (combN (indices.getD 22 [])) (lr52 ++ (lr53 ++ lr44))
    lr55)
private theorem r56 : n15.Rep m15 [27] [15] hr56 :=
  (LFam.rep_prod r54 r55l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr56 : List ((ℕ × ℕ) × ℕ) := histograms.getD 40 []
private theorem er56 : hr56 = lr56 := by decide +kernel
private theorem r56l : n15.Rep m15 [27] [15] lr56 := er56 ▸ r56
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
private def hr62 := hBase0 wordClasses a0 39 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
    62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7] ++ mergeH (hBase1
    wordClasses 39 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68,
    69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7])
private theorem r62 : n5.Rep m5 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65,
    66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7] hr62 := rep_base5 wordClasses a0 39
    [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
    73, 74, 75, 76, 77] [5, 6, 7]
private def lr62 : List ((ℕ × ℕ) × ℕ) := histograms.getD 41 []
private theorem er62 : hr62 = lr62 := by decide +kernel
private theorem r62l : n5.Rep m5 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7] lr62 := er62 ▸ r62
private def hr63 := mergeH (hProd rho10 [32] (combN (indices.getD 23 [])) lr62 lr62)
private theorem r63 : n10.Rep m10 [32] [15, 16, 17, 18, 19] hr63 :=
  (LFam.rep_prod r62l r62l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr63 : List ((ℕ × ℕ) × ℕ) := histograms.getD 42 []
private theorem er63 : hr63 = lr63 := by decide +kernel
private theorem r63l : n10.Rep m10 [32] [15, 16, 17, 18, 19] lr63 := er63 ▸ r63
private theorem r64 : n10.Rep m10 ([22] ++ ([23] ++ ([24] ++ ([25] ++ ([26] ++ ([27] ++ ([28] ++
    ([29] ++ ([30] ++ ([31] ++ [32])))))))))) [15, 16, 17, 18, 19] (lr1 ++ (lr4 ++ (lr5 ++ (lr8 ++
    (lr9 ++ (lr20 ++ (lr12 ++ (lr14 ++ (lr15 ++ (lr16 ++ lr63)))))))))) :=
  (LFam.Rep.append r1l (LFam.Rep.append r4l (LFam.Rep.append r5l (LFam.Rep.append r8l
      (LFam.Rep.append r9l (LFam.Rep.append r20l (LFam.Rep.append r12l (LFam.Rep.append r14l
      (LFam.Rep.append r15l (LFam.Rep.append r16l r63l (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private def hr65 := hBase0 wordClasses a0 39 [39, 40, 41, 42, 43, 44, 45, 46] [5, 6, 7] ++ mergeH
    (hBase1 wordClasses 39 [39, 40, 41, 42, 43, 44, 45, 46] [5, 6, 7])
private theorem r65 : n5.Rep m5 [39, 40, 41, 42, 43, 44, 45, 46] [5, 6, 7] hr65 := rep_base5
    wordClasses a0 39 [39, 40, 41, 42, 43, 44, 45, 46] [5, 6, 7]
private def lr65 : List ((ℕ × ℕ) × ℕ) := histograms.getD 43 []
private theorem er65 : hr65 = lr65 := by decide +kernel
private theorem r65l : n5.Rep m5 [39, 40, 41, 42, 43, 44, 45, 46] [5, 6, 7] lr65 := er65 ▸ r65
private def hr66 := mergeH (hProd rho15 [34, 35, 36, 37, 38, 40, 41] (combN (indices.getD 24 []))
    (lr1 ++ (lr4 ++ (lr5 ++ (lr8 ++ (lr9 ++ (lr20 ++ (lr12 ++ (lr14 ++ (lr15 ++ (lr16 ++
    lr63)))))))))) lr65)
private theorem r66 : n15.Rep m15 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21] hr66 :=
  (LFam.rep_prod r64 r65l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr66 : List ((ℕ × ℕ) × ℕ) := histograms.getD 44 []
private theorem er66 : hr66 = lr66 := by decide +kernel
private theorem r66l : n15.Rep m15 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21] lr66 :=
    er66 ▸ r66
private theorem r67 : n15s0.Rep m15s0 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21] lr66
    :=
  LFam.rep_split1 r66l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r68 : n15s1.Rep m15s1 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21] lr66
    :=
  LFam.rep_split1 r67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r69 : n15s2.Rep m15s2 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21] lr66
    :=
  LFam.rep_split1 r68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r70 : n15s3.Rep m15s3 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21] lr66
    :=
  LFam.rep_split1 r69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r71 : n15s4.Rep m15s4 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21] lr66
    :=
  LFam.rep_split1 r70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r72 : n15s5.Rep m15s5 [34, 35, 36, 37, 38, 40, 41] [15, 16, 17, 18, 19, 20, 21] lr66
    :=
  LFam.rep_split1 r71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def hr73 := hBase0 wordClasses a0 39 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7, 8, 9, 10, 11,
    12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
    36, 37, 38] ++ mergeH (hBase1 wordClasses 39 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7, 8, 9, 10,
    11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    35, 36, 37, 38])
private theorem r73 : n5.Rep m5 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr73
    := rep_base5 wordClasses a0 39 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr73 : List ((ℕ × ℕ) × ℕ) := histograms.getD 45 []
private theorem er73 : hr73 = lr73 := by decide +kernel
private theorem r73l : n5.Rep m5 [39, 40, 41, 42, 43, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
    lr73 := er73 ▸ r73
private def hr74 := mergeH (hProd rho10 [22] (combN (indices.getD 25 [])) lr73 lr73)
private theorem r74 : n10.Rep m10 [22] [15, 16, 17, 18, 19, 20, 21] hr74 :=
  (LFam.rep_prod r73l r73l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr74 : List ((ℕ × ℕ) × ℕ) := histograms.getD 46 []
private theorem er74 : hr74 = lr74 := by decide +kernel
private theorem r74l : n10.Rep m10 [22] [15, 16, 17, 18, 19, 20, 21] lr74 := er74 ▸ r74
private def hr75 := hBase0 wordClasses a0 39 [40, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++
    mergeH (hBase1 wordClasses 39 [40, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38])
private theorem r75 : n5.Rep m5 [40, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr75 := rep_base5
    wordClasses a0 39 [40, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr75 : List ((ℕ × ℕ) × ℕ) := histograms.getD 47 []
private theorem er75 : hr75 = lr75 := by decide +kernel
private theorem r75l : n5.Rep m5 [40, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr75 := er75 ▸ r75
private def hr76 := hBase0 wordClasses a0 39 [41, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++
    mergeH (hBase1 wordClasses 39 [41, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38])
private theorem r76 : n5.Rep m5 [41, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr76 := rep_base5
    wordClasses a0 39 [41, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr76 : List ((ℕ × ℕ) × ℕ) := histograms.getD 48 []
private theorem er76 : hr76 = lr76 := by decide +kernel
private theorem r76l : n5.Rep m5 [41, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr76 := er76 ▸ r76
private def hr77 := mergeH (hProd rho10 [23] (combN (indices.getD 26 [])) lr75 lr76)
private theorem r77 : n10.Rep m10 [23] [15, 16, 17, 18, 19, 20, 21] hr77 :=
  (LFam.rep_prod r75l r76l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr77 : List ((ℕ × ℕ) × ℕ) := histograms.getD 49 []
private theorem er77 : hr77 = lr77 := by decide +kernel
private theorem r77l : n10.Rep m10 [23] [15, 16, 17, 18, 19, 20, 21] lr77 := er77 ▸ r77
private def hr78 := mergeH (hProd rho10 [24] (combN (indices.getD 27 [])) lr76 lr75)
private theorem r78 : n10.Rep m10 [24] [15, 16, 17, 18, 19, 20, 21] hr78 :=
  (LFam.rep_prod r76l r75l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr78 : List ((ℕ × ℕ) × ℕ) := histograms.getD 50 []
private theorem er78 : hr78 = lr78 := by decide +kernel
private theorem r78l : n10.Rep m10 [24] [15, 16, 17, 18, 19, 20, 21] lr78 := er78 ▸ r78
private def hr79 := hBase0 wordClasses a0 39 [42, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++
    mergeH (hBase1 wordClasses 39 [42, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38])
private theorem r79 : n5.Rep m5 [42, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr79 := rep_base5
    wordClasses a0 39 [42, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr79 : List ((ℕ × ℕ) × ℕ) := histograms.getD 51 []
private theorem er79 : hr79 = lr79 := by decide +kernel
private theorem r79l : n5.Rep m5 [42, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr79 := er79 ▸ r79
private def hr80 := hBase0 wordClasses a0 39 [43, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++
    mergeH (hBase1 wordClasses 39 [43, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38])
private theorem r80 : n5.Rep m5 [43, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr80 := rep_base5
    wordClasses a0 39 [43, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr80 : List ((ℕ × ℕ) × ℕ) := histograms.getD 52 []
private theorem er80 : hr80 = lr80 := by decide +kernel
private theorem r80l : n5.Rep m5 [43, 44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr80 := er80 ▸ r80
private def hr81 := mergeH (hProd rho10 [25] (combN (indices.getD 28 [])) lr79 lr80)
private theorem r81 : n10.Rep m10 [25] [15, 16, 17, 18, 19, 20, 21] hr81 :=
  (LFam.rep_prod r79l r80l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr81 : List ((ℕ × ℕ) × ℕ) := histograms.getD 53 []
private theorem er81 : hr81 = lr81 := by decide +kernel
private theorem r81l : n10.Rep m10 [25] [15, 16, 17, 18, 19, 20, 21] lr81 := er81 ▸ r81
private def hr82 := mergeH (hProd rho10 [26] (combN (indices.getD 29 [])) lr80 lr79)
private theorem r82 : n10.Rep m10 [26] [15, 16, 17, 18, 19, 20, 21] hr82 :=
  (LFam.rep_prod r80l r79l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr82 : List ((ℕ × ℕ) × ℕ) := histograms.getD 54 []
private theorem er82 : hr82 = lr82 := by decide +kernel
private theorem r82l : n10.Rep m10 [26] [15, 16, 17, 18, 19, 20, 21] lr82 := er82 ▸ r82
private def hr83 := hBase0 wordClasses a0 39 [44, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++
    mergeH (hBase1 wordClasses 39 [44, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38])
private theorem r83 : n5.Rep m5 [44, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr83 := rep_base5
    wordClasses a0 39 [44, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr83 : List ((ℕ × ℕ) × ℕ) := histograms.getD 55 []
private theorem er83 : hr83 = lr83 := by decide +kernel
private theorem r83l : n5.Rep m5 [44, 45, 46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr83 := er83 ▸
    r83
private def hr84 := mergeH (hProd rho10 [27] (combN (indices.getD 30 [])) lr83 lr83)
private theorem r84 : n10.Rep m10 [27] [15, 16, 17, 18, 19, 20, 21] hr84 :=
  (LFam.rep_prod r83l r83l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr84 : List ((ℕ × ℕ) × ℕ) := histograms.getD 56 []
private theorem er84 : hr84 = lr84 := by decide +kernel
private theorem r84l : n10.Rep m10 [27] [15, 16, 17, 18, 19, 20, 21] lr84 := er84 ▸ r84
private def hr85 := hBase0 wordClasses a0 39 [45] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++ mergeH
    (hBase1 wordClasses 39 [45] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38])
private theorem r85 : n5.Rep m5 [45] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr85 := rep_base5
    wordClasses a0 39 [45] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr85 : List ((ℕ × ℕ) × ℕ) := histograms.getD 57 []
private theorem er85 : hr85 = lr85 := by decide +kernel
private theorem r85l : n5.Rep m5 [45] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr85 := er85 ▸ r85
private def hr86 := hBase0 wordClasses a0 39 [44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++ mergeH
    (hBase1 wordClasses 39 [44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38])
private theorem r86 : n5.Rep m5 [44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr86 := rep_base5
    wordClasses a0 39 [44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr86 : List ((ℕ × ℕ) × ℕ) := histograms.getD 58 []
private theorem er86 : hr86 = lr86 := by decide +kernel
private theorem r86l : n5.Rep m5 [44] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr86 := er86 ▸ r86
private def hr87 := mergeH (hProd rho10 [28] (combN (indices.getD 31 [])) lr85 lr86)
private theorem r87 : n10.Rep m10 [28] [15, 16, 17, 18, 19, 20, 21] hr87 :=
  (LFam.rep_prod r85l r86l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr87 : List ((ℕ × ℕ) × ℕ) := histograms.getD 59 []
private theorem er87 : hr87 = lr87 := by decide +kernel
private theorem r87l : n10.Rep m10 [28] [15, 16, 17, 18, 19, 20, 21] lr87 := er87 ▸ r87
private def hr88 := hBase0 wordClasses a0 39 [46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++ mergeH
    (hBase1 wordClasses 39 [46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38])
private theorem r88 : n5.Rep m5 [46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr88 := rep_base5
    wordClasses a0 39 [46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr88 : List ((ℕ × ℕ) × ℕ) := histograms.getD 60 []
private theorem er88 : hr88 = lr88 := by decide +kernel
private theorem r88l : n5.Rep m5 [46] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr88 := er88 ▸ r88
private def hr89 := mergeH (hProd rho10 [29] (combN (indices.getD 32 [])) lr86 lr88)
private theorem r89 : n10.Rep m10 [29] [15, 16, 17, 18, 19, 20, 21] hr89 :=
  (LFam.rep_prod r86l r88l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr89 : List ((ℕ × ℕ) × ℕ) := histograms.getD 61 []
private theorem er89 : hr89 = lr89 := by decide +kernel
private theorem r89l : n10.Rep m10 [29] [15, 16, 17, 18, 19, 20, 21] lr89 := er89 ▸ r89
private def hr90 := mergeH (hProd rho10 [30] (combN (indices.getD 33 [])) lr88 lr86)
private theorem r90 : n10.Rep m10 [30] [15, 16, 17, 18, 19, 20, 21] hr90 :=
  (LFam.rep_prod r88l r86l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr90 : List ((ℕ × ℕ) × ℕ) := histograms.getD 62 []
private theorem er90 : hr90 = lr90 := by decide +kernel
private theorem r90l : n10.Rep m10 [30] [15, 16, 17, 18, 19, 20, 21] lr90 := er90 ▸ r90
private def hr91 := mergeH (hProd rho10 [31] (combN (indices.getD 34 [])) lr86 lr85)
private theorem r91 : n10.Rep m10 [31] [15, 16, 17, 18, 19, 20, 21] hr91 :=
  (LFam.rep_prod r86l r85l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr91 : List ((ℕ × ℕ) × ℕ) := histograms.getD 63 []
private theorem er91 : hr91 = lr91 := by decide +kernel
private theorem r91l : n10.Rep m10 [31] [15, 16, 17, 18, 19, 20, 21] lr91 := er91 ▸ r91
private def hr92 := hBase0 wordClasses a0 39 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
    62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13,
    14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
    38] ++ mergeH (hBase1 wordClasses 39 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62,
    63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38])
private theorem r92 : n5.Rep m5 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65,
    66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr92 :=
    rep_base5 wordClasses a0 39 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65,
    66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr92 : List ((ℕ × ℕ) × ℕ) := histograms.getD 64 []
private theorem er92 : hr92 = lr92 := by decide +kernel
private theorem r92l : n5.Rep m5 [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr92 :=
    er92 ▸ r92
private def hr93 := mergeH (hProd rho10 [32] (combN (indices.getD 35 [])) lr92 lr92)
private theorem r93 : n10.Rep m10 [32] [15, 16, 17, 18, 19, 20, 21] hr93 :=
  (LFam.rep_prod r92l r92l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr93 : List ((ℕ × ℕ) × ℕ) := histograms.getD 65 []
private theorem er93 : hr93 = lr93 := by decide +kernel
private theorem r93l : n10.Rep m10 [32] [15, 16, 17, 18, 19, 20, 21] lr93 := er93 ▸ r93
private theorem r94 : n10.Rep m10 ([22] ++ ([23] ++ ([24] ++ ([25] ++ ([26] ++ ([27] ++ ([28] ++
    ([29] ++ ([30] ++ ([31] ++ [32])))))))))) [15, 16, 17, 18, 19, 20, 21] (lr74 ++ (lr77 ++
    (lr78 ++ (lr81 ++ (lr82 ++ (lr84 ++ (lr87 ++ (lr89 ++ (lr90 ++ (lr91 ++ lr93)))))))))) :=
  (LFam.Rep.append r74l (LFam.Rep.append r77l (LFam.Rep.append r78l (LFam.Rep.append r81l
      (LFam.Rep.append r82l (LFam.Rep.append r84l (LFam.Rep.append r87l (LFam.Rep.append r89l
      (LFam.Rep.append r90l (LFam.Rep.append r91l r93l (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private def hr95 := mergeH (hProd rho15 [34, 35, 36, 37, 38, 40, 41] (combN (indices.getD 36 []))
    (lr74 ++ (lr77 ++ (lr78 ++ (lr81 ++ (lr82 ++ (lr84 ++ (lr87 ++ (lr89 ++ (lr90 ++ (lr91 ++
    lr93)))))))))) lr65)
private theorem r95 : n15.Rep m15 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] hr95 :=
  (LFam.rep_prod r94 r65l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr95 : List ((ℕ × ℕ) × ℕ) := histograms.getD 66 []
private theorem er95 : hr95 = lr95 := by decide +kernel
private theorem r95l : n15.Rep m15 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] lr95 := er95 ▸ r95
private theorem r96 : n15s0.Rep m15s0 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] lr95 :=
  LFam.rep_split1 r95l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r97 : n15s1.Rep m15s1 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] lr95 :=
  LFam.rep_split1 r96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r98 : n15s2.Rep m15s2 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] lr95 :=
  LFam.rep_split1 r97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r99 : n15s3.Rep m15s3 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] lr95 :=
  LFam.rep_split1 r98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r100 : n15s4.Rep m15s4 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] lr95 :=
  LFam.rep_split1 r99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r101 : n15s5.Rep m15s5 [34, 35, 36, 37, 38, 40, 41] [28, 29, 30] lr95 :=
  LFam.rep_split1 r100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def hr102 := mergeH (hProd rho30 [19] (combN (indices.getD 37 [])) lr66 lr95)
private theorem r102 : n30.Rep m30 [19] [13] hr102 :=
  (LFam.rep_prod r72 r101 (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr102 : List ((ℕ × ℕ) × ℕ) := histograms.getD 67 []
private theorem er102 : hr102 = lr102 := by decide +kernel
private theorem r102l : n30.Rep m30 [19] [13] lr102 := er102 ▸ r102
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
private def hr103 := hBase0 wordClasses a0 39 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 64, 68, 74, 75] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [47, 48, 49, 50, 51, 52, 53, 54,
    55, 56, 57, 58, 59, 60, 64, 68, 74, 75] [5, 6, 7])
private theorem r103 : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    74, 75] [5, 6, 7] hr103 := rep_base5 wordClasses a0 39 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
    57, 58, 59, 60, 64, 68, 74, 75] [5, 6, 7]
private def lr103 : List ((ℕ × ℕ) × ℕ) := histograms.getD 68 []
private theorem er103 : hr103 = lr103 := by decide +kernel
private theorem r103l : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    74, 75] [5, 6, 7] lr103 := er103 ▸ r103
private def hr104 := hBase0 wordClasses a0 39 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 64, 68, 76, 77] [5, 6, 7] ++ mergeH (hBase1 wordClasses 39 [47, 48, 49, 50, 51, 52, 53, 54,
    55, 56, 57, 58, 59, 60, 64, 68, 76, 77] [5, 6, 7])
private theorem r104 : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    76, 77] [5, 6, 7] hr104 := rep_base5 wordClasses a0 39 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
    57, 58, 59, 60, 64, 68, 76, 77] [5, 6, 7]
private def lr104 : List ((ℕ × ℕ) × ℕ) := histograms.getD 69 []
private theorem er104 : hr104 = lr104 := by decide +kernel
private theorem r104l : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    76, 77] [5, 6, 7] lr104 := er104 ▸ r104
private def hr105 := mergeH (hProd rho10 [33] (combN (indices.getD 38 [])) lr103 lr104)
private theorem r105 : n10.Rep m10 [33] [15, 16, 17, 18, 19] hr105 :=
  (LFam.rep_prod r103l r104l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr105 : List ((ℕ × ℕ) × ℕ) := histograms.getD 70 []
private theorem er105 : hr105 = lr105 := by decide +kernel
private theorem r105l : n10.Rep m10 [33] [15, 16, 17, 18, 19] lr105 := er105 ▸ r105
private theorem r106 : n10.Rep m10 ([23] ++ ([27] ++ [33])) [15, 16, 17, 18, 19] (lr4 ++ (lr20 ++
    lr105)) :=
  (LFam.Rep.append r4l (LFam.Rep.append r20l r105l (by decide +kernel)) (by decide +kernel))
private def hr107 := hBase0 wordClasses a0 39 [41, 44, 45, 46] [5, 6, 7] ++ mergeH (hBase1
    wordClasses 39 [41, 44, 45, 46] [5, 6, 7])
private theorem r107 : n5.Rep m5 [41, 44, 45, 46] [5, 6, 7] hr107 := rep_base5 wordClasses a0 39
    [41, 44, 45, 46] [5, 6, 7]
private def lr107 : List ((ℕ × ℕ) × ℕ) := histograms.getD 71 []
private theorem er107 : hr107 = lr107 := by decide +kernel
private theorem r107l : n5.Rep m5 [41, 44, 45, 46] [5, 6, 7] lr107 := er107 ▸ r107
private def hr108 := mergeH (hProd rho15 [35, 39] (combN (indices.getD 39 [])) (lr4 ++ (lr20 ++
    lr105)) lr107)
private theorem r108 : n15.Rep m15 [35, 39] [15, 16, 17, 18, 19, 20, 21] hr108 :=
  (LFam.rep_prod r106 r107l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr108 : List ((ℕ × ℕ) × ℕ) := histograms.getD 72 []
private theorem er108 : hr108 = lr108 := by decide +kernel
private theorem r108l : n15.Rep m15 [35, 39] [15, 16, 17, 18, 19, 20, 21] lr108 := er108 ▸ r108
private theorem r109 : n15s0.Rep m15s0 [35, 39] [15, 16, 17, 18, 19, 20, 21] lr108 :=
  LFam.rep_split1 r108l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r110 : n15s1.Rep m15s1 [35, 39] [15, 16, 17, 18, 19, 20, 21] lr108 :=
  LFam.rep_split1 r109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r111 : n15s2.Rep m15s2 [35, 39] [15, 16, 17, 18, 19, 20, 21] lr108 :=
  LFam.rep_split1 r110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r112 : n15s3.Rep m15s3 [35, 39] [15, 16, 17, 18, 19, 20, 21] lr108 :=
  LFam.rep_split1 r111 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r113 : n15s4.Rep m15s4 [35, 39] [15, 16, 17, 18, 19, 20, 21] lr108 :=
  LFam.rep_split1 r112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r114 : n15s5.Rep m15s5 [35, 39] [15, 16, 17, 18, 19, 20, 21] lr108 :=
  LFam.rep_split1 r113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def hr115 := hBase0 wordClasses a0 39 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 64, 68, 74, 75] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++ mergeH (hBase1 wordClasses 39 [47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68, 74, 75] [5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
    37, 38])
private theorem r115 : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    74, 75] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr115 := rep_base5 wordClasses a0 39 [47, 48, 49,
    50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68, 74, 75] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr115 : List ((ℕ × ℕ) × ℕ) := histograms.getD 73 []
private theorem er115 : hr115 = lr115 := by decide +kernel
private theorem r115l : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    74, 75] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr115 := er115 ▸ r115
private def hr116 := hBase0 wordClasses a0 39 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 64, 68, 76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] ++ mergeH (hBase1 wordClasses 39 [47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68, 76, 77] [5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
    37, 38])
private theorem r116 : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] hr116 := rep_base5 wordClasses a0 39 [47, 48, 49,
    50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68, 76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
private def lr116 : List ((ℕ × ℕ) × ℕ) := histograms.getD 74 []
private theorem er116 : hr116 = lr116 := by decide +kernel
private theorem r116l : n5.Rep m5 [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 68,
    76, 77] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] lr116 := er116 ▸ r116
private def hr117 := mergeH (hProd rho10 [33] (combN (indices.getD 40 [])) lr115 lr116)
private theorem r117 : n10.Rep m10 [33] [15, 16, 17, 18, 19, 20, 21] hr117 :=
  (LFam.rep_prod r115l r116l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr117 : List ((ℕ × ℕ) × ℕ) := histograms.getD 75 []
private theorem er117 : hr117 = lr117 := by decide +kernel
private theorem r117l : n10.Rep m10 [33] [15, 16, 17, 18, 19, 20, 21] lr117 := er117 ▸ r117
private theorem r118 : n10.Rep m10 ([24] ++ ([27] ++ [33])) [15, 16, 17, 18, 19, 20, 21] (lr78 ++
    (lr84 ++ lr117)) :=
  (LFam.Rep.append r78l (LFam.Rep.append r84l r117l (by decide +kernel)) (by decide +kernel))
private def hr119 := hBase0 wordClasses a0 39 [40, 44, 45, 46] [5, 6, 7] ++ mergeH (hBase1
    wordClasses 39 [40, 44, 45, 46] [5, 6, 7])
private theorem r119 : n5.Rep m5 [40, 44, 45, 46] [5, 6, 7] hr119 := rep_base5 wordClasses a0 39
    [40, 44, 45, 46] [5, 6, 7]
private def lr119 : List ((ℕ × ℕ) × ℕ) := histograms.getD 76 []
private theorem er119 : hr119 = lr119 := by decide +kernel
private theorem r119l : n5.Rep m5 [40, 44, 45, 46] [5, 6, 7] lr119 := er119 ▸ r119
private def hr120 := mergeH (hProd rho15 [36, 39] (combN (indices.getD 41 [])) (lr78 ++ (lr84 ++
    lr117)) lr119)
private theorem r120 : n15.Rep m15 [36, 39] [28, 29, 30] hr120 :=
  (LFam.rep_prod r118 r119l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr120 : List ((ℕ × ℕ) × ℕ) := histograms.getD 77 []
private theorem er120 : hr120 = lr120 := by decide +kernel
private theorem r120l : n15.Rep m15 [36, 39] [28, 29, 30] lr120 := er120 ▸ r120
private theorem r121 : n15s0.Rep m15s0 [36, 39] [28, 29, 30] lr120 :=
  LFam.rep_split1 r120l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r122 : n15s1.Rep m15s1 [36, 39] [28, 29, 30] lr120 :=
  LFam.rep_split1 r121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r123 : n15s2.Rep m15s2 [36, 39] [28, 29, 30] lr120 :=
  LFam.rep_split1 r122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r124 : n15s3.Rep m15s3 [36, 39] [28, 29, 30] lr120 :=
  LFam.rep_split1 r123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r125 : n15s4.Rep m15s4 [36, 39] [28, 29, 30] lr120 :=
  LFam.rep_split1 r124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r126 : n15s5.Rep m15s5 [36, 39] [28, 29, 30] lr120 :=
  LFam.rep_split1 r125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def hr127 := mergeH (hProd rho30 [20] (combN (indices.getD 42 [])) lr108 lr120)
private theorem r127 : n30.Rep m30 [20] [13] hr127 :=
  (LFam.rep_prod r114 r126 (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr127 : List ((ℕ × ℕ) × ℕ) := histograms.getD 78 []
private theorem er127 : hr127 = lr127 := by decide +kernel
private theorem r127l : n30.Rep m30 [20] [13] lr127 := er127 ▸ r127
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
private def hr130 := mergeH (hProd rho15 [36, 39] (combN (indices.getD 43 [])) (lr5 ++ (lr20 ++
    lr105)) lr119)
private theorem r130 : n15.Rep m15 [36, 39] [15, 16, 17, 18, 19, 20, 21] hr130 :=
  (LFam.rep_prod r129 r119l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr130 : List ((ℕ × ℕ) × ℕ) := histograms.getD 79 []
private theorem er130 : hr130 = lr130 := by decide +kernel
private theorem r130l : n15.Rep m15 [36, 39] [15, 16, 17, 18, 19, 20, 21] lr130 := er130 ▸ r130
private theorem r131 : n15s0.Rep m15s0 [36, 39] [15, 16, 17, 18, 19, 20, 21] lr130 :=
  LFam.rep_split1 r130l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r132 : n15s1.Rep m15s1 [36, 39] [15, 16, 17, 18, 19, 20, 21] lr130 :=
  LFam.rep_split1 r131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r133 : n15s2.Rep m15s2 [36, 39] [15, 16, 17, 18, 19, 20, 21] lr130 :=
  LFam.rep_split1 r132 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r134 : n15s3.Rep m15s3 [36, 39] [15, 16, 17, 18, 19, 20, 21] lr130 :=
  LFam.rep_split1 r133 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r135 : n15s4.Rep m15s4 [36, 39] [15, 16, 17, 18, 19, 20, 21] lr130 :=
  LFam.rep_split1 r134 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r136 : n15s5.Rep m15s5 [36, 39] [15, 16, 17, 18, 19, 20, 21] lr130 :=
  LFam.rep_split1 r135 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r137 : n10.Rep m10 ([23] ++ ([27] ++ [33])) [15, 16, 17, 18, 19, 20, 21] (lr77 ++
    (lr84 ++ lr117)) :=
  (LFam.Rep.append r77l (LFam.Rep.append r84l r117l (by decide +kernel)) (by decide +kernel))
private def hr138 := mergeH (hProd rho15 [35, 39] (combN (indices.getD 44 [])) (lr77 ++ (lr84 ++
    lr117)) lr107)
private theorem r138 : n15.Rep m15 [35, 39] [28, 29, 30] hr138 :=
  (LFam.rep_prod r137 r107l (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr138 : List ((ℕ × ℕ) × ℕ) := histograms.getD 80 []
private theorem er138 : hr138 = lr138 := by decide +kernel
private theorem r138l : n15.Rep m15 [35, 39] [28, 29, 30] lr138 := er138 ▸ r138
private theorem r139 : n15s0.Rep m15s0 [35, 39] [28, 29, 30] lr138 :=
  LFam.rep_split1 r138l (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r140 : n15s1.Rep m15s1 [35, 39] [28, 29, 30] lr138 :=
  LFam.rep_split1 r139 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r141 : n15s2.Rep m15s2 [35, 39] [28, 29, 30] lr138 :=
  LFam.rep_split1 r140 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r142 : n15s3.Rep m15s3 [35, 39] [28, 29, 30] lr138 :=
  LFam.rep_split1 r141 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r143 : n15s4.Rep m15s4 [35, 39] [28, 29, 30] lr138 :=
  LFam.rep_split1 r142 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private theorem r144 : n15s5.Rep m15s5 [35, 39] [28, 29, 30] lr138 :=
  LFam.rep_split1 r143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
private def hr145 := mergeH (hProd rho30 [21] (combN (indices.getD 45 [])) lr130 lr138)
private theorem r145 : n30.Rep m30 [21] [13] hr145 :=
  (LFam.rep_prod r136 r144 (by decide +kernel) (by decide +kernel) (by decide +kernel)).merge
private def lr145 : List ((ℕ × ℕ) × ℕ) := histograms.getD 81 []
private theorem er145 : hr145 = lr145 := by decide +kernel
private theorem r145l : n30.Rep m30 [21] [13] lr145 := er145 ▸ r145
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
