/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.CycleCode

/-!
# Labelled families of words for Tandon's dimension-500 code

A labelled family is a finite family of words of a fixed length over $\mathbb{Z}/7\mathbb{Z}$, each
item carrying a natural-number label. It is separated for an adjacency on labels when distinct
items whose labels are not adjacent have words that are not close. Families are multiplied along
rules, lists of triples saying which pair of labels gives which new label; a Boolean test of the
rule (`admOK`) gives separation of the product, `cntOK` its counts per label, and membership
certificates with histograms of their bits count the items far from a given label, as needed to
split a label. The base family is built from classes of five-letter words and their images under
the symmetry `T5` of the fifth strong power of the seven-cycle.

These are the tools of `MathlibExt.Combinatorics.Coding.CycleShannonBoundsTandon2026Construction`.

Source: Tandon, arXiv:2608.30273, Section 3 and Section 4.2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted.Tandon2026

open MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- Two words are close when every coordinate difference is $-1$, $0$ or $1$. -/
def Close {n : ℕ} (a b : Fin n → ZMod 7) : Prop :=
  ∀ i, a i - b i = -1 ∨ a i - b i = 0 ∨ a i - b i = 1

private theorem Close.rfl {n : ℕ} {a : Fin n → ZMod 7} : Close a a := by
  intro i
  simp

private theorem Close.symm {n : ℕ} {a b : Fin n → ZMod 7} (h : Close a b) : Close b a := by
  intro i
  have e : b i - a i = -(a i - b i) := by ring
  rcases h i with h | h | h <;> rw [e, h] <;> simp

private theorem Close.halves {m n : ℕ} {a a' : Fin m → ZMod 7} {b b' : Fin n → ZMod 7}
    (h : Close (Fin.append a b) (Fin.append a' b')) : Close a a' ∧ Close b b' := by
  constructor
  · intro i
    have := h (Fin.castAdd n i)
    rwa [Fin.append_left, Fin.append_left] at this
  · intro i
    have := h (Fin.natAdd m i)
    rwa [Fin.append_right, Fin.append_right] at this

/-- A labelled family of words of length `n`. -/
structure LFam (n : ℕ) where
  ι : Type
  [fin : Fintype ι]
  lab : ι → ℕ
  word : ι → Fin n → ZMod 7

attribute [instance] LFam.fin

/-- Distinct items whose labels are not adjacent under `a` have words that are not close. -/
def LFam.Sep {n : ℕ} (F : LFam n) (a : ℕ → ℕ → Bool) : Prop :=
  ∀ i j, i ≠ j → a (F.lab i) (F.lab j) = false → ¬ Close (F.word i) (F.word j)

/-- A rule lists triples: a left label, a right label and the label of their product items. -/
abbrev Rule := List (ℕ × ℕ × ℕ)

/-- The product of two labelled families along a rule. -/
def LFam.prod {m n : ℕ} (F : LFam m) (G : LFam n) (ρ : Rule) : LFam (m + n) where
  ι := {x : F.ι × G.ι × Fin ρ.length // F.lab x.1 = ρ[x.2.2].1 ∧ G.lab x.2.1 = ρ[x.2.2].2.1}
  lab x := ρ[x.1.2.2].2.2
  word x := Fin.append (F.word x.1.1) (G.word x.1.2.1)

/-- The admissibility test for one pair of rule entries. -/
def admPair (a b c : ℕ → ℕ → Bool) (e e' : (ℕ × ℕ × ℕ) × ℕ) : Bool :=
  c e.1.2.2 e'.1.2.2 ||
    (if e.2 = e'.2 then !a e.1.1 e.1.1 && !b e.1.2.1 e.1.2.1
     else (decide (e.1.1 ≠ e'.1.1) && !a e.1.1 e'.1.1) ||
       (decide (e.1.2.1 ≠ e'.1.2.1) && !b e.1.2.1 e'.1.2.1))

/-- The admissibility test of a rule. -/
def admOK (a b c : ℕ → ℕ → Bool) (ρ : Rule) : Bool :=
  ρ.zipIdx.all fun e => ρ.zipIdx.all fun e' => admPair a b c e e'

private theorem mem_zipIdx_fin' {α : Type} (l : List α) (k : Fin l.length) :
    (l[k], k.val) ∈ l.zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?]
  simp

/-- A product along a rule that passes the admissibility test keeps separation. -/
theorem LFam.sep_prod {m n : ℕ} {F : LFam m} {G : LFam n} {a b c : ℕ → ℕ → Bool} {ρ : Rule}
    (hF : F.Sep a) (hG : G.Sep b) (h : admOK a b c ρ = true) : (F.prod G ρ).Sep c := by
  rintro ⟨⟨i, j, k⟩, hi, hj⟩ ⟨⟨i', j', k'⟩, hi', hj'⟩ hne hc hcl
  obtain ⟨h1, h2⟩ := Close.halves hcl
  have hp := List.all_eq_true.mp (List.all_eq_true.mp h _ (mem_zipIdx_fin' ρ k)) _
    (mem_zipIdx_fin' ρ k')
  simp only [LFam.prod] at hc hi hj hi' hj'
  simp only [admPair, hc, Bool.false_or] at hp
  by_cases hkk : k.val = k'.val
  · have hkk' : k = k' := Fin.ext hkk
    subst hkk'
    simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_cases hii : i = i'
    · subst hii
      have hjj : j ≠ j' := fun e => hne (by subst e; rfl)
      exact hG j j' hjj (by rw [hj, hj']; exact hp.2) h2
    · exact hF i i' hii (by rw [hi, hi']; exact hp.1) h1
  · simp only [hkk, ite_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨hne1, ha⟩ | ⟨hne2, hb⟩
    · exact hF i i' (fun e => hne1 (by rw [← hi, ← hi', e])) (by rw [hi, hi']; exact ha) h1
    · exact hG j j' (fun e => hne2 (by rw [← hj, ← hj', e])) (by rw [hj, hj']; exact hb) h2

/-- The number of items with a given label. -/
def LFam.count {n : ℕ} (F : LFam n) (l : ℕ) : ℕ := ∑ i, if F.lab i = l then 1 else 0

private theorem sum_subtype_ite {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    [inst : Fintype {x // p x}] (f : α → ℕ) :
    ∑ x : {x // p x}, f x = ∑ x, if p x then f x else 0 := by
  rw [show inst = Subtype.fintype p from Subsingleton.elim _ _, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (by simp) f).symm

private theorem LFam.count_prod {m n : ℕ} (F : LFam m) (G : LFam n) (ρ : Rule) (r : ℕ) :
    (F.prod G ρ).count r =
      ∑ k : Fin ρ.length, if ρ[k].2.2 = r then F.count ρ[k].1 * G.count ρ[k].2.1 else 0 := by
  classical
  have e := sum_subtype_ite (fun x : F.ι × G.ι × Fin ρ.length =>
      F.lab x.1 = ρ[x.2.2].1 ∧ G.lab x.2.1 = ρ[x.2.2].2.1)
    (inst := (F.prod G ρ).fin) (fun x => if ρ[x.2.2].2.2 = r then 1 else 0)
  refine e.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold LFam.count
  by_cases hr : ρ[k].2.2 = r
  · rw [ite_eq_left hr, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left hr]
    simp only [Fin.getElem_fin]
    by_cases h1 : F.lab i = ρ[k.val].1 <;> by_cases h2 : G.lab j = ρ[k.val].2.1 <;> simp [h1, h2]
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right hr]
    simp

/-! ### Evaluating counts -/

/-- The count of label `r` in a product, from count lists of the factors. -/
def ruleCnt (ρ : Rule) (cF cG : List ℕ) (r : ℕ) : ℕ :=
  (ρ.map fun e => if e.2.2 = r then cF.getD e.1 0 * cG.getD e.2.1 0 else 0).sum

/-- Checks that `cH` lists the counts of a product with factors counted by `cF` and `cG`. -/
def cntOK (ρ : Rule) (cF cG cH : List ℕ) : Bool :=
  (List.range cH.length).all (fun r => ruleCnt ρ cF cG r == cH.getD r 0) &&
    ρ.all fun e => decide (e.2.2 < cH.length)

private theorem sum_fin_getElem {α : Type} (l : List α) (f : α → ℕ) :
    ∑ k : Fin l.length, f l[k] = (l.map f).sum := by
  rw [Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem <;> simp

/-- Count lists of a product follow from those of its factors when `cntOK` holds. -/
theorem LFam.count_prod_eq {m n : ℕ} {F : LFam m} {G : LFam n} {ρ : Rule}
    {cF cG cH : List ℕ}
    (hF : ∀ l, F.count l = cF.getD l 0) (hG : ∀ l, G.count l = cG.getD l 0)
    (h : cntOK ρ cF cG cH = true) : ∀ r, (F.prod G ρ).count r = cH.getD r 0 := by
  intro r
  rw [LFam.count_prod]
  have e : ∀ k : Fin ρ.length, (if ρ[k].2.2 = r then F.count ρ[k].1 * G.count ρ[k].2.1 else 0) =
      (fun e : ℕ × ℕ × ℕ => if e.2.2 = r then cF.getD e.1 0 * cG.getD e.2.1 0 else 0) ρ[k] := by
    intro k
    simp only [hF, hG]
  rw [Finset.sum_congr rfl fun k _ => e k]
  refine (sum_fin_getElem ρ (fun e : ℕ × ℕ × ℕ =>
    if e.2.2 = r then cF.getD e.1 0 * cG.getD e.2.1 0 else 0)).trans ?_
  simp only [cntOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  by_cases hr : r < cH.length
  · exact h.1 r hr
  · rw [List.getD, List.getElem?_eq_none (by omega)]
    simp only [Option.getD_none]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := h.2 e he
    rw [ite_eq_right (by omega)]

/-! ### Codes from labels -/

/-- Pairwise non-adjacent labels give an independent code with one word per item so labelled. -/
theorem LFam.exists_code {n : ℕ} (F : LFam n) {a : ℕ → ℕ → Bool} (hF : F.Sep a) (S : List ℕ)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, a s s' = false) (hnd : S.Nodup) :
    ∃ A : Finset (Fin n → ZMod 7), IsCycleCode 7 A ∧ A.card = (S.map F.count).sum := by
  classical
  let I : Finset F.ι := Finset.univ.filter fun i => F.lab i ∈ S
  have hsep : ∀ i ∈ I, ∀ j ∈ I, Close (F.word i) (F.word j) → i = j := by
    intro i hi j hj hc
    by_contra hne
    exact hF i j hne (hS _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2) hc
  refine ⟨I.image F.word, ?_, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩ h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rw [hsep i hi j hj h, sub_self]
  · rw [Finset.card_image_of_injOn fun i hi j hj e => hsep i hi j hj (by rw [e]; exact Close.rfl)]
    rw [← List.sum_toFinset _ hnd]
    simp only [I, Finset.card_filter]
    calc (∑ i, if F.lab i ∈ S then 1 else 0)
        = ∑ i, ∑ s ∈ S.toFinset, if F.lab i = s then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq]
          simp [List.mem_toFinset]
      _ = ∑ s ∈ S.toFinset, F.count s := by rw [Finset.sum_comm]; rfl

/-! ### Syntactic membership -/

/-- `m i μ = false` certifies that the word of `i` is close to no word labelled `μ`. -/
def LFam.SMem {n : ℕ} (F : LFam n) (m : F.ι → ℕ → Bool) : Prop :=
  ∀ i μ, m i μ = false → ∀ j, F.lab j = μ → ¬ Close (F.word i) (F.word j)

/-- Membership certificates of a product, from those of its factors. -/
def prodMem {m n : ℕ} {F : LFam m} {G : LFam n} (ρ : Rule) (m₁ : F.ι → ℕ → Bool)
    (m₂ : G.ι → ℕ → Bool) : (F.prod G ρ).ι → ℕ → Bool :=
  fun x μ => ρ.any fun e => e.2.2 == μ && m₁ x.1.1 e.1 && m₂ x.1.2.1 e.2.1

/-- Membership certificates of the factors give membership certificates of their product. -/
theorem LFam.smem_prod {m n : ℕ} {F : LFam m} {G : LFam n} {ρ : Rule} {m₁ : F.ι → ℕ → Bool}
    {m₂ : G.ι → ℕ → Bool} (h₁ : F.SMem m₁) (h₂ : G.SMem m₂) :
    (F.prod G ρ).SMem (prodMem ρ m₁ m₂) := by
  rintro ⟨⟨i, j, k⟩, hi, hj⟩ μ hm ⟨⟨i', j', k'⟩, hi', hj'⟩ hμ hcl
  obtain ⟨c₁, c₂⟩ := Close.halves hcl
  have hmem : ρ[k'] ∈ ρ := List.getElem_mem _
  have := List.any_eq_false.mp hm _ hmem
  simp only [LFam.prod] at hμ hi' hj'
  simp only [hμ, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, not_and] at this
  by_cases ha : m₁ i ρ[k'].1 = true
  · exact h₂ j _ (by simpa using this ha) j' hj' c₂
  · exact h₁ i _ (by simpa using ha) i' hi' c₁

/-- The original label of a label after splitting `l` into `o` (far from `μ₀`) and `n`. -/
def sOrig (l o n x : ℕ) : ℕ := if x = o ∨ x = n then l else x

/-- The adjacency after splitting `l` into `o` (far from `μ₀`) and `n`. -/
def sAdj (a : ℕ → ℕ → Bool) (l o n μ₀ : ℕ) (x y : ℕ) : Bool :=
  a (sOrig l o n x) (sOrig l o n y) &&
    !((x == o && sOrig l o n y == μ₀) || (y == o && sOrig l o n x == μ₀))

/-- Split label `l`: items certified away from label `μ₀` get label `o`, the others `n'`. -/
def LFam.split1 {n : ℕ} (F : LFam n) (m : F.ι → ℕ → Bool) (l o n' μ₀ : ℕ) : LFam n where
  ι := F.ι
  lab i := if F.lab i = l then (if m i μ₀ then n' else o) else F.lab i
  word := F.word

private theorem LFam.split1_orig {n : ℕ} (F : LFam n) (m : F.ι → ℕ → Bool) {l o n' μ₀ : ℕ}
    (hfresh : ∀ i, F.lab i ≠ o ∧ F.lab i ≠ n') (i : F.ι) :
    sOrig l o n' ((F.split1 m l o n' μ₀).lab i) = F.lab i := by
  simp only [LFam.split1, sOrig]
  by_cases h : F.lab i = l
  · simp only [h, ite_true]
    cases m i μ₀ <;> simp
  · simp only [h, ite_false, (hfresh i).1, (hfresh i).2, or_self]

/-- Splitting a label keeps separation, for the adjacency `sAdj`. -/
theorem LFam.sep_split1 {n : ℕ} {F : LFam n} {a : ℕ → ℕ → Bool} {m : F.ι → ℕ → Bool}
    {l o n' μ₀ : ℕ} (hF : F.Sep a) (hm : F.SMem m) (hon : o ≠ n')
    (hfresh : ∀ i, F.lab i ≠ o ∧ F.lab i ≠ n') :
    (F.split1 m l o n' μ₀).Sep (sAdj a l o n' μ₀) := by
  intro i j hij hadj
  have oi := F.split1_orig m (l := l) (μ₀ := μ₀) hfresh i
  have oj := F.split1_orig m (l := l) (μ₀ := μ₀) hfresh j
  have far : ∀ k, (F.split1 m l o n' μ₀).lab k = o → m k μ₀ = false := by
    intro k hk
    simp only [LFam.split1] at hk
    by_cases h : F.lab k = l
    · simp only [h, ite_true] at hk
      cases hmk : m k μ₀
      · rfl
      · simp [hmk] at hk; exact absurd hk.symm hon
    · simp only [h, ite_false] at hk; exact absurd hk (hfresh k).1
  simp only [sAdj, oi, oj, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hadj
  rcases hadj with h | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hF i j hij h
  · exact hm i μ₀ (far i h1) j h2
  · exact fun c => hm j μ₀ (far j h1) i h2 c.symm

/-- Membership certificates survive a split, read through the original labels. -/
theorem LFam.smem_split1 {n : ℕ} {F : LFam n} {m : F.ι → ℕ → Bool} {l o n' μ₀ : ℕ}
    (hm : F.SMem m) (hfresh : ∀ i, F.lab i ≠ o ∧ F.lab i ≠ n') :
    (F.split1 m l o n' μ₀).SMem (fun i μ => m i (sOrig l o n' μ)) := by
  intro i μ h j hj
  have oj := F.split1_orig m (l := l) (μ₀ := μ₀) hfresh j
  rw [hj] at oj
  change m i (sOrig l o n' μ) = false at h
  rw [oj] at h
  exact hm i _ h j rfl

/-! ### Histograms of certificates -/

/-- The number whose binary digits, least significant first, are the given bits. -/
def bitsOf (l : List Bool) : ℕ := l.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0

private theorem testBit_bitsOf (l : List Bool) (k : ℕ) : (bitsOf l).testBit k = l.getD k false := by
  induction l generalizing k with
  | nil => simp [bitsOf]
  | cons b l ih =>
    simp only [bitsOf, List.foldr_cons] at ih ⊢
    cases k with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_succ, show (2 * l.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0 +
          (if b then 1 else 0)) / 2 = l.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0 by
        cases b
        · simp
        · simp; omega, ih]
      simp

/-- A weighted sum over a histogram. -/
def wsum {α : Type} (h : List (α × ℕ)) (g : α → ℕ) : ℕ := (h.map fun t => t.2 * g t.1).sum

/-- `h` is the histogram of (label, certificate bits for `S`) of the items labelled in `Λ`. -/
def LFam.Rep {n : ℕ} (F : LFam n) (m : F.ι → ℕ → Bool) (Λ S : List ℕ)
    (h : List ((ℕ × ℕ) × ℕ)) : Prop :=
  ∀ φ : ℕ × ℕ → ℕ,
    ∑ i, (if F.lab i ∈ Λ then φ (F.lab i, bitsOf (S.map (m i))) else 0) = wsum h φ

/-- Positions in `S₁` and `S₂` of the input labels of the rule entries giving each label of `S`. -/
def idxOf (ρ : Rule) (S S₁ S₂ : List ℕ) : List (List (ℕ × ℕ)) :=
  S.map fun μ => (ρ.filter fun e => e.2.2 == μ).map fun e => (S₁.idxOf e.1, S₂.idxOf e.2.1)

/-- Certificate bits of a product item, from the bits of its two parts. -/
def combN (idx : List (List (ℕ × ℕ))) (b₁ b₂ : ℕ) : ℕ :=
  bitsOf (idx.map fun l => l.any fun p => b₁.testBit p.1 && b₂.testBit p.2)

/-- The histogram of a product. -/
def hProd (ρ : Rule) (Λ : List ℕ) (cb : ℕ → ℕ → ℕ)
    (h₁ h₂ : List ((ℕ × ℕ) × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  ρ.flatMap fun e => if e.2.2 ∈ Λ then h₁.flatMap fun t₁ => if t₁.1.1 = e.1 then
    h₂.flatMap fun t₂ => if t₂.1.1 = e.2.1 then [((e.2.2, cb t₁.1.2 t₂.1.2), t₁.2 * t₂.2)]
      else [] else [] else []

private theorem wsum_flatMap {α β : Type} (l : List β) (f : β → List (α × ℕ)) (g : α → ℕ) :
    wsum (l.flatMap f) g = (l.map fun x => wsum (f x) g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [wsum] at ih ⊢
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem wsum_ite {α : Type} (c : Prop) [Decidable c] (L : List (α × ℕ)) (g : α → ℕ) :
    wsum (if c then L else []) g = if c then wsum L g else 0 := by
  split_ifs <;> rfl

private theorem getD_map_idxOf {S : List ℕ} {f : ℕ → Bool} {u : ℕ} (hu : u ∈ S) :
    (S.map f).getD (S.idxOf u) false = f u := by
  have hlt : S.idxOf u < S.length := List.idxOf_lt_length_of_mem hu
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt)]
  simp [List.getElem_idxOf]

/-- The histogram of certificate bits of a product, from the histograms of its factors. -/
theorem LFam.rep_prod {m n : ℕ} {F : LFam m} {G : LFam n} {ρ : Rule} {m₁ : F.ι → ℕ → Bool}
    {m₂ : G.ι → ℕ → Bool} {Λ₁ Λ₂ Λ S₁ S₂ S : List ℕ} {h₁ h₂ : List ((ℕ × ℕ) × ℕ)}
    {idx : List (List (ℕ × ℕ))} (r₁ : F.Rep m₁ Λ₁ S₁ h₁) (r₂ : G.Rep m₂ Λ₂ S₂ h₂)
    (hΛ : ∀ e ∈ ρ, e.2.2 ∈ Λ → e.1 ∈ Λ₁ ∧ e.2.1 ∈ Λ₂)
    (hS : ∀ e ∈ ρ, e.2.2 ∈ S → e.1 ∈ S₁ ∧ e.2.1 ∈ S₂) (hidx : idxOf ρ S S₁ S₂ = idx) :
    (F.prod G ρ).Rep (prodMem ρ m₁ m₂) Λ S (hProd ρ Λ (combN idx) h₁ h₂) := by
  classical
  intro φ
  subst hidx
  have key : ∀ x : (F.prod G ρ).ι, bitsOf (S.map (prodMem ρ m₁ m₂ x)) =
      combN (idxOf ρ S S₁ S₂) (bitsOf (S₁.map (m₁ x.1.1))) (bitsOf (S₂.map (m₂ x.1.2.1))) := by
    intro x
    unfold combN idxOf
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun μ hμ => ?_
    simp only [Function.comp, prodMem, List.any_map]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨e, he, hp⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have hs := hS e he (hp.1.1 ▸ hμ)
      refine ⟨e, List.mem_filter.mpr ⟨he, by simpa using hp.1.1⟩, ?_⟩
      simp only [Function.comp_apply, testBit_bitsOf, getD_map_idxOf hs.1, getD_map_idxOf hs.2,
        hp.1.2, hp.2, Bool.and_self]
    · rintro ⟨e, he, hp⟩
      obtain ⟨he, hμe⟩ := List.mem_filter.mp he
      simp only [beq_iff_eq] at hμe
      have hs := hS e he (hμe ▸ hμ)
      simp only [Function.comp_apply, testBit_bitsOf, getD_map_idxOf hs.1,
        getD_map_idxOf hs.2] at hp
      exact ⟨e, he, by simp [hμe, hp]⟩
  let f : F.ι × G.ι × Fin ρ.length → ℕ := fun y =>
    if ρ[y.2.2].2.2 ∈ Λ then
      φ (ρ[y.2.2].2.2, combN (idxOf ρ S S₁ S₂) (bitsOf (S₁.map (m₁ y.1)))
        (bitsOf (S₂.map (m₂ y.2.1)))) else 0
  have e1 : (∑ x : (F.prod G ρ).ι, if (F.prod G ρ).lab x ∈ Λ then
      φ ((F.prod G ρ).lab x, bitsOf (S.map (prodMem ρ m₁ m₂ x))) else 0) =
      ∑ x : (F.prod G ρ).ι, f x.1 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [f]
    rw [key x]
    rfl
  rw [e1]
  have e2 := sum_subtype_ite (fun y : F.ι × G.ι × Fin ρ.length =>
      F.lab y.1 = ρ[y.2.2].1 ∧ G.lab y.2.1 = ρ[y.2.2].2.1) (inst := (F.prod G ρ).fin) f
  refine e2.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  -- now: ∑ k, ∑ j, ∑ i, ...
  have rhs : wsum (hProd ρ Λ (combN (idxOf ρ S S₁ S₂)) h₁ h₂) φ = (ρ.map fun e =>
      if e.2.2 ∈ Λ then wsum h₁ (fun p => if p.1 = e.1 then
        wsum h₂ (fun q => if q.1 = e.2.1 then φ (e.2.2, combN (idxOf ρ S S₁ S₂) p.2 q.2) else 0)
        else 0) else 0).sum := by
    simp only [hProd, wsum_flatMap, wsum_ite]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    split_ifs with h
    · congr 1
      refine List.map_congr_left fun t₁ _ => ?_
      by_cases h' : t₁.1.1 = e.1
      · simp only [h', ite_true, wsum, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        rw [← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun t₂ _ => ?_
        split_ifs <;> simp [mul_assoc]
      · simp [h']
    · rfl
  rw [rhs, ← sum_fin_getElem]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ρ[k].2.2 ∈ Λ
  · obtain ⟨hu, hv⟩ := hΛ ρ[k] (by simp) hk
    simp only [ite_eq_left hk, f]
    rw [Finset.sum_comm]
    rw [← r₁]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : F.lab i = ρ[k].1
    · rw [ite_eq_left (by rw [hi]; simpa using hu)]
      simp only [hi, ite_true]
      rw [← r₂]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.getElem_fin] at hv ⊢
      by_cases hj : G.lab j = ρ[k.val].2.1
      · simp [hj, hv]
      · simp [hj]
    · simp only [hi, ite_false]
      split_ifs <;> simp
  · simp only [ite_eq_right hk, f]
    simp

/-- Merge equal keys of a histogram. -/
def insH {α : Type} [DecidableEq α] (t : α × ℕ) : List (α × ℕ) → List (α × ℕ)
  | [] => [t]
  | u :: us => if u.1 = t.1 then (u.1, u.2 + t.2) :: us else u :: insH t us

/-- A histogram with merged keys. -/
def mergeH {α : Type} [DecidableEq α] (h : List (α × ℕ)) : List (α × ℕ) := h.foldr insH []

private theorem wsum_insH {α : Type} [DecidableEq α] (t : α × ℕ) (l : List (α × ℕ)) (g : α → ℕ) :
    wsum (insH t l) g = t.2 * g t.1 + wsum l g := by
  induction l with
  | nil => simp [insH, wsum]
  | cons u us ih =>
    simp only [insH]
    split_ifs with h
    · simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢
      rw [← h]; ring
    · simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

private theorem wsum_mergeH {α : Type} [DecidableEq α] (h : List (α × ℕ)) (g : α → ℕ) :
    wsum (mergeH h) g = wsum h g := by
  induction h with
  | nil => rfl
  | cons t ts ih =>
    simp only [mergeH, List.foldr_cons] at ih ⊢
    rw [wsum_insH, ih]
    simp [wsum]

/-- Merging the equal keys of a histogram keeps what it represents. -/
theorem LFam.Rep.merge {n : ℕ} {F : LFam n} {m : F.ι → ℕ → Bool} {Λ S : List ℕ}
    {h : List ((ℕ × ℕ) × ℕ)} (r : F.Rep m Λ S h) : F.Rep m Λ S (mergeH h) := by
  intro φ
  rw [r φ, wsum_mergeH]

/-- A split leaves the histograms of the labels outside the split unchanged. -/
theorem LFam.rep_split1 {n : ℕ} {F : LFam n} {m : F.ι → ℕ → Bool} {l o n' μ₀ : ℕ}
    {Λ S : List ℕ} {h : List ((ℕ × ℕ) × ℕ)} (r : F.Rep m Λ S h)
    (hl : l ∉ Λ) (ho : o ∉ Λ) (hn : n' ∉ Λ)
    (hSo : o ∉ S) (hSn : n' ∉ S) :
    (F.split1 m l o n' μ₀).Rep (fun i μ => m i (sOrig l o n' μ)) Λ S h := by
  intro φ
  rw [← r φ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hS : S.map (fun μ => m i (sOrig l o n' μ)) = S.map (m i) := by
    refine List.map_congr_left fun μ hμ => ?_
    have h1 : μ ≠ o := fun e => hSo (e ▸ hμ)
    have h2 : μ ≠ n' := fun e => hSn (e ▸ hμ)
    simp [sOrig, h1, h2]
  simp only [LFam.split1, hS]
  by_cases hi : F.lab i = l
  · rcases Bool.eq_false_or_eq_true (m i μ₀) with hm | hm <;> simp [hi, hm, ho, hn, hl]
  · simp [hi]

private theorem LFam.count_split1_far {n : ℕ} {F : LFam n} {m : F.ι → ℕ → Bool} {l o n' μ₀ : ℕ}
    {h : List ((ℕ × ℕ) × ℕ)} (r : F.Rep m [l] [μ₀] h)
    (hfresh : ∀ i, F.lab i ≠ o ∧ F.lab i ≠ n') (hon : o ≠ n') :
    (F.split1 m l o n' μ₀).count o = wsum h (fun p => if p.2 = 0 then 1 else 0) := by
  rw [← r]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LFam.split1, List.mem_singleton, List.map_cons, List.map_nil]
  by_cases hi : F.lab i = l
  · rcases Bool.eq_false_or_eq_true (m i μ₀) with hm | hm <;> simp [hi, hm, Ne.symm hon, bitsOf]
  · simp [hi, (hfresh i).1]

private theorem LFam.count_split1_near {n : ℕ} {F : LFam n} {m : F.ι → ℕ → Bool} {l o n' μ₀ : ℕ}
    {h : List ((ℕ × ℕ) × ℕ)} (r : F.Rep m [l] [μ₀] h)
    (hfresh : ∀ i, F.lab i ≠ o ∧ F.lab i ≠ n') (hon : o ≠ n') :
    (F.split1 m l o n' μ₀).count n' = wsum h (fun p => if p.2 = 1 then 1 else 0) := by
  rw [← r]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LFam.split1, List.mem_singleton, List.map_cons, List.map_nil]
  by_cases hi : F.lab i = l
  · rcases Bool.eq_false_or_eq_true (m i μ₀) with hm | hm <;> simp [hi, hm, hon, bitsOf]
  · simp [hi, (hfresh i).2]

private theorem LFam.count_split1_other {n : ℕ} (F : LFam n) (m : F.ι → ℕ → Bool) {l o n' μ₀ x : ℕ}
    (hx : x ≠ l) (hxo : x ≠ o) (hxn : x ≠ n') :
    (F.split1 m l o n' μ₀).count x = F.count x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LFam.split1]
  by_cases hi : F.lab i = l
  · rcases Bool.eq_false_or_eq_true (m i μ₀) with hm | hm <;>
      simp [hi, hm, Ne.symm hxo, Ne.symm hxn, Ne.symm hx]
  · simp [hi]

/-! ### Five-letter words -/

/-- The word of length five whose letters are the base-seven digits of `a`. -/
def word5 (a : ℕ) : Fin 5 → ZMod 7 := fun i => ((a / 7 ^ (i : ℕ) : ℕ) : ZMod 7)

/-- A test that is `true` whenever `word5 a` and `word5 b` are close. -/
def closeCode (a b : ℕ) : Bool :=
  (List.finRange 5).all fun i => decide ((a / 7 ^ (i : ℕ) % 7 + 8 - b / 7 ^ (i : ℕ) % 7) % 7 ≤ 2)

private theorem digit_test : ∀ x : ℕ, x < 7 → ∀ y : ℕ, y < 7 →
    ((x : ZMod 7) - y = -1 ∨ (x : ZMod 7) - y = 0 ∨ (x : ZMod 7) - y = 1) →
      (x + 8 - y) % 7 ≤ 2 := by
  decide

private theorem closeCode_of_close {a b : ℕ} (h : Close (word5 a) (word5 b)) :
    closeCode a b = true := by
  refine List.all_eq_true.mpr fun i _ => decide_eq_true ?_
  have hi := h i
  simp only [word5] at hi
  rw [← ZMod.natCast_mod (a / _) 7, ← ZMod.natCast_mod (b / _) 7] at hi
  exact digit_test _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) hi

/-- A symmetry of the fifth strong power of the seven-cycle. -/
def T5 (w : Fin 5 → ZMod 7) : Fin 5 → ZMod 7 := ![2 - w 1, w 3, w 0, 2 - w 2, w 4]

/-- The map `T5` reflects closeness of words of length five. -/
theorem close_of_close_T5 {a b : Fin 5 → ZMod 7} (h : Close (T5 a) (T5 b)) : Close a b := by
  have neg : ∀ x y : ZMod 7, ((2 - x) - (2 - y) = -1 ∨ (2 - x) - (2 - y) = 0 ∨
      (2 - x) - (2 - y) = 1) → (x - y = -1 ∨ x - y = 0 ∨ x - y = 1) := by decide
  intro i
  fin_cases i
  · exact h 2
  · exact neg _ _ (h 0)
  · exact neg _ _ (h 3)
  · exact h 1
  · exact h 4

/-- The code of the image under `T5` of the word with code `x`. -/
def tcode (x : ℕ) : ℕ :=
  (9 - x / 7 % 7) % 7 + 7 * (x / 343 % 7) + 49 * (x % 7) + 343 * ((9 - x / 49 % 7) % 7) +
    2401 * (x / 2401 % 7)

private theorem word5_tcode (x : ℕ) : word5 (tcode x) = T5 (word5 x) := by
  have refl : ∀ d : ℕ, d < 7 → (((9 - d) % 7 : ℕ) : ZMod 7) = 2 - (d : ZMod 7) := by decide
  have m7 : ∀ n : ℕ, ((n : ℕ) : ZMod 7) = ((n % 7 : ℕ) : ZMod 7) := fun n =>
    (ZMod.natCast_mod n 7).symm
  have d7 : x / 7 % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have d49 : x / 49 % 7 < 7 := Nat.mod_lt _ (by norm_num)
  funext i
  fin_cases i
  · change ((tcode x / 1 : ℕ) : ZMod 7) = 2 - ((x / 7 : ℕ) : ZMod 7)
    rw [m7, m7 (x / 7), show tcode x / 1 % 7 = (9 - x / 7 % 7) % 7 by unfold tcode; omega]
    exact refl _ (by omega)
  · change ((tcode x / 7 : ℕ) : ZMod 7) = ((x / 343 : ℕ) : ZMod 7)
    rw [m7, m7 (x / 343), show tcode x / 7 % 7 = x / 343 % 7 by unfold tcode; omega]
  · change ((tcode x / 49 : ℕ) : ZMod 7) = ((x / 1 : ℕ) : ZMod 7)
    have hA : (9 - x / 7 % 7) % 7 + 7 * (x / 343 % 7) < 49 := by omega
    have ht : tcode x = ((9 - x / 7 % 7) % 7 + 7 * (x / 343 % 7)) +
        49 * (x % 7 + 7 * ((9 - x / 49 % 7) % 7 + 7 * (x / 2401 % 7))) := by
      unfold tcode; ring
    rw [Nat.div_one, m7, m7 x, ht, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hA,
      zero_add, Nat.add_mul_mod_self_left, Nat.mod_mod]
  · change ((tcode x / 343 : ℕ) : ZMod 7) = 2 - ((x / 49 : ℕ) : ZMod 7)
    have hA : (9 - x / 7 % 7) % 7 + 7 * (x / 343 % 7) + 49 * (x % 7) < 343 := by omega
    have ht : tcode x = ((9 - x / 7 % 7) % 7 + 7 * (x / 343 % 7) + 49 * (x % 7)) +
        343 * ((9 - x / 49 % 7) % 7 + 7 * (x / 2401 % 7)) := by
      unfold tcode; ring
    rw [m7, m7 (x / 49), ht, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hA,
      zero_add, Nat.add_mul_mod_self_left, Nat.mod_mod]
    exact refl _ (by omega)
  · change ((tcode x / 2401 : ℕ) : ZMod 7) = ((x / 2401 : ℕ) : ZMod 7)
    have hA : (9 - x / 7 % 7) % 7 + 7 * (x / 343 % 7) + 49 * (x % 7) +
        343 * ((9 - x / 49 % 7) % 7) < 2401 := by omega
    have ht : tcode x = ((9 - x / 7 % 7) % 7 + 7 * (x / 343 % 7) + 49 * (x % 7) +
        343 * ((9 - x / 49 % 7) % 7)) + 2401 * (x / 2401 % 7) := by
      unfold tcode; ring
    rw [m7, m7 (x / 2401), ht, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hA,
      zero_add, Nat.mod_mod]

/-! ### Base families -/

/-- Classes of five-letter words: a label and a list of (code, certificate bits) items. -/
abbrev Cls := List (ℕ × List (ℕ × ℕ))

/-- The family of all the words of the classes. -/
def baseFam (C : Cls) : LFam 5 where
  ι := Σ c : Fin C.length, Fin C[c].2.length
  lab x := C[x.1].1
  word x := word5 C[x.1].2[x.2].1

/-- A Boolean pairwise test. -/
def pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (r x) && pairwiseB r xs

private theorem pairwiseB_spec {α : Type} {r : α → α → Bool} {l : List α} (h : pairwiseB r l = true)
    (i j : Fin l.length) (hij : i < j) : r l[i] l[j] = true := by
  induction l with
  | nil => exact absurd i.isLt (by simp)
  | cons x xs ih =>
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp only [Fin.mk_lt_mk] at hij
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact h.1 _ (List.getElem_mem _)
      | succ i =>
        exact ih h.2 ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simp; omega)

/-- Apply a map to the words of a family. -/
def LFam.map {n : ℕ} (F : LFam n) (φ : (Fin n → ZMod 7) → Fin n → ZMod 7) : LFam n where
  ι := F.ι
  lab := F.lab
  word i := φ (F.word i)

/-- A map on words that reflects closeness keeps separation. -/
theorem LFam.sep_map {n : ℕ} {F : LFam n} {a : ℕ → ℕ → Bool}
    {φ : (Fin n → ZMod 7) → Fin n → ZMod 7} (hF : F.Sep a)
    (hφ : ∀ x y, Close (φ x) (φ y) → Close x y) : (F.map φ).Sep a :=
  fun i j hij h c => hF i j hij h (hφ _ _ c)

/-- The union of two families, the labels of the second shifted by `K`. -/
def LFam.union {n : ℕ} (F G : LFam n) (K : ℕ) : LFam n where
  ι := F.ι ⊕ G.ι
  lab := Sum.elim F.lab (fun j => G.lab j + K)
  word := Sum.elim F.word G.word

/-- The adjacency of a union whose two parts share the adjacency `a`. -/
def adj2 (a : ℕ → ℕ → Bool) (K : ℕ) (x y : ℕ) : Bool :=
  (decide (x < K) && decide (y < K) && a x y) ||
    (decide (K ≤ x) && decide (K ≤ y) && a (x - K) (y - K)) || (decide (x < K) != decide (y < K))

/-- The union of two separated families, the second shifted by `K`, is separated for `adj2`. -/
theorem LFam.sep_union {n : ℕ} {F G : LFam n} {a : ℕ → ℕ → Bool} {K : ℕ} (hF : F.Sep a)
    (hG : G.Sep a) (hK : ∀ i, F.lab i < K) : (F.union G K).Sep (adj2 a K) := by
  rintro (i | i) (j | j) hij h
  · have hi := hK i; have hj := hK j
    simp only [LFam.union, Sum.elim_inl, adj2, hi, hj, decide_true, Bool.true_and,
      show ¬ K ≤ F.lab i by omega, decide_false, Bool.false_and, Bool.or_false, bne_self_eq_false]
      at h
    exact hF i j (fun e => hij (by rw [e])) h
  · have hi := hK i
    simp [LFam.union, adj2, hi, show ¬ K ≤ F.lab i by omega] at h
  · have hj := hK j
    simp [LFam.union, adj2, hj, show ¬ K ≤ F.lab j by omega] at h
  · simp only [LFam.union, Sum.elim_inr, adj2, show ¬ G.lab i + K < K by omega,
      show ¬ G.lab j + K < K by omega, show K ≤ G.lab i + K by omega,
      show K ≤ G.lab j + K by omega, decide_true, decide_false, Bool.false_and, Bool.true_and,
      Bool.false_or, Nat.add_sub_cancel, bne_self_eq_false, Bool.or_false] at h
    exact hG i j (fun e => hij (by rw [e])) h

/-- The base family: the words of the classes and their images under `T5`. -/
def base5 (C : Cls) (K : ℕ) : LFam 5 := (baseFam C).union ((baseFam C).map T5) K

/-- Membership certificates of the base family. -/
def mem5 (C : Cls) (a : ℕ → ℕ → Bool) (K : ℕ) : (base5 C K).ι → ℕ → Bool
  | .inl x, μ => if μ < K then (C[x.1].1 == μ || a C[x.1].1 μ) else true
  | .inr x, μ => if μ < K then (C[x.1].2[x.2].2).testBit μ else true

/-- One row of the certificate test for the images under `T5`. -/
def patRow (C : Cls) (c : ℕ × List (ℕ × ℕ)) : Bool :=
  c.2.all fun x => C.all fun d => x.2.testBit d.1 || d.2.all fun y => !closeCode (tcode x.1) y.1

/-- Membership certificates of the base family, from the pattern test `patRow`. -/
theorem smem_base5 {C : Cls} {a : ℕ → ℕ → Bool} {K : ℕ} (hS : (baseFam C).Sep a)
    (hK : ∀ c ∈ C, c.1 < K) (hp : C.all (patRow C) = true) : (base5 C K).SMem (mem5 C a K) := by
  have hKi : ∀ x : (baseFam C).ι, C[x.1].1 < K := fun x => hK _ (List.getElem_mem _)
  rintro (x | x) μ hm (j | j) hj hcl
  · simp only [mem5] at hm
    split_ifs at hm with hμ
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm
    simp only [base5, LFam.union, Sum.elim_inl] at hj hcl
    refine hS x j (fun e => hm.1 (by rw [← hj, e]; rfl)) ?_ hcl
    rw [show (baseFam C).lab j = μ from hj]
    exact hm.2
  · simp only [base5, LFam.union, Sum.elim_inr] at hj
    simp only [mem5] at hm
    split_ifs at hm with hμ
    exact absurd hj (by omega)
  · simp only [mem5] at hm
    split_ifs at hm with hμ
    change C[j.1].1 = μ at hj
    change Close (T5 (word5 C[x.1].2[x.2].1)) (word5 C[j.1].2[j.2].1) at hcl
    have row := List.all_eq_true.mp hp _ (List.getElem_mem (l := C) x.1.isLt)
    have item := List.all_eq_true.mp row _ (List.getElem_mem (l := C[x.1].2) x.2.isLt)
    have cls := List.all_eq_true.mp item _ (List.getElem_mem (l := C) j.1.isLt)
    rw [← word5_tcode] at hcl
    have cc := closeCode_of_close hcl
    simp only [Fin.getElem_fin] at hj hm cls cc
    rw [hj, hm, Bool.false_or, List.all_eq_true] at cls
    have := cls C[j.1.val].2[j.2.val] (List.getElem_mem _)
    rw [cc] at this
    exact Bool.noConfusion this
  · simp only [mem5] at hm
    split_ifs at hm with hμ
    simp only [base5, LFam.union, Sum.elim_inr] at hj
    exact absurd hj (by omega)

/-- The histogram of the words of the classes. -/
def hBase0 (C : Cls) (a : ℕ → ℕ → Bool) (K : ℕ) (Λ S : List ℕ) :
    List ((ℕ × ℕ) × ℕ) :=
  C.filterMap fun c => if c.1 ∈ Λ then
    some ((c.1, bitsOf (S.map fun μ => if μ < K then (c.1 == μ || a c.1 μ) else true)),
      c.2.length)
    else none

/-- The histogram of the images under `T5` of the words of the classes. -/
def hBase1 (C : Cls) (K : ℕ) (Λ S : List ℕ) : List ((ℕ × ℕ) × ℕ) :=
  C.flatMap fun c => if c.1 + K ∈ Λ then
    c.2.map fun x => ((c.1 + K, bitsOf (S.map fun μ => if μ < K then x.2.testBit μ else true)),
      1)
    else []

private theorem wsum_append {α : Type} (h h' : List (α × ℕ)) (g : α → ℕ) :
    wsum (h ++ h') g = wsum h g + wsum h' g := by
  simp [wsum, List.map_append, List.sum_append]

private theorem sum_sigma_cls (C : Cls) (f : ℕ × List (ℕ × ℕ) → ℕ × ℕ → ℕ) :
    ∑ x : (Σ c : Fin C.length, Fin C[c].2.length), f C[x.1] C[x.1].2[x.2] =
      (C.map fun c => (c.2.map fun y => f c y).sum).sum := by
  rw [Fintype.sum_sigma]
  rw [← sum_fin_getElem C (fun c => (c.2.map fun y => f c y).sum)]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact sum_fin_getElem C[c].2 (f C[c])

private theorem wsum_filterMap_cls (C : Cls) (P : ℕ → Prop) [DecidablePred P] (M : ℕ → ℕ)
    (φ : ℕ × ℕ → ℕ) :
    (C.map fun c => (c.2.map fun _ => if P c.1 then φ (c.1, M c.1) else 0).sum).sum =
      wsum (C.filterMap fun c => if P c.1 then some ((c.1, M c.1), c.2.length) else none) φ := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filterMap_cons, List.map_const']
    by_cases h : P c.1
    · simp only [h, ite_true, List.sum_replicate, smul_eq_mul, wsum, List.map_cons,
        List.sum_cons]
    · simp only [h, ite_false, List.sum_replicate, smul_eq_mul, mul_zero, zero_add]

/-- The histogram of certificate bits of the base family. -/
theorem rep_base5 (C : Cls) (a : ℕ → ℕ → Bool) (K : ℕ) (Λ S : List ℕ) :
    (base5 C K).Rep (mem5 C a K) Λ S (hBase0 C a K Λ S ++ mergeH (hBase1 C K Λ S)) := by
  intro φ
  rw [wsum_append, wsum_mergeH]
  have e0 : ∀ g : (base5 C K).ι → ℕ, ∑ i, g i =
      ∑ x : (baseFam C).ι, g (.inl x) + ∑ x : ((baseFam C).map T5).ι, g (.inr x) :=
    fun g => Fintype.sum_sum_type g
  rw [e0]
  congr 1
  · have e := sum_sigma_cls C (fun c _ => if c.1 ∈ Λ then
      φ (c.1, bitsOf (S.map fun μ => if μ < K then (c.1 == μ || a c.1 μ) else true)) else 0)
    refine e.trans ?_
    exact wsum_filterMap_cls C (· ∈ Λ)
      (fun l => bitsOf (S.map fun μ => if μ < K then (l == μ || a l μ) else true)) φ
  · have e := sum_sigma_cls C (fun c y => if c.1 + K ∈ Λ then
      φ (c.1 + K, bitsOf (S.map fun μ => if μ < K then y.2.testBit μ else true)) else 0)
    refine e.trans ?_
    simp only [hBase1, wsum_flatMap, wsum_ite]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    split_ifs with h
    · simp only [wsum, List.map_map]
      congr 1
      refine List.map_congr_left fun y _ => ?_
      simp
    · simp

/-! ### Glue for concrete families -/

/-- Adjacency read from a table of bits; labels outside the table are adjacent to everything. -/
def tblAdj (t k : ℕ) (x y : ℕ) : Bool :=
  if x < k ∧ y < k then Nat.testBit t (x * k + y) else true

/-- The labels of a product are below every bound on the output labels of its rule. -/
theorem LFam.lab_lt_prod {m n : ℕ} (F : LFam m) (G : LFam n) {ρ : Rule} {k : ℕ}
    (h : ρ.all (fun e => decide (e.2.2 < k)) = true) (i : (F.prod G ρ).ι) :
    (F.prod G ρ).lab i < k := by
  have := List.all_eq_true.mp h _ (List.getElem_mem (l := ρ) i.1.2.2.isLt)
  exact of_decide_eq_true this

/-- The labels of a split family stay below the old bound plus two. -/
theorem LFam.lab_lt_split1 {n : ℕ} {F : LFam n} {m : F.ι → ℕ → Bool} {l o n' μ₀ k : ℕ}
    (hF : ∀ i, F.lab i < k) (ho : o < k + 2) (hn : n' < k + 2) (i : F.ι) :
    (F.split1 m l o n' μ₀).lab i < k + 2 := by
  simp only [LFam.split1]
  have := hF i
  split_ifs <;> omega

private theorem LFam.count_split1_src {n : ℕ} (F : LFam n) (m : F.ι → ℕ → Bool) {l o n' μ₀ : ℕ}
    (hlo : l ≠ o) (hln : l ≠ n') : (F.split1 m l o n' μ₀).count l = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [LFam.split1]
  by_cases hi : F.lab i = l
  · rcases Bool.eq_false_or_eq_true (m i μ₀) with hm | hm <;>
      simp [hi, hm, Ne.symm hlo, Ne.symm hln]
  · simp [hi]

/-- Checks a count list after a split. -/
def splitCntOK (cv cv' : List ℕ) (l o n' far near : ℕ) : Bool :=
  (List.range (max cv.length cv'.length + o + n' + l + 1)).all fun x =>
    cv'.getD x 0 == if x = l then 0 else if x = o then far else if x = n' then near else cv.getD x 0

/-- Count lists of a split family, from the parent's counts and a histogram. -/
theorem LFam.count_split1_list {n : ℕ} {F : LFam n} {m : F.ι → ℕ → Bool} {l o n' μ₀ : ℕ}
    {h : List ((ℕ × ℕ) × ℕ)} {cv cv' : List ℕ} (hc : ∀ x, F.count x = cv.getD x 0)
    (r : F.Rep m [l] [μ₀] h) (hfresh : ∀ i, F.lab i ≠ o ∧ F.lab i ≠ n') (hon : o ≠ n')
    (hlo : l ≠ o) (hln : l ≠ n')
    (hck : splitCntOK cv cv' l o n' (wsum h (fun p => if p.2 = 0 then 1 else 0))
      (wsum h (fun p => if p.2 = 1 then 1 else 0)) = true) :
    ∀ x, (F.split1 m l o n' μ₀).count x = cv'.getD x 0 := by
  intro x
  simp only [splitCntOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hck
  by_cases hx : x < max cv.length cv'.length + o + n' + l + 1
  · rw [hck x hx]
    by_cases h1 : x = l
    · subst h1; simp only [ite_true]; exact F.count_split1_src m hlo hln
    · by_cases h2 : x = o
      · subst h2; simp only [h1, ite_false, ite_true]; exact F.count_split1_far r hfresh hon
      · by_cases h3 : x = n'
        · subst h3; simp only [h1, h2, ite_false, ite_true]
          exact F.count_split1_near r hfresh hon
        · simp only [h1, h2, h3, ite_false]
          rw [F.count_split1_other m h1 h2 h3, hc]
  · have hm1 : cv.length ≤ max cv.length cv'.length := le_max_left _ _
    have hm2 : cv'.length ≤ max cv.length cv'.length := le_max_right _ _
    have hcv : cv.getD x 0 = 0 := by
      rw [List.getD, List.getElem?_eq_none (by omega)]; rfl
    have hcv' : cv'.getD x 0 = 0 := by
      rw [List.getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hcv', F.count_split1_other m (by omega) (by omega) (by omega), hc, hcv]

private theorem base5_count (C : Cls) (K l : ℕ) :
    (base5 C K).count l =
      (C.map fun c => (if c.1 = l then c.2.length else 0) +
        (if c.1 + K = l then c.2.length else 0)).sum := by
  have e0 : ∀ g : (base5 C K).ι → ℕ, ∑ i, g i =
      ∑ x : (baseFam C).ι, g (.inl x) + ∑ x : ((baseFam C).map T5).ι, g (.inr x) :=
    fun g => Fintype.sum_sum_type g
  unfold LFam.count
  rw [e0]
  have e1 := sum_sigma_cls C (fun c _ => if c.1 = l then 1 else 0)
  have e2 := sum_sigma_cls C (fun c _ => if c.1 + K = l then 1 else 0)
  simp only [base5, LFam.union, Sum.elim_inl, Sum.elim_inr, LFam.map]
  change (∑ x : (baseFam C).ι, if C[x.1].1 = l then 1 else 0) +
    (∑ x : (baseFam C).ι, if C[x.1].1 + K = l then 1 else 0) = _
  refine (congrArg₂ (· + ·) e1 e2).trans ?_
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [List.map_const', List.map_const', List.sum_replicate, List.sum_replicate]
  split_ifs <;> simp

/-- Checks a count list of the base family. -/
def baseCntOK (C : Cls) (K : ℕ) (cv : List ℕ) : Bool :=
  (List.range cv.length).all (fun l => (C.map fun c => (if c.1 = l then c.2.length else 0) +
      (if c.1 + K = l then c.2.length else 0)).sum == cv.getD l 0) &&
    C.all fun c => decide (c.1 + K < cv.length) && decide (c.1 < cv.length)

/-- Count lists of the base family, checked by `baseCntOK`. -/
theorem base5_count_eq {C : Cls} {K : ℕ} {cv : List ℕ} (h : baseCntOK C K cv = true) :
    ∀ l, (base5 C K).count l = cv.getD l 0 := by
  intro l
  rw [base5_count]
  simp only [baseCntOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  by_cases hl : l < cv.length
  · exact h.1 l hl
  · rw [List.getD, List.getElem?_eq_none (by omega)]
    simp only [Option.getD_none]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := h.2 c hc
    simp [show c.1 ≠ l by omega, show c.1 + K ≠ l by omega]

/-- The family with one empty word, used to relabel along a rule. -/
def unitFam : LFam 0 where
  ι := Unit
  lab _ := 0
  word _ := Fin.elim0

/-- The family with one empty word is separated. -/
theorem unitFam_sep : unitFam.Sep (fun _ _ => false) := by
  intro i j hij
  exact absurd (Subsingleton.elim (α := Unit) i j) hij

/-- The family with one empty word has one item, of label `0`. -/
theorem unitFam_count : ∀ l, unitFam.count l = [1].getD l 0 := by
  intro l
  rcases l with _ | l
  · rfl
  · simp [LFam.count, unitFam]

private theorem closeCode_comm (a b : ℕ) : closeCode a b = closeCode b a := by
  have key : ∀ x < 7, ∀ y < 7, decide ((x + 8 - y) % 7 ≤ 2) = decide ((y + 8 - x) % 7 ≤ 2) := by
    decide
  unfold closeCode
  congr 1
  funext i
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

/-- An adjacency read from a table is symmetric when its bit matrix is. -/
theorem tblAdj_symm {t k : ℕ}
    (h : (List.range k).all (fun x => (List.range k).all fun y =>
      Nat.testBit t (x * k + y) == Nat.testBit t (y * k + x)) = true) :
    ∀ x y, tblAdj t k x y = tblAdj t k y x := by
  intro x y
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  unfold tblAdj
  by_cases hx : x < k <;> by_cases hy : y < k
  · simp only [hx, hy, and_self, ite_true]; exact h x hx y hy
  all_goals simp [hx, hy]

/-- One row of the separation test, against the classes from this one on. -/
def sepRowH (a : ℕ → ℕ → Bool) (C : Cls) (c : (ℕ × List (ℕ × ℕ)) × ℕ) : Bool :=
  C.zipIdx.all fun d => decide (d.2 < c.2) || a c.1.1 d.1.1 ||
    if c.2 = d.2 then pairwiseB (fun x y => !closeCode x.1 y.1) c.1.2
    else c.1.2.all fun x => d.1.2.all fun y => !closeCode x.1 y.1

/-- The family of the words of the classes is separated when the separation test holds. -/
theorem sep_baseH {a : ℕ → ℕ → Bool} {C : Cls} (hsym : ∀ x y, a x y = a y x)
    (h : C.zipIdx.all (sepRowH a C) = true) : (baseFam C).Sep a := by
  have main : ∀ (c d : Fin C.length) (k : Fin C[c].2.length) (k' : Fin C[d].2.length),
      c.val ≤ d.val → (⟨c, k⟩ : (baseFam C).ι) ≠ ⟨d, k'⟩ → a C[c].1 C[d].1 = false →
      closeCode C[c].2[k].1 C[d].2[k'].1 = false := by
    intro c d k k' hcd hne hadj
    have hc := List.all_eq_true.mp h _ (mem_zipIdx_fin' C c)
    have hd := List.all_eq_true.mp hc _ (mem_zipIdx_fin' C d)
    simp only [show ¬ d.val < c.val by omega, decide_false, Bool.false_or, hadj] at hd
    by_cases hcd' : c = d
    · subst hcd'
      simp only [ite_true] at hd
      have hkk : k ≠ k' := fun e => hne (by rw [e])
      rcases lt_or_gt_of_ne hkk with hlt | hlt
      · have := pairwiseB_spec hd k (Fin.cast (by rfl) k') hlt
        simpa using this
      · have := pairwiseB_spec hd k' (Fin.cast (by rfl) k) hlt
        rw [closeCode_comm]
        simpa using this
    · have hcd'' : c.val ≠ d.val := fun e => hcd' (Fin.ext e)
      simp only [hcd'', ite_false, List.all_eq_true, Bool.not_eq_true'] at hd
      exact hd C[c].2[k] (by simp) C[d].2[k'] (by simp)
  rintro ⟨c, k⟩ ⟨d, k'⟩ hne hadj hcl
  simp only [baseFam] at hadj hcl
  have cc := closeCode_of_close hcl
  rcases le_or_gt c.val d.val with hle | hlt
  · rw [main c d k k' hle hne hadj] at cc
    exact Bool.noConfusion cc
  · have := main d c k' k hlt.le (fun e => hne e.symm) (by rw [hsym]; exact hadj)
    rw [closeCode_comm, this] at cc
    exact Bool.noConfusion cc

/-- Histograms over disjoint lists of labels add up. -/
theorem LFam.Rep.append {n : ℕ} {F : LFam n} {m : F.ι → ℕ → Bool} {Λa Λb S : List ℕ}
    {ha hb : List ((ℕ × ℕ) × ℕ)} (ra : F.Rep m Λa S ha) (rb : F.Rep m Λb S hb)
    (hd : ∀ x ∈ Λa, x ∉ Λb) : F.Rep m (Λa ++ Λb) S (ha ++ hb) := by
  intro φ
  rw [wsum_append, ← ra φ, ← rb φ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : F.lab i ∈ Λa
  · have h2 : F.lab i ∉ Λb := hd _ h1
    simp [h1, h2]
  · by_cases h2 : F.lab i ∈ Λb <;> simp [h1, h2]

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted.Tandon2026
