/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SyntenicDistanceDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to SYNTENIC DISTANCE

This module proves `satDec_polyManyOneRed_syntenicDistance`: SAT, through dense CNF-SAT, reduces
to the decision problem `syntenicDistanceDec` of
`CSLibExt.Complexity.NPComplete.SyntenicDistanceDefs`.
-/

-- The reduction is derived here. For a dense formula decoded from `w`, let `n = |w| + 1`, which
-- exceeds every variable index of the formula. The source genome has a chromosome for each
-- literal `x_i = b` with `i < n`, and one more, the hub. Its genes are `i` for each variable
-- `x_i`, in the chromosomes of both literals of `x_i`; the gene `n`, in the hub and in both
-- chromosomes of `x_0`; and `n + 1 + j` for each clause `C_j`, in the hub and in the chromosomes
-- of the literals of `C_j`. The target genome is two copies of the set of all genes, and the
-- bound is two less than the number of source chromosomes.
--
-- A move changes the number of chromosomes by at most one and only a fusion lowers it, so a
-- sequence of moves within the bound fuses the source chromosomes into two groups that each
-- contain every gene, and two such groups give such a sequence. The group without the hub then
-- collects the true literals of a satisfying assignment.

namespace MetaMathlibExt.Complexity.NPComplete.SyntenicDistance

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

/-! ### Move sequences of a given length -/

private abbrev Genome := Multiset (Finset ℕ)

/-- `n` moves lead from `X` to `Y`. -/
private def Reach (n : ℕ) (X Y : Genome) : Prop :=
  ∃ g : ℕ → Genome, g 0 = X ∧ g n = Y ∧ ∀ j < n, Move (g j) (g (j + 1))

private theorem reach_zero (X : Genome) : Reach 0 X X :=
  ⟨fun _ => X, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem reach_move {X Y : Genome} (h : Move X Y) : Reach 1 X Y := by
  refine ⟨fun j => if j = 0 then X else Y, rfl, rfl, fun j hj => ?_⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  simpa using h

private theorem Reach.trans {a b : ℕ} {X Y Z : Genome} (h : Reach a X Y) (k : Reach b Y Z) :
    Reach (a + b) X Z := by
  obtain ⟨g, hg0, hga, hg⟩ := h
  obtain ⟨f, hf0, hfb, hf⟩ := k
  refine ⟨fun j => if j ≤ a then g j else f (j - a), by simp [hg0], ?_, fun j hj => ?_⟩
  · by_cases hb : b = 0
    · subst hb
      simpa [hga] using hf0.symm.trans hfb
    · simpa [show ¬ a + b ≤ a by omega] using hfb
  · by_cases hja : j < a
    · simpa [hja.le, Nat.succ_le_of_lt hja] using hg j hja
    · have e : j + 1 - a = j - a + 1 := by omega
      by_cases hj0 : j = a
      · subst hj0
        have m := hf 0 (by omega)
        rw [hf0, ← hga] at m
        simpa [e] using m
      · simpa [show ¬ j ≤ a by omega, show ¬ j + 1 ≤ a by omega, e] using hf (j - a) (by omega)

/-- Fusing the chromosomes of `M` one at a time, beside the chromosomes of `R`. -/
private theorem reach_fuse (R : Genome) (M : Genome) (hM : M ≠ 0)
    (hne : ∀ S ∈ M, S.Nonempty) :
    Reach (Multiset.card M - 1) (M + R) (M.sup ::ₘ R) := by
  induction M using Multiset.induction_on generalizing R with
  | empty => exact absurd rfl hM
  | cons S M ih =>
    have hS := hne S (Multiset.mem_cons_self S M)
    by_cases h0 : M = 0
    · subst h0
      simpa using reach_zero (S ::ₘ R)
    obtain ⟨T, hT⟩ := Multiset.exists_mem_of_ne_zero h0
    have hsup : M.sup.Nonempty :=
      (hne T (Multiset.mem_cons_of_mem hT)).mono (Multiset.le_sup hT)
    have p := (ih (S ::ₘ R) h0 fun U hU => hne U (Multiset.mem_cons_of_mem hU)).trans
      (reach_move (Move.fusion R M.sup S _ hsup hS rfl))
    have hc : Multiset.card M - 1 + 1 = Multiset.card (S ::ₘ M) - 1 := by
      have := Multiset.card_pos.mpr h0
      rw [Multiset.card_cons]
      omega
    rw [hc] at p
    rwa [Multiset.sup_cons, Finset.union_comm, Multiset.cons_add,
      ← Multiset.add_cons]

/-! ### Short move sequences only fuse -/

/-- `X` comes from the chromosomes `S v`, `v ∈ U`, by splitting `U` into blocks and replacing
each block by the union of its chromosomes. -/
private def Coarse {ι : Type} (S : ι → Finset ℕ) (U : Multiset ι) (X : Genome) : Prop :=
  ∃ Q : Multiset (Multiset ι), Q.sum = U ∧ Q.map (fun B => (B.map S).sup) = X

private theorem coarse_map {ι : Type} (S : ι → Finset ℕ) (U : Multiset ι) :
    Coarse S U (U.map S) :=
  ⟨U.map ({·}), Multiset.sum_map_singleton U, by simp [Multiset.map_map, Function.comp_def]⟩

private theorem card_le_of_move {X Y : Genome} (h : Move X Y) :
    Multiset.card X ≤ Multiset.card Y + 1 := by
  cases h <;> simp

private theorem coarse_of_move {ι : Type} {S : ι → Finset ℕ} {U : Multiset ι}
    {X Y : Genome} (h : Move X Y) (hc : Multiset.card X = Multiset.card Y + 1)
    (hX : Coarse S U X) : Coarse S U Y := by
  classical
  cases h with
  | translocation => simp at hc
  | fission => simp at hc
  | fusion R S₁ S₂ T₁ _ _ e =>
    subst e
    obtain ⟨Q, hQ, hX⟩ := hX
    obtain ⟨B₁, hB₁, h₁, hX⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hX
    obtain ⟨B₂, hB₂, h₂, hX⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hX
    refine ⟨(B₁ + B₂) ::ₘ ((Q.erase B₁).erase B₂), ?_, ?_⟩
    · rw [← hQ, ← Multiset.cons_erase hB₁, ← Multiset.cons_erase hB₂, Multiset.sum_cons,
        Multiset.sum_cons, Multiset.sum_cons, Multiset.erase_cons_head,
        Multiset.erase_cons_head, add_assoc]
    · rw [Multiset.map_cons, hX, Multiset.map_add, Multiset.sup_add, h₁, h₂]

/-- A sequence of `m` moves that lowers the number of chromosomes by `m` keeps `Coarse`. -/
private theorem coarse_of_short {ι : Type} {S : ι → Finset ℕ} {U : Multiset ι}
    {g : ℕ → Genome} {m : ℕ} (hg : ∀ j < m, Move (g j) (g (j + 1))) (h0 : Coarse S U (g 0))
    (hm : Multiset.card (g m) + m ≤ Multiset.card (g 0)) : Coarse S U (g m) := by
  have key : ∀ j ≤ m, Multiset.card (g 0) ≤ Multiset.card (g j) + j ∧
      (Multiset.card (g 0) = Multiset.card (g j) + j → Coarse S U (g j)) := by
    intro j hj
    induction j with
    | zero => exact ⟨le_rfl, fun _ => h0⟩
    | succ j ih =>
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      have hmv := hg j (by omega)
      have hc := card_le_of_move hmv
      exact ⟨by omega, fun he => coarse_of_move hmv (by omega) (h₂ (by omega))⟩
  exact (key m le_rfl).2 (le_antisymm (key m le_rfl).1 hm)

/-! ### Reading the slots of a dense CNF -/

private abbrev Bits := List Bool

/-- The frames of a list of bit strings, one after another. -/
private def seqFrames (xs : List Bits) : Bits := (xs.map delimit).flatten

/-- The payload recording one slot of a dense clause. -/
private def slotCode : Option Bool → Bits
  | none => [false]
  | some b => [true, b]

/-- The payload of a clause's frame: one frame per slot. -/
private def payload (c : Clause) : Bits := seqFrames (c.map slotCode)

/-- The bits written for the slots `c` of a clause whose frame is still open: each payload bit of
the clause's frame is preceded by `true`. -/
private def openSlots (c : Clause) : Bits :=
  (c.map fun s => (delimit (slotCode s)).flatMap fun x => [true, x]).flatten

private theorem openSlots_close (c : Clause) : openSlots c ++ [false] = delimit (payload c) := by
  rw [Converter.delimit_eq]
  congr 1
  induction c with
  | nil => rfl
  | cons s c ih =>
    change _ ++ openSlots c = (delimit (slotCode s) ++ payload c).flatMap _
    rw [ih, List.flatMap_append]

/-- Read the dense code two bits at a time: `00` closes the clause's frame, `01` writes an
empty slot and `1s` the literal `x = !s`. -/
private def pairStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some hi, lo =>
    (none, if hi then openSlots [some (!lo)] else if lo then openSlots [none] else [false])

/-- One frame per decoded clause, holding one frame per slot, then one frame for the bits left
over. -/
private def slotTable (w : Bits) : Bits := scan pairStep (fun _ => [false]) none w

private theorem slotTable_spec : ∀ (w : Bits) (cur : Clause),
    ∃ t, openSlots cur.reverse ++ slotTable w =
      seqFrames ((decodeAux w cur).map payload ++ [t])
  | [], cur => ⟨payload cur.reverse, by
    simpa [seqFrames, decodeAux, slotTable, scan] using openSlots_close _⟩
  | [_], cur => ⟨payload cur.reverse, by
    simpa [seqFrames, decodeAux, slotTable, scan, pairStep] using openSlots_close _⟩
  | false :: false :: r, cur => by
    obtain ⟨t, ht⟩ := slotTable_spec r []
    have hr : slotTable r = seqFrames ((decodeAux r []).map payload ++ [t]) := by
      simpa [openSlots] using ht
    refine ⟨t, ?_⟩
    change openSlots cur.reverse ++ ([false] ++ slotTable r) = _
    rw [← List.append_assoc, openSlots_close, hr]
    simp [decodeAux, seqFrames]
  | false :: true :: r, cur => by
    obtain ⟨t, ht⟩ := slotTable_spec r (none :: cur)
    refine ⟨t, ?_⟩
    change openSlots cur.reverse ++ (openSlots [none] ++ slotTable r) = _
    simpa [decodeAux, openSlots] using ht
  | true :: s :: r, cur => by
    obtain ⟨t, ht⟩ := slotTable_spec r (some (!s) :: cur)
    refine ⟨t, ?_⟩
    change openSlots cur.reverse ++ (openSlots [some (!s)] ++ slotTable r) = _
    simpa [decodeAux, openSlots] using ht

private theorem slotTable_eq (w : Bits) :
    ∃ t, slotTable w = seqFrames ((decodeCNF w).map payload ++ [t]) := by
  simpa [decodeCNF, openSlots] using slotTable_spec w []

/-- Slot `i` of clause `j`, read from the table. -/
private def slotAt (w : Bits) (j i : ℕ) : Bits :=
  frameAt (bitEncode i) (frameAt (bitEncode j) (slotTable w))

/-- For `j` below the number of clauses, clause `j` contains the literal `x_i = b`
(`lit_iff`). -/
private def lit (w : Bits) (j i : ℕ) (b : Bool) : Bool :=
  (slotAt w j i).headD false && ((slotAt w j i).tail.headD false == b)

private theorem frameAt_seqFrames (xs : List Bits) (j : ℕ) :
    frameAt (bitEncode j) (seqFrames xs) = xs.getD j [] := by
  simp [frameAt, seqFrames, undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat,
    decode_encodeNat]

private theorem lit_iff (w : Bits) {j : ℕ} (hj : j < (decodeCNF w).length) (i : ℕ) (b : Bool) :
    lit w j i b = true ↔ (decodeCNF w)[j][i]? = some (some b) := by
  obtain ⟨t, ht⟩ := slotTable_eq w
  have hs : slotAt w j i = (((decodeCNF w)[j][i]?).map slotCode).getD [] := by
    rw [slotAt, ht, frameAt_seqFrames, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hj), List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, payload, frameAt_seqFrames,
      List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [lit, hs]
  rcases (decodeCNF w)[j][i]? with _ | _ | b' <;> simp [slotCode]

/-! ### The instance -/

/-- Every slot of every clause decoded from `w` has index below `nVar w`. -/
private def nVar (w : Bits) : ℕ := w.length + 1

private def nCl (w : Bits) : ℕ := (decodeCNF w).length

/-- The gene of clause `j`. -/
private def clauseGene (w : Bits) (j : ℕ) : ℕ := nVar w + 1 + j

/-- The chromosome of the literal `x_i = b`. -/
private def litChrom (w : Bits) (i : ℕ) (b : Bool) : List ℕ :=
  i :: ((if i = 0 then [nVar w] else []) ++
    ((List.range (nCl w)).filter fun j => lit w j i b).map (clauseGene w))

/-- The hub. -/
private def hubChrom (w : Bits) : List ℕ := nVar w :: (List.range (nCl w)).map (clauseGene w)

private def genes (w : Bits) : List ℕ := List.range (nVar w + 1 + nCl w)

/-- The chromosomes: `some (i, b)` for the literal `x_i = b`, and `none` for the hub. -/
private def vertices (w : Bits) : List (Option (ℕ × Bool)) :=
  (List.range (nVar w)).flatMap (fun i => [some (i, false), some (i, true)]) ++ [none]

private def chrom (w : Bits) : Option (ℕ × Bool) → List ℕ
  | some (i, b) => litChrom w i b
  | none => hubChrom w

private def target (w : Bits) : SyntenicDistanceInstance :=
  ((vertices w).map (chrom w), [genes w, genes w], 2 * w.length + 1)

/-! ### Genes of the chromosomes -/

private theorem mem_litChrom {w : Bits} {i : ℕ} {b : Bool} {g : ℕ} :
    g ∈ litChrom w i b ↔ g = i ∨ (i = 0 ∧ g = nVar w) ∨
      ∃ j < nCl w, lit w j i b = true ∧ g = clauseGene w j := by
  by_cases hi : i = 0 <;>
    simp [litChrom, hi, List.mem_map, List.mem_filter, eq_comm (a := g), and_assoc]

private theorem mem_hubChrom {w : Bits} {g : ℕ} :
    g ∈ hubChrom w ↔ g = nVar w ∨ ∃ j < nCl w, g = clauseGene w j := by
  simp [hubChrom, eq_comm (a := g)]

private theorem mem_vertices {w : Bits} {v : Option (ℕ × Bool)} :
    v ∈ vertices w ↔ ∀ p ∈ v, p.1 < nVar w := by
  rcases v with _ | ⟨i, b⟩
  · simp [vertices]
  · simp only [vertices, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      Option.mem_def, Option.some.injEq, forall_eq']
    constructor
    · rintro (⟨a, ha, h | h | h⟩ | h) <;> simp_all
    · intro h
      exact .inl ⟨i, h, by cases b <;> simp⟩

private theorem nodup_vertices (w : Bits) : (vertices w).Nodup := by
  refine List.Nodup.append ?_ (List.nodup_singleton _) (by simp)
  refine List.nodup_flatMap.mpr ⟨fun i _ => by simp, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
  simp [List.disjoint_left, hij]

private theorem length_vertices (w : Bits) : (vertices w).length = 2 * nVar w + 1 := by
  simp [vertices, List.length_flatMap, mul_comm]

/-- Every gene of a chromosome is below `nVar w + 1 + nCl w`, and every such gene lies in some
chromosome. -/
private theorem mem_chrom_lt {w : Bits} {v : Option (ℕ × Bool)} (hv : v ∈ vertices w) {g : ℕ}
    (hg : g ∈ chrom w v) : g < nVar w + 1 + nCl w := by
  rcases v with _ | ⟨i, b⟩
  · rcases mem_hubChrom.mp hg with rfl | ⟨j, hj, rfl⟩
    · omega
    · simp only [clauseGene]; omega
  · have hi : i < nVar w := by simpa [mem_vertices] using hv
    rcases mem_litChrom.mp hg with rfl | ⟨_, rfl⟩ | ⟨j, hj, _, rfl⟩
    · omega
    · omega
    · simp only [clauseGene]; omega

private theorem chrom_nodup {w : Bits} {v : Option (ℕ × Bool)} (hv : v ∈ vertices w) :
    (chrom w v).Nodup := by
  have hc : ((List.range (nCl w)).map (clauseGene w)).Nodup :=
    List.nodup_range.map fun _ _ h => by simpa [clauseGene] using h
  rcases v with _ | ⟨i, b⟩
  · refine List.nodup_cons.mpr ⟨?_, hc⟩
    simp only [List.mem_map, List.mem_range, clauseGene, not_exists, not_and]
    omega
  · have hi : i < nVar w := by simpa [mem_vertices] using hv
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro h
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at h
      rcases h with h | ⟨j, _, h⟩
      · split_ifs at h <;> simp at h
        omega
      · simp only [clauseGene] at h
        omega
    · refine List.Nodup.append (by split_ifs <;> simp) ((List.nodup_range.filter _).map
        fun _ _ h => by simpa [clauseGene] using h) ?_
      split_ifs
      · intro x hx hy
        simp only [List.mem_singleton] at hx
        subst hx
        simp only [List.mem_map, List.mem_filter, List.mem_range, clauseGene] at hy
        obtain ⟨a, _, ha⟩ := hy
        omega
      · simp

/-- The union of the chromosomes of a multiset of vertices. -/
private def blockGenes (w : Bits) (B : Multiset (Option (ℕ × Bool))) : Finset ℕ :=
  (B.map fun v => (chrom w v).toFinset).sup

private theorem mem_blockGenes {w : Bits} {B : Multiset (Option (ℕ × Bool))} {g : ℕ} :
    g ∈ blockGenes w B ↔ ∃ v ∈ B, g ∈ chrom w v := by
  induction B using Multiset.induction_on with
  | empty => simp [blockGenes]
  | cons v B ih => simp [blockGenes] at ih ⊢; simp [ih]

/-- The source genome, as the chromosomes of the vertices. -/
private theorem genome_target (w : Bits) :
    genome (target w).1 = (vertices w : Multiset _).map fun v => (chrom w v).toFinset := by
  simp [genome, target, Function.comp_def]

private theorem genome_target_two (w : Bits) :
    genome (target w).2.1 = (genes w).toFinset ::ₘ {(genes w).toFinset} := rfl

private theorem wellFormed_target (w : Bits) : WellFormed (target w) := by
  refine ⟨by simp [target, vertices], by simp [target], ?_, ?_⟩
  · intro c hc
    simp only [target, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with ⟨v, hv, rfl⟩ | rfl | rfl
    · refine ⟨?_, chrom_nodup hv⟩
      rcases v with _ | ⟨i, b⟩ <;> simp [chrom, litChrom, hubChrom]
    all_goals exact ⟨by simp [genes], List.nodup_range⟩
  · ext g
    simp only [target, List.mem_toFinset, List.mem_flatten, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hg⟩
      exact ⟨genes w, by simp, by simpa [genes] using mem_chrom_lt hv hg⟩
    · rintro ⟨_, rfl | rfl, hg⟩ <;>
      · simp only [genes, List.mem_range] at hg
        by_cases hgv : g < nVar w
        · exact ⟨_, ⟨some (g, false), by simpa [mem_vertices] using hgv, rfl⟩,
            mem_litChrom.mpr (.inl rfl)⟩
        · refine ⟨_, ⟨none, by simp [mem_vertices], rfl⟩, mem_hubChrom.mpr ?_⟩
          by_cases hge : g = nVar w
          · exact .inl hge
          · exact .inr ⟨g - (nVar w + 1), by omega, by simp [clauseGene]; omega⟩

private theorem gene_mem {w : Bits} {g : ℕ} (hg : g < nVar w + 1 + nCl w) :
    g ∈ (genes w).toFinset := by
  simpa [genes] using hg

private theorem chrom_nonempty (w : Bits) (v : Option (ℕ × Bool)) :
    (chrom w v).toFinset.Nonempty := by
  rcases v with _ | ⟨i, b⟩ <;> simp [chrom, litChrom, hubChrom]

/-- From two blocks of chromosomes, each containing every gene, with the hub in the second: the
literals in the first block satisfy the formula. -/
private theorem sat_of_split {w : Bits} {B₁ B₂ : Multiset (Option (ℕ × Bool))}
    (hU : B₁ + B₂ = (vertices w : Multiset _)) (h₁ : blockGenes w B₁ = (genes w).toFinset)
    (h₂ : blockGenes w B₂ = (genes w).toFinset) (hz : none ∈ B₂) : SAT w := by
  classical
  have hdis : Disjoint B₁ B₂ :=
    (Multiset.nodup_add.mp (hU ▸ Multiset.coe_nodup.mpr (nodup_vertices w))).2.2
  refine ⟨List.ofFn fun i : Fin (nVar w) => decide (some ((i : ℕ), true) ∈ B₁), ?_⟩
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hg : clauseGene w j ∈ blockGenes w B₁ :=
    h₁ ▸ gene_mem (by simp only [clauseGene, nCl]; omega)
  obtain ⟨v, hv, hgv⟩ := mem_blockGenes.mp hg
  have hvU : v ∈ vertices w := by
    have h := Multiset.mem_add.mpr (Or.inl hv : v ∈ B₁ ∨ v ∈ B₂)
    rw [hU] at h
    exact Multiset.mem_coe.mp h
  rcases v with _ | ⟨i, b⟩
  · exact (Multiset.disjoint_left.mp hdis hv hz).elim
  have hi : i < nVar w := by simpa [mem_vertices] using hvU
  have hl : lit w j i b = true := by
    rcases mem_litChrom.mp hgv with h | ⟨_, h⟩ | ⟨j', _, hl, h⟩
    · simp only [clauseGene] at h; omega
    · simp only [clauseGene] at h; omega
    · simp only [clauseGene, Nat.add_left_cancel_iff] at h
      exact h ▸ hl
  refine ⟨i, b, (lit_iff w hj i b).mp hl, ?_⟩
  simp only [List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq]
  cases b
  · have hgi : i ∈ blockGenes w B₂ := h₂ ▸ gene_mem (by omega)
    obtain ⟨u, hu, hiu⟩ := mem_blockGenes.mp hgi
    rcases u with _ | ⟨i', b'⟩
    · rcases mem_hubChrom.mp hiu with h | ⟨_, _, h⟩
      · omega
      · simp only [clauseGene] at h; omega
    rcases mem_litChrom.mp hiu with rfl | ⟨_, h⟩ | ⟨_, _, _, h⟩
    · cases b'
      · exact (Multiset.disjoint_left.mp hdis hv hu).elim
      · simpa using fun h => Multiset.disjoint_left.mp hdis h hu
    · omega
    · simp only [clauseGene] at h; omega
  · simpa using hv

private theorem feasible_of_sat {w : Bits} (h : SAT w) :
    SyntenicDistanceFeasible (target w) := by
  classical
  obtain ⟨a, ha⟩ := h
  let P : Option (ℕ × Bool) → Prop := fun v => ∃ p ∈ v, p.2 = a.getD p.1 false
  let U : Multiset (Option (ℕ × Bool)) := vertices w
  let S : Option (ℕ × Bool) → Finset ℕ := fun v => (chrom w v).toFinset
  have hU (v : Option (ℕ × Bool)) : v ∈ U ↔ v ∈ vertices w := Multiset.mem_coe
  -- Both blocks contain every gene.
  have cover (B : Multiset (Option (ℕ × Bool))) (hB : B ≤ U)
      (hg : ∀ g < nVar w + 1 + nCl w, ∃ v ∈ B, g ∈ chrom w v) :
      blockGenes w B = (genes w).toFinset := by
    ext g
    rw [mem_blockGenes]
    constructor
    · rintro ⟨v, hv, hgv⟩
      exact gene_mem (mem_chrom_lt ((hU v).mp (Multiset.mem_of_le hB hv)) hgv)
    · intro hg'
      exact hg g (by simpa [genes] using hg')
  have h₁ : blockGenes w (U.filter P) = (genes w).toFinset := by
    refine cover _ (Multiset.filter_le _ _) fun g hg => ?_
    by_cases hgv : g < nVar w
    · refine ⟨some (g, a.getD g false), Multiset.mem_filter.mpr ⟨(hU _).mpr ?_, ?_⟩,
        mem_litChrom.mpr (.inl rfl)⟩
      · simpa [mem_vertices] using hgv
      · exact ⟨_, rfl, rfl⟩
    by_cases hge : g = nVar w
    · refine ⟨some (0, a.getD 0 false), Multiset.mem_filter.mpr ⟨(hU _).mpr ?_, ?_⟩,
        mem_litChrom.mpr (.inr (.inl ⟨rfl, hge⟩))⟩
      · simp [mem_vertices, nVar]
      · exact ⟨_, rfl, rfl⟩
    obtain ⟨j, hj, rfl⟩ : ∃ j < nCl w, g = clauseGene w j :=
      ⟨g - (nVar w + 1), by omega, by simp only [clauseGene]; omega⟩
    have hc := List.getElem_mem hj
    obtain ⟨i, b, hib, hab⟩ := ha _ hc
    have hlen := length_le_of_mem_decodeAux w [] _ hc
    have hi : i < nVar w := by
      have := (List.getElem?_eq_some_iff.mp hib).1
      simp only [List.length_nil, zero_add] at hlen
      simp only [nVar]
      omega
    refine ⟨some (i, b), Multiset.mem_filter.mpr ⟨(hU _).mpr (by simpa [mem_vertices] using hi),
      ⟨_, rfl, ?_⟩⟩, mem_litChrom.mpr (.inr (.inr ⟨j, hj, (lit_iff w hj i b).mpr hib, rfl⟩))⟩
    simp [List.getD_eq_getElem?_getD, hab]
  have h₂ : blockGenes w (U.filter fun v => ¬ P v) = (genes w).toFinset := by
    refine cover _ (Multiset.filter_le _ _) fun g hg => ?_
    by_cases hgv : g < nVar w
    · refine ⟨some (g, !a.getD g false), Multiset.mem_filter.mpr ⟨(hU _).mpr ?_, ?_⟩,
        mem_litChrom.mpr (.inl rfl)⟩
      · simpa [mem_vertices] using hgv
      · simp [P]
    refine ⟨none, Multiset.mem_filter.mpr ⟨(hU _).mpr (by simp [mem_vertices]), by simp [P]⟩,
      mem_hubChrom.mpr ?_⟩
    by_cases hge : g = nVar w
    · exact .inl hge
    · exact .inr ⟨g - (nVar w + 1), by omega, by simp only [clauseGene]; omega⟩
  -- Fuse each block into one chromosome.
  set B₁ := U.filter P
  set B₂ := U.filter fun v => ¬ P v
  have hne (B : Multiset (Option (ℕ × Bool))) : ∀ T ∈ B.map S, T.Nonempty := by
    intro T hT
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hT
    exact chrom_nonempty w v
  have hB₁ : B₁.map S ≠ 0 := by
    rw [Ne, Multiset.map_eq_zero]
    intro h0
    have hm : some (0, a.getD 0 false) ∈ B₁ :=
      Multiset.mem_filter.mpr ⟨(hU _).mpr (by simp [mem_vertices, nVar]), ⟨_, rfl, rfl⟩⟩
    simp [h0] at hm
  have hB₂ : B₂.map S ≠ 0 := by
    rw [Ne, Multiset.map_eq_zero]
    intro h0
    have hm : none ∈ B₂ :=
      Multiset.mem_filter.mpr ⟨(hU _).mpr (by simp [mem_vertices]), by simp [P]⟩
    simp [h0] at hm
  have p₁ := reach_fuse (B₂.map S) (B₁.map S) hB₁ (hne B₁)
  have p₂ := reach_fuse {(genes w).toFinset} (B₂.map S) hB₂ (hne B₂)
  change Reach _ _ (blockGenes w B₁ ::ₘ _) at p₁
  change Reach _ _ (blockGenes w B₂ ::ₘ _) at p₂
  have e : (genes w).toFinset ::ₘ B₂.map S = B₂.map S + {(genes w).toFinset} := by
    rw [← Multiset.singleton_add, add_comm]
  rw [h₁, e] at p₁
  rw [h₂] at p₂
  have hcard : (B₁.map S).card + (B₂.map S).card = (vertices w).length := by
    rw [← Multiset.card_add, ← Multiset.map_add, Multiset.filter_add_not, Multiset.card_map,
      Multiset.coe_card]
  have hsrc : genome (target w).1 = B₁.map S + B₂.map S := by
    rw [genome_target, ← Multiset.map_add, Multiset.filter_add_not]
  refine ⟨(B₁.map S).card - 1 + ((B₂.map S).card - 1), ?_, ?_⟩
  · change _ ≤ 2 * w.length + 1
    rw [length_vertices, nVar] at hcard
    have := Multiset.card_pos.mpr hB₁
    have := Multiset.card_pos.mpr hB₂
    omega
  · rw [hsrc, genome_target_two]
    exact p₁.trans p₂

private theorem sat_of_feasible {w : Bits} (h : SyntenicDistanceFeasible (target w)) :
    SAT w := by
  classical
  obtain ⟨m, hm, g, h0, h1, hg⟩ := h
  let S : Option (ℕ × Bool) → Finset ℕ := fun v => (chrom w v).toFinset
  have hc : Coarse S (vertices w : Multiset _) (g m) := by
    refine coarse_of_short hg ?_ ?_
    · rw [h0, genome_target]
      exact coarse_map _ _
    · rw [h0, h1, genome_target_two, genome_target]
      simp only [target] at hm
      simp [length_vertices, nVar]
      omega
  rw [h1, genome_target_two, ← Multiset.cons_zero] at hc
  obtain ⟨Q, hQ, hmap⟩ := hc
  obtain ⟨B₁, hB₁, e₁, hmap⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hmap
  obtain ⟨B₂, hB₂, e₂, hmap⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hmap
  rw [Multiset.map_eq_zero] at hmap
  have hsplit : B₁ + B₂ = (vertices w : Multiset _) := by
    rw [← hQ, ← Multiset.cons_erase hB₁, ← Multiset.cons_erase hB₂, hmap]
    simp
  have hz : none ∈ B₁ + B₂ := hsplit ▸ Multiset.mem_coe.mpr (by simp [mem_vertices])
  rcases Multiset.mem_add.mp hz with hz | hz
  · exact sat_of_split ((add_comm B₂ B₁).trans hsplit) e₂ e₁ hz
  · exact sat_of_split hsplit e₁ e₂ hz

/-! ### The instance is computed in polynomial time -/

private theorem poly_slotTable : IsPolyTime slotTable := polyScan _ _ _

private theorem nCl_eq (w : Bits) : nCl w = (frameMarks (slotTable w)).tail.length := by
  obtain ⟨t, ht⟩ := slotTable_eq w
  rw [ht, seqFrames, frameMarks_frames]
  simp [nCl]

private theorem count_nVar {x : Bits → Bits} (hx : IsPolyTime x) :
    PolyCount fun s => nVar (x s) :=
  (PolyCount.length hx).add (PolyCount.const 1)

private theorem count_nCl {x : Bits → Bits} (hx : IsPolyTime x) :
    PolyCount fun s => nCl (x s) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  simpa only [nCl_eq, Function.comp_def] using
    PolyCount.length (((hx.comp poly_slotTable).comp hm).comp polyTail)

private theorem poly_lit {x : Bits → Bits} {j i : Bits → ℕ} (hx : IsPolyTime x)
    (hj : PolyCount j) (hi : PolyCount i) (b : Bool) :
    IsPolyTime fun s => lit (x s) (j s) (i s) b := by
  have hs : IsPolyTime fun s => slotAt (x s) (j s) (i s) :=
    polyFrameAt hi.binary (polyFrameAt hj.binary (hx.comp poly_slotTable))
  exact IsPolyTime.combine (fun p q => p && (q == b)) (polyHead hs) (polyHead (hs.comp polyTail))

private theorem encode_filter_map (p : ℕ → Bool) (f : ℕ → ℕ) (l : List ℕ) :
    bitEncode ((l.filter p).map f) =
      l.flatMap fun j => if p j then delimit (bitEncode (f j)) else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp only [List.filter_cons, h, List.flatMap_cons, ite_true, ite_false,
      Bool.false_eq_true, List.map_cons, Converter.bitEncode_cons, ih, List.nil_append]

private theorem encode_litChrom (w : Bits) (i : ℕ) (b : Bool) :
    bitEncode (litChrom w i b) = delimit (bitEncode i) ++
      ((if i = 0 then delimit (bitEncode (nVar w)) else []) ++
        (List.range (nCl w)).flatMap fun j =>
          if lit w j i b then delimit (bitEncode (clauseGene w j)) else []) := by
  have h := encode_filter_map (fun j => lit w j i b) (clauseGene w) (List.range (nCl w))
  rw [Converter.bitEncode_eq_flatMap] at h
  rw [litChrom, Converter.bitEncode_cons, Converter.bitEncode_eq_flatMap, List.flatMap_append, h]
  split_ifs <;> simp

private theorem encode_hubChrom (w : Bits) :
    bitEncode (hubChrom w) = delimit (bitEncode (nVar w)) ++
      (List.range (nCl w)).flatMap fun j => delimit (bitEncode (clauseGene w j)) := by
  rw [hubChrom, Converter.bitEncode_cons, Converter.bitEncode_eq_flatMap, List.flatMap_map]

private theorem encode_chroms (w : Bits) :
    bitEncode ((vertices w).map (chrom w)) =
      (List.range (nVar w)).flatMap (fun i => delimit (bitEncode (litChrom w i false)) ++
        delimit (bitEncode (litChrom w i true))) ++ delimit (bitEncode (hubChrom w)) := by
  rw [Converter.bitEncode_eq_flatMap, vertices, List.map_append, List.flatMap_append,
    List.map_flatMap, List.flatMap_assoc]
  simp [chrom]

private theorem encode_genes (w : Bits) :
    bitEncode (genes w) =
      (List.range (nVar w + 1 + nCl w)).flatMap fun g => delimit (bitEncode g) :=
  Converter.bitEncode_eq_flatMap _

private theorem target_poly : IsPolyTime (fun w => bitEncode (target w)) := by
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  -- The chromosome of the literal `x_i = b`, for `i` given in unary by the first frame.
  have hlit (b : Bool) : IsPolyTime fun s =>
      delimit (bitEncode (litChrom (afterFrame s) (firstFrame s).length b)) := by
    simp only [encode_litChrom]
    have hi := PolyCount.length polyFirstFrame
    have hc : IsPolyTime fun s => (List.range (nCl (afterFrame s))).flatMap fun j =>
        if lit (afterFrame s) j (firstFrame s).length b then
          delimit (bitEncode (clauseGene (afterFrame s) j)) else [] := by
      refine polyFlatMapRange (count_nCl polyAfterFrame) ?_
      have hx := polyAfterFrame.comp polyAfterFrame
      have hj := PolyCount.length polyFirstFrame
      exact polyIte (poly_lit hx hj (PolyCount.length (polyAfterFrame.comp polyFirstFrame)) b)
        ((((count_nVar hx).add (PolyCount.const 1)).add hj).binary.comp polyDelimit)
        (polyConst [])
    have hz := polyIte (hi.eq (PolyCount.const 0))
      ((count_nVar polyAfterFrame).binary.comp polyDelimit) (polyConst [])
    simp only [decide_eq_true_eq] at hz
    exact (polyPack hi.binary (polyAppend hz hc)).comp polyDelimit
  have hchroms : IsPolyTime fun w => bitEncode ((vertices w).map (chrom w)) := by
    simp only [encode_chroms, encode_hubChrom]
    refine polyAppend (polyFlatMapRange (count_nVar hid) (polyAppend (hlit false) (hlit true)))
      ((polyPack (count_nVar hid).binary (polyFlatMapRange (count_nCl hid) ?_)).comp polyDelimit)
    exact (((count_nVar polyAfterFrame).add (PolyCount.const 1)).add
      (PolyCount.length polyFirstFrame)).binary.comp polyDelimit
  have hgenes : IsPolyTime fun w => bitEncode (genes w) := by
    simp only [encode_genes]
    exact polyFlatMapRange (((count_nVar hid).add (PolyCount.const 1)).add (count_nCl hid))
      ((PolyCount.length polyFirstFrame).binary.comp polyDelimit)
  have hK : IsPolyTime fun w : Bits => bitEncode (2 * w.length + 1) := by
    simpa only [two_mul] using
      (((PolyCount.length hid).add (PolyCount.length hid)).add (PolyCount.const 1)).binary
  exact polyPack hchroms (polyPack (polyPack hgenes (polyPack hgenes (polyConst []))) hK)

/-- **SAT reduces to SYNTENIC DISTANCE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: DasGupta, Jiang, Kannan, Li and Sweedyk (1998), Theorem
3.1. -/
public theorem satDec_polyManyOneRed_syntenicDistance :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec syntenicDistanceDec := by
  apply (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    cook_levin_SAT_np_complete.1).trans
  refine ⟨fun w => bitEncode (target w), target_poly, fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, syntenicDistanceDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => ⟨wellFormed_target w, feasible_of_sat h⟩, fun h => sat_of_feasible h.2⟩

end MetaMathlibExt.Complexity.NPComplete.SyntenicDistance
