/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelOutput
public import Domains.Biology.ComputationalBiology.TBRKernelSplits
public import Domains.Biology.ComputationalBiology.TBRKernelLists
public import Domains.Biology.ComputationalBiology.TBRKernelConv
public import Domains.Biology.ComputationalBiology.TBRKernelBuild
public import Domains.Biology.ComputationalBiology.TBRKernelChain
public import Domains.Biology.ComputationalBiology.TBRKernelChainSound
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import Domains.Biology.ComputationalBiology.TBRAgreementForest
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition

/-!
# A `9k - 8` leaf kernel for TBR distance: the reduction framework

A sound reduction on abstract trees gives a polynomial-time kernel when it admits
a polynomial-time implementation on split lists, decreases the leaf count, and
leaves only small irreducible yes-instances.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Complexity.PolynomialEncoding

/-! ### Raw instances -/

/- Both trees of the instance are unrooted binary phylogenetic trees on its taxa. -/
def Good (i : TBRDistanceInstance) : Prop :=
  IsPhyloTree i.1 i.2.1 ∧ IsPhyloTree i.1 i.2.2.1

theorem taxa_le_length {i : TBRDistanceInstance} (h : Good i) : i.1 ≤ (bitEncode i).length := by
  obtain ⟨m, ⟨n, es, ls⟩, T', k⟩ := i
  have hl : ls.length = m := h.1.length
  have h1 := PolyRaw.length_le_encode_list ls
  simp only [PolyRaw.encode_prod, List.length_append, length_delimit] at h1 ⊢
  omega

/-! ### Abstract instances and split instances -/

/- An instance with abstract trees on the taxa `Fin m`. -/
structure AbsInst where
  /-- The number of taxa. -/
  m : ℕ
  /-- The first tree. -/
  T : UnrootedBinaryTree (Fin m)
  /-- The second tree. -/
  T' : UnrootedBinaryTree (Fin m)
  /-- The parameter. -/
  k : ℕ

/- The abstract instance of a good raw instance. -/
noncomputable def absOf (i : TBRDistanceInstance) (h : Good i) : AbsInst :=
  ⟨i.1, toTree h.1, toTree h.2, i.2.2.2⟩

/- An instance given by the edge splits of its two trees, each split a list of taxa. -/
abbrev SInst := ℕ × List (List ℕ) × List (List ℕ) × ℕ

/- The split instance `s` lists the splits of the trees of `I` in canonical form, with its taxa
and parameter. -/
def Rep (s : SInst) (I : AbsInst) : Prop :=
  s.1 = I.m ∧ ListsSplits s.2.1 I.T ∧ ListsSplits s.2.2.1 I.T' ∧ s.2.2.2 = I.k ∧
    Canon s.1 s.2.1 ∧ Canon s.1 s.2.2.1

/- Two abstract instances listed by the same split instance have the same answer. -/
theorem answer_iff_of_rep {s : SInst} {I J : AbsInst} (hI : Rep s I) (hJ : Rep s J) :
    mafNumber I.T I.T' ≤ I.k ↔ mafNumber J.T J.T' ≤ J.k := by
  obtain ⟨m, T, T', k⟩ := I
  obtain ⟨m', U, U', k'⟩ := J
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hI
  obtain ⟨h1', h2', h3', h4', -, -⟩ := hJ
  simp only at h1 h2 h3 h4 h1' h2' h3' h4' ⊢
  subst h1 h4 h1' h4'
  have hs : edgeSplits T = edgeSplits U := by
    ext A
    rw [h2, h2']
  have hs' : edgeSplits T' = edgeSplits U' := by
    ext A
    rw [h3, h3']
  rw [mafNumber_congr hs hs']

/- Polynomial-time conversions between raw instances and split instances. -/
structure Converters where
  /-- From raw trees to their splits. -/
  conv : TBRDistanceInstance → SInst
  /-- From splits back to raw trees. -/
  back : SInst → TBRDistanceInstance
  isPolyTime_conv : IsPolyTime conv
  isPolyTime_back : IsPolyTime back
  conv_rep : ∀ i (h : Good i), Rep (conv i) (absOf i h)
  back_rep : ∀ s I, Rep s I → ∃ h : Good (back s), Rep s (absOf (back s) h)

/-! ### Reduction rules -/

/- A reduction rule: a relation between an instance and a reduced instance. -/
abbrev Rule := AbsInst → AbsInst → Prop

/- A rule is sound when it removes a taxon, does not raise the parameter, and keeps the
answer (with the TBR distance read as the maximum agreement forest number). -/
def Rule.Sound (ρ : Rule) : Prop :=
  ∀ I J, ρ I J → J.m < I.m ∧ J.k ≤ I.k ∧
    (mafNumber J.T J.T' ≤ J.k ↔ mafNumber I.T I.T' ≤ I.k)

/- The union of two rules. -/
def Rule.union (ρ σ : Rule) : Rule := fun I J => ρ I J ∨ σ I J

/- An implementation of a rule on split instances: `(true, s')` with `s'` listing a reduced
instance whenever the rule applies, polynomial time, and encodings grow by at most a
constant. -/
structure Rule.SImpl (ρ : Rule) (f : SInst → Bool × SInst) : Prop where
  isPolyTime : IsPolyTime f
  size : ∃ c, ∀ s, (bitEncode (f s).2).length ≤ (bitEncode s).length + c
  applies : ∀ s I, Rep s I → (∃ J, ρ I J) → (f s).1 = true
  spec : ∀ s I, Rep s I → (f s).1 = true → ∃ J, ρ I J ∧ Rep (f s).2 J

/- Irreducible pairs with answer yes have at most `max 10 (9 k - 8)` taxa. -/
def Rule.KernelBound (ρ : Rule) : Prop :=
  ∀ I, (∀ J, ¬ ρ I J) → mafNumber I.T I.T' ≤ I.k → I.m ≤ max 10 (9 * I.k - 8)

theorem Rule.Sound.union {ρ σ : Rule} (hρ : ρ.Sound) (hσ : σ.Sound) : (ρ.union σ).Sound := by
  rintro I J (h | h)
  · exact hρ I J h
  · exact hσ I J h

/- Try the first implementation, then the second. -/
def orElse (f g : SInst → Bool × SInst) (s : SInst) : Bool × SInst :=
  if (f s).1 then f s else g s

theorem Rule.SImpl.union {ρ σ : Rule} {f g : SInst → Bool × SInst}
    (hf : ρ.SImpl f) (hg : σ.SImpl g) : (ρ.union σ).SImpl (orElse f g) where
  isPolyTime := PolyTime.ite (IsPolyTime.comp hf.isPolyTime PolyTime.fst) hf.isPolyTime
    hg.isPolyTime
  size := by
    obtain ⟨c, hc⟩ := hf.size
    obtain ⟨d, hd⟩ := hg.size
    refine ⟨max c d, fun s => ?_⟩
    unfold orElse
    split_ifs
    · exact (hc s).trans (by omega)
    · exact (hd s).trans (by omega)
  applies := by
    rintro s I hI ⟨J, hJ | hJ⟩
    · unfold orElse
      simp only [hf.applies s I hI ⟨J, hJ⟩, ↓reduceIte]
    · unfold orElse
      split_ifs with h1
      · exact h1
      · exact hg.applies s I hI ⟨J, hJ⟩
  spec := by
    intro s I hI h1
    unfold orElse at h1 ⊢
    split_ifs with h2
    · obtain ⟨J, hr, hJ⟩ := hf.spec s I hI h2
      exact ⟨J, Or.inl hr, hJ⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨J, hr, hJ⟩ := hg.spec s I hI h1
      exact ⟨J, Or.inr hr, hJ⟩

/-! ### The kernelization algorithm -/

section Algorithm

variable (C : Converters) (f : SInst → Bool × SInst)

/- Reduce once, keeping the instance when no rule applies. -/
def stepS (s : SInst) : SInst := if (f s).1 then (f s).2 else s

/- One step, carrying the input along. -/
def pairStep (p : TBRDistanceInstance × SInst) : TBRDistanceInstance × SInst :=
  (p.1, stepS f p.2)

/- The input with its split instance. -/
def start (i : TBRDistanceInstance) : TBRDistanceInstance × SInst := (i, C.conv i)

/- Reduce more times than the input has taxa, then convert back. -/
def run (i : TBRDistanceInstance) : TBRDistanceInstance :=
  C.back ((pairStep f)^[(bitEncode (start C i)).length + 1] (start C i)).2

/- Answer "no" when the reduced instance is too large, else return it. -/
def finish (p : TBRDistanceInstance × TBRDistanceInstance) : Bool × Bool × TBRDistanceInstance :=
  if decide (p.2.1 + 8 ≤ 9 * p.1.2.2.2) then (false, false, p.2) else (true, false, p.2)

/- The kernelization algorithm. -/
def alg (i : TBRDistanceInstance) : Bool × Bool × TBRDistanceInstance :=
  finish (i, run C f i)

theorem pairStep_iterate (p : TBRDistanceInstance × SInst) (t : ℕ) :
    (pairStep f)^[t] p = (p.1, (stepS f)^[t] p.2) :=
  have h : Function.Semiconj (Prod.mk p.1) (stepS f) (pairStep f) := fun _ => rfl
  (h.iterate_right t p.2).symm

theorem polyRaw_finish : PolyRaw finish := by
  have hm : PolyRaw (fun p : TBRDistanceInstance × TBRDistanceInstance => p.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have h3 : PolyRaw (fun q : TBRDistanceInstance => q.2.2.2) :=
    PolyRaw.comp (f := fun q : TBRDistanceInstance => q.2) PolyRaw.snd
      (PolyRaw.comp (f := fun q : TreeData × TreeData × ℕ => q.2) PolyRaw.snd PolyRaw.snd)
  have hk : PolyRaw (fun p : TBRDistanceInstance × TBRDistanceInstance => p.1.2.2.2) :=
    PolyRaw.comp (f := fun p : TBRDistanceInstance × TBRDistanceInstance => p.1) PolyRaw.fst h3
  have hl : PolyRaw (fun p : TBRDistanceInstance × TBRDistanceInstance => p.2.1 + 8) :=
    PolyRaw.comp (f := fun p : TBRDistanceInstance × TBRDistanceInstance => (p.2.1, 8))
      (g := fun q : ℕ × ℕ => q.1 + q.2) (PolyRaw.pair hm (PolyRaw.const 8))
      BinaryNatArith.natAdd_raw
  have hr : PolyRaw (fun p : TBRDistanceInstance × TBRDistanceInstance => 9 * p.1.2.2.2) :=
    PolyRaw.comp (f := fun p : TBRDistanceInstance × TBRDistanceInstance => (9, p.1.2.2.2))
      (g := fun q : ℕ × ℕ => q.1 * q.2) (PolyRaw.pair (PolyRaw.const 9) hk)
      BinaryNatArith.natMul_raw
  have ht : PolyRaw (fun p : TBRDistanceInstance × TBRDistanceInstance =>
      decide (p.2.1 + 8 ≤ 9 * p.1.2.2.2)) :=
    PolyRaw.comp
      (f := fun p : TBRDistanceInstance × TBRDistanceInstance => (p.2.1 + 8, 9 * p.1.2.2.2))
      (g := fun q : ℕ × ℕ => decide (q.1 ≤ q.2)) (PolyRaw.pair hl hr) BinaryNatArith.natLe_raw
  exact PolyRaw.ite ht
    (PolyRaw.pair (PolyRaw.const false) (PolyRaw.pair (PolyRaw.const false) PolyRaw.snd))
    (PolyRaw.pair (PolyRaw.const true) (PolyRaw.pair (PolyRaw.const false) PolyRaw.snd))

variable {f} {ρ : Rule}

theorem isPolyTime_alg (hf : ρ.SImpl f) : IsPolyTime (alg C f) := by
  have hstep : IsPolyTime (stepS f) := PolyTime.ite (IsPolyTime.comp hf.isPolyTime PolyTime.fst)
    (IsPolyTime.comp hf.isPolyTime PolyTime.snd) PolyTime.polyId
  have hpair : IsPolyTime (pairStep f) :=
    PolyTime.pair PolyTime.fst (IsPolyTime.comp PolyTime.snd hstep)
  obtain ⟨c, hc⟩ := hf.size
  have hsz : ∀ p, (bitEncode (pairStep f p)).length ≤ (bitEncode p).length + c := by
    rintro ⟨i, s⟩
    simp only [pairStep, PolyTime.len_pair]
    have : (bitEncode (stepS f s)).length ≤ (bitEncode s).length + c := by
      unfold stepS
      split_ifs
      · exact hc s
      · omega
    omega
  have hiter := IsPolyTime.iterate hpair c hsz
  have hstart : IsPolyTime (start C) := PolyTime.pair PolyTime.polyId C.isPolyTime_conv
  have hrun : IsPolyTime (run C f) :=
    ((hstart.comp hiter).comp PolyTime.snd).comp C.isPolyTime_back
  exact (PolyTime.pair PolyTime.polyId hrun).comp polyRaw_finish.isPolyTime

theorem stepS_inv (hs : ρ.Sound) (hf : ρ.SImpl f) {s : SInst} {I : AbsInst} (hI : Rep s I) :
    ∃ J, Rep (stepS f s) J ∧ J.k ≤ I.k ∧
      (mafNumber J.T J.T' ≤ J.k ↔ mafNumber I.T I.T' ≤ I.k) ∧ (stepS f s = s ∨ J.m < I.m) := by
  unfold stepS
  split_ifs with h
  · obtain ⟨J, hr, hJ⟩ := hf.spec s I hI h
    obtain ⟨h1, h2, h3⟩ := hs I J hr
    exact ⟨J, hJ, h2, h3, Or.inr h1⟩
  · exact ⟨I, hI, le_rfl, Iff.rfl, Or.inl rfl⟩

theorem iterate_inv (hs : ρ.Sound) (hf : ρ.SImpl f) {s : SInst} {I : AbsInst} (hI : Rep s I)
    (t : ℕ) : ∃ J, Rep ((stepS f)^[t] s) J ∧ J.k ≤ I.k ∧
      (mafNumber J.T J.T' ≤ J.k ↔ mafNumber I.T I.T' ≤ I.k) ∧
      (stepS f ((stepS f)^[t] s) = (stepS f)^[t] s ∨ J.m + t ≤ I.m) := by
  induction t with
  | zero => exact ⟨I, hI, le_rfl, Iff.rfl, Or.inr (by simp)⟩
  | succ t ih =>
    obtain ⟨J, hJ, hk, hmaf, hfix⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases hfix with hfix | hfix
    · rw [hfix]
      exact ⟨J, hJ, hk, hmaf, Or.inl hfix⟩
    · obtain ⟨J', hJ', hk', hmaf', hfix'⟩ := stepS_inv hs hf hJ
      refine ⟨J', hJ', hk'.trans hk, hmaf'.trans hmaf, ?_⟩
      rcases hfix' with h | h
      · left
        rw [h, h]
      · right
        omega

theorem fixed_irred (hs : ρ.Sound) (hf : ρ.SImpl f) {s : SInst} {I : AbsInst} (hI : Rep s I)
    (hfix : stepS f s = s) : ∀ J, ¬ ρ I J := by
  intro J hJ
  have h1 := hf.applies s I hI ⟨J, hJ⟩
  obtain ⟨J', hr, hJ'⟩ := hf.spec s I hI h1
  have hlt := (hs I J' hr).1
  unfold stepS at hfix
  simp only [h1, ↓reduceIte] at hfix
  rw [hfix] at hJ'
  have e1 := hJ'.1
  have e2 := hI.1
  omega

theorem alg_correct (hs : ρ.Sound) (hb : ρ.KernelBound)
    (hf : ρ.SImpl f) {m : ℕ} {T T' : TreeData} (k : ℕ) (hT : IsPhyloTree m T)
    (hT' : IsPhyloTree m T') (hk : 2 ≤ k) :
    KernelOutputCorrect hT hT' k (alg C f (m, T, T', k)) := by
  have hg : Good (m, T, T', k) := ⟨hT, hT'⟩
  have hrep := C.conv_rep _ hg
  obtain ⟨J, hJ, hkJ, hmaf, hfix⟩ :=
    iterate_inv hs hf hrep ((bitEncode (start C (m, T, T', k))).length + 1)
  have hlen : m ≤ (bitEncode (start C (m, T, T', k))).length := by
    have h1 := taxa_le_length hg
    simp only [start, PolyTime.len_pair] at h1 ⊢
    omega
  have hfix' := hfix.resolve_right (by simp only [absOf] at *; omega)
  have hirr := fixed_irred hs hf hJ hfix'
  have hrun : run C f (m, T, T', k) = C.back ((stepS f)^[(bitEncode (start C (m, T, T', k))).length
      + 1] (C.conv (m, T, T', k))) := by
    simp only [run, pairStep_iterate, start]
  generalize (stepS f)^[(bitEncode (start C (m, T, T', k))).length + 1] (C.conv (m, T, T', k)) = s
    at hJ hfix' hrun
  obtain ⟨hgb, hrepb⟩ := C.back_rep s J hJ
  have hans0 : tbrDist (toTree hT) (toTree hT') ≤ k ↔
      mafNumber (absOf (m, T, T', k) hg).T (absOf (m, T, T', k) hg).T' ≤
        (absOf (m, T, T', k) hg).k := by
    rw [tbrDist_eq_mafNumber]
    rfl
  have hk' : J.k ≤ k := hkJ
  rw [show alg C f (m, T, T', k) = finish ((m, T, T', k), run C f (m, T, T', k)) from rfl, hrun]
  generalize hj : C.back s = j at hgb hrepb
  obtain ⟨m₁, T₁, T₁', k₁⟩ := j
  have hm₁ : m₁ = J.m := hrepb.1.symm.trans hJ.1
  have hk₁ : k₁ = J.k := hrepb.2.2.2.1.symm.trans hJ.2.2.2.1
  have hans1 : tbrDist (toTree hgb.1) (toTree hgb.2) ≤ k₁ ↔ mafNumber J.T J.T' ≤ J.k := by
    rw [tbrDist_eq_mafNumber]
    exact answer_iff_of_rep hrepb hJ
  by_cases hc : m₁ + 8 ≤ 9 * k
  · rw [show finish ((m, T, T', k), (m₁, T₁, T₁', k₁)) = (false, false, (m₁, T₁, T₁', k₁)) by
      simp [finish, hc]]
    exact ⟨hgb.1, hgb.2, by omega, hans0.trans (hmaf.symm.trans hans1.symm), by omega⟩
  · rw [show finish ((m, T, T', k), (m₁, T₁, T₁', k₁)) = (true, false, (m₁, T₁, T₁', k₁)) by
      simp [finish, hc]]
    change false = true ↔ tbrDist (toTree hT) (toTree hT') ≤ k
    refine ⟨fun h => absurd h Bool.false_ne_true, fun hd => ?_⟩
    have hb' := hb J hirr (hmaf.2 (hans0.1 hd))
    rcases le_max_iff.mp hb' with hb' | hb' <;> omega

end Algorithm

/-! ### The rules -/

/- **Cherry reduction.** Two taxa `x ≠ y` form a cherry of both trees; delete `x`. -/
def cherryRule : Rule := fun I J =>
  J.k = I.k ∧ ∃ x y : Fin I.m, x ≠ y ∧ {x, y} ∈ edgeSplits I.T ∧ {x, y} ∈ edgeSplits I.T' ∧
    ∃ e : Fin J.m ↪ Fin I.m, DeletesTo I.T x e J.T ∧ DeletesTo I.T' x e J.T'

/- **Chain reduction.** `[a₁, a₂, a₃, x]` is a chain of both trees (with possibly different
sides); delete `x`. (A longer common chain ends with such a chain.) -/
def chainRule : Rule := fun I J =>
  J.k = I.k ∧ ∃ (a₁ a₂ a₃ x : Fin I.m) (L L' : Finset (Fin I.m)),
    IsChain I.T L [a₁, a₂, a₃, x] ∧ IsChain I.T' L' [a₁, a₂, a₃, x] ∧
    ∃ e : Fin J.m ↪ Fin I.m, DeletesTo I.T x e J.T ∧ DeletesTo I.T' x e J.T'

/- The cherry reduction keeps the maximum agreement forest number. -/
theorem cherryRule_sound : cherryRule.Sound := by
  rintro I J ⟨hk, x, y, hxy, hK, hK', e, hd, hd'⟩
  have hm := card_add_one_of_deletesTo hd.1
  simp only [Fintype.card_fin] at hm
  have h1 := mafNumber_le_of_deletesTo hd hd'
  have h2 := mafNumber_le_of_cherry hd hd' hxy hK hK'
  refine ⟨by omega, hk.le, ?_⟩
  rw [hk]
  constructor <;> intro h <;> omega

/- From raw trees to their edge splits in canonical form. -/
def convI (i : TBRDistanceInstance) : SInst := (i.1, splitsOf i.2.1, splitsOf i.2.2.1, i.2.2.2)

theorem isPolyTime_convI : IsPolyTime convI := by
  have h1 : PolyRaw (fun i : TBRDistanceInstance => i.2.1) :=
    PolyRaw.comp (f := fun i : TBRDistanceInstance => i.2)
      (g := fun r : TreeData × TreeData × ℕ => r.1) PolyRaw.snd PolyRaw.fst
  have h2 : PolyRaw (fun i : TBRDistanceInstance => i.2.2.1) :=
    PolyRaw.comp (f := fun i : TBRDistanceInstance => i.2)
      (g := fun r : TreeData × TreeData × ℕ => r.2.1) PolyRaw.snd
      (PolyRaw.comp (f := fun r : TreeData × TreeData × ℕ => r.2)
        (g := fun r : TreeData × ℕ => r.1) PolyRaw.snd PolyRaw.fst)
  have h3 : PolyRaw (fun i : TBRDistanceInstance => i.2.2.2) :=
    PolyRaw.comp (f := fun i : TBRDistanceInstance => i.2)
      (g := fun r : TreeData × TreeData × ℕ => r.2.2) PolyRaw.snd
      (PolyRaw.comp (f := fun r : TreeData × TreeData × ℕ => r.2)
        (g := fun r : TreeData × ℕ => r.2) PolyRaw.snd PolyRaw.snd)
  exact (PolyRaw.pair PolyRaw.fst (PolyRaw.pair (PolyRaw.comp h1 polyRaw_splitsOf)
    (PolyRaw.pair (PolyRaw.comp h2 polyRaw_splitsOf) h3))).isPolyTime

theorem convI_rep (i : TBRDistanceInstance) (h : Good i) : Rep (convI i) (absOf i h) :=
  ⟨rfl, listsSplits_splitsOf h.1, listsSplits_splitsOf h.2, rfl, canon_splitsOf h.1,
    canon_splitsOf h.2⟩

/- From canonical split lists back to raw trees. -/
def backI (s : SInst) : TBRDistanceInstance :=
  (s.1, buildTree s.1 s.2.1, buildTree s.1 s.2.2.1, s.2.2.2)

theorem isPolyTime_backI : IsPolyTime backI := by
  have hb1 : PolyRaw (fun s : SInst => buildTree s.1 s.2.1) :=
    PolyRaw.comp (f := fun s : SInst => (s.1, s.2.1))
      (g := fun q : ℕ × List (List ℕ) => buildTree q.1 q.2)
      (PolyRaw.pair PolyRaw.fst polyRaw_s21) polyRaw_buildTree
  have hb2 : PolyRaw (fun s : SInst => buildTree s.1 s.2.2.1) :=
    PolyRaw.comp (f := fun s : SInst => (s.1, s.2.2.1))
      (g := fun q : ℕ × List (List ℕ) => buildTree q.1 q.2)
      (PolyRaw.pair PolyRaw.fst polyRaw_s221) polyRaw_buildTree
  exact (PolyRaw.pair PolyRaw.fst (PolyRaw.pair hb1 (PolyRaw.pair hb2 polyRaw_s222))).isPolyTime

/- Raw trees built back from the canonical splits of a pair of trees list the same splits. -/
theorem exists_back : ∃ back : SInst → TBRDistanceInstance, IsPolyTime back ∧
    ∀ s I, Rep s I → ∃ h : Good (back s), Rep s (absOf (back s) h) := by
  refine ⟨backI, isPolyTime_backI, ?_⟩
  rintro ⟨m, l, l', k⟩ ⟨m', T, T', k'⟩ ⟨hm, hl, hl', hk, hc, hc'⟩
  simp only at hm hl hl' hk hc hc'
  subst hm hk
  have hm0 : 0 < m := by
    obtain ⟨x⟩ := nonempty_taxa T
    exact Nat.pos_of_ne_zero fun h => (h ▸ x).elim0
  exact ⟨⟨isPhyloTree_buildTree hl hc hm0, isPhyloTree_buildTree hl' hc' hm0⟩, rfl,
    listsSplits_buildTree hl hc hm0, listsSplits_buildTree hl' hc' hm0, rfl, hc, hc'⟩

theorem nonempty_converters : Nonempty Converters := by
  obtain ⟨back, hb, hspec⟩ := exists_back
  exact ⟨⟨convI, back, isPolyTime_convI, hb, convI_rep, hspec⟩⟩

theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    ((p.succAbove j : Fin (n + 1)) : ℕ) = if (j : ℕ) < p then (j : ℕ) else (j : ℕ) + 1 := by
  by_cases h : (j : ℕ) < p
  · rw [Fin.succAbove_of_castSucc_lt p j (by simpa [Fin.lt_def] using h)]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc p j (by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
    simp [h]

theorem mem_finsetOf_delList {n : ℕ} (p : Fin (n + 1)) (S : List ℕ) (j : Fin n) :
    j ∈ finsetOf n (delList p S) ↔ ((p.succAbove j : Fin (n + 1)) : ℕ) ∈ S := by
  rw [mem_finsetOf, mem_delList, val_succAbove]
  constructor
  · rintro ⟨w, hw, hwp, hj⟩
    by_cases h : w < p
    · simp only [h, ↓reduceIte] at hj
      have hj' : (j : ℕ) < p := by omega
      simp only [hj', ↓reduceIte]
      rw [hj]
      exact hw
    · simp only [h, ↓reduceIte] at hj
      have hj' : ¬ (j : ℕ) < p := by omega
      simp only [hj', ↓reduceIte, show (j : ℕ) + 1 = w by omega]
      exact hw
  · intro h
    refine ⟨_, h, ?_, ?_⟩
    · split_ifs with h' <;> omega
    · by_cases h' : (j : ℕ) < p
      · simp [h']
      · have h'' : ¬ (j : ℕ) + 1 < p := by omega
        simp only [h', h'', ↓reduceIte]
        omega

theorem map_finsetOf_delList {n : ℕ} (p : Fin (n + 1)) (S : List ℕ) :
    (finsetOf n (delList p S)).map p.succAboveEmb = (finsetOf (n + 1) S).erase p := by
  ext z
  simp only [Finset.mem_map, Fin.coe_succAboveEmb, Finset.mem_erase, mem_finsetOf_delList]
  rw [mem_finsetOf]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Fin.succAbove_ne p j, hj⟩
  · rintro ⟨hz, hzS⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hz
    exact ⟨j, hzS, rfl⟩

theorem canon_delList {n : ℕ} (p : Fin (n + 1)) {S : List ℕ}
    (hS : S.Pairwise (· < ·) ∧ ∀ z ∈ S, z < n + 1) :
    (delList p S).Pairwise (· < ·) ∧ ∀ z ∈ delList p S, z < n := by
  have hg : ∀ w ∈ S, w ≠ p → (if w < p then w else w - 1) < n := by
    intro w hw hwp
    have := hS.2 w hw
    have := p.isLt
    split_ifs <;> omega
  refine ⟨?_, fun z hz => ?_⟩
  · unfold delList
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => by split_ifs <;> simp, ?_⟩
    refine hS.1.imp_of_mem fun {a b} _ _ hab => ?_
    intro u hu v hv
    split_ifs at hu hv <;> simp_all <;> omega
  · obtain ⟨w, hw, hwp, rfl⟩ := mem_delList.mp hz
    exact hg w hw hwp

theorem mem_delSplits {m x : ℕ} {l : List (List ℕ)} {S₁ : List ℕ} :
    S₁ ∈ delSplits m x l ↔
      ∃ S ∈ l, S₁ = delList x S ∧ S₁.length ≠ 0 ∧ S₁.length ≠ m - 1 := by
  simp only [delSplits, List.mem_flatMap]
  constructor
  · rintro ⟨S, hS, h⟩
    split_ifs at h with hc
    · simp at h
    · rw [List.mem_singleton] at h
      subst h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      exact ⟨S, hS, rfl, hc⟩
  · rintro ⟨S, hS, rfl, h1, h2⟩
    refine ⟨S, hS, ?_⟩
    rw [ite_eq_right (by simp [h1, h2])]
    exact List.mem_singleton_self _

/-! ### The cherry rule on split instances -/

theorem cherryXs_spec {l l' : List (List ℕ)} (h : cherryXs l l' ≠ []) :
    ∃ S ∈ l, S ∈ l' ∧ S.length = 2 ∧ cherryXs l l' = S.take 1 := by
  unfold cherryXs at h ⊢
  generalize hL : (l.flatMap fun S => if decide (S.length = 2) && memL S l' then [S] else []) = L
    at h ⊢
  cases L with
  | nil => simp at h
  | cons S L =>
    have hS : S ∈ l.flatMap fun S => if decide (S.length = 2) && memL S l' then [S] else [] := by
      rw [hL]
      exact List.mem_cons_self
    simp only [List.mem_flatMap] at hS
    obtain ⟨S', hS', hm⟩ := hS
    split_ifs at hm with hc
    · rw [List.mem_singleton] at hm
      subst hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, memL_iff] at hc
      exact ⟨S, hS', hc.2, hc.1, by simp⟩
    · simp at hm

theorem cherryXs_ne_nil {l l' : List (List ℕ)} {S : List ℕ} (hS : S ∈ l) (hS' : S ∈ l')
    (h2 : S.length = 2) : cherryXs l l' ≠ [] := by
  unfold cherryXs
  have hall : ∀ S₀ ∈ (l.flatMap fun S => if decide (S.length = 2) && memL S l' then [S] else []),
      S₀.length = 2 := by
    intro S₀ h0
    simp only [List.mem_flatMap] at h0
    obtain ⟨S', -, hm⟩ := h0
    split_ifs at hm with hc
    · rw [List.mem_singleton] at hm
      subst hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1
    · simp at hm
  have hmem : S ∈ l.flatMap fun S => if decide (S.length = 2) && memL S l' then [S] else [] := by
    simp only [List.mem_flatMap]
    exact ⟨S, hS, by simp [h2, (memL_iff S l').mpr hS']⟩
  generalize (l.flatMap fun S => if decide (S.length = 2) && memL S l' then [S] else []) = L
    at hmem hall
  cases L with
  | nil => simp at hmem
  | cons S₀ L =>
    have h0 := hall S₀ List.mem_cons_self
    match S₀, h0 with
    | [_, _], _ => simp

/- The cherry reduction runs in polynomial time on split instances. -/
theorem cherryRule_simpl : ∃ f, cherryRule.SImpl f := by
  refine ⟨cherryStep, ⟨polyRaw_cherryStep.isPolyTime, ⟨0, fun s => by
    simpa using len_cherryStep_le s⟩, ?_, ?_⟩⟩
  · rintro ⟨m, l, l', k⟩ ⟨m', T, T', k'⟩ hI ⟨J, -, x, y, hxy, hK, hK', -⟩
    obtain ⟨hm, hl, hl', -, hc, hc'⟩ := hI
    simp only at hm hl hl' hc hc'
    subst hm
    -- the cherry as a canonical list
    let a := min (x : ℕ) y
    let b := max (x : ℕ) y
    have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
    have hab : a < b := by simp only [a, b]; omega
    have hcanon : [a, b].Pairwise (· < ·) ∧ ∀ z ∈ [a, b], z < m := by
      refine ⟨by simp [hab], ?_⟩
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact lt_of_le_of_lt (min_le_left _ _) x.isLt
      · exact max_lt x.isLt y.isLt
    have hset : finsetOf m [a, b] = {x, y} := by
      ext z
      simp only [mem_finsetOf, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
      omega
    obtain ⟨S, hS, hSe⟩ := (hl {x, y}).1 hK
    obtain ⟨S', hS', hSe'⟩ := (hl' {x, y}).1 hK'
    have e1 : S = [a, b] := eq_of_finsetOf_eq (hc S hS) hcanon (hSe.trans hset.symm)
    have e2 : S' = [a, b] := eq_of_finsetOf_eq (hc' S' hS') hcanon (hSe'.trans hset.symm)
    subst e1 e2
    have hne := cherryXs_ne_nil hS hS' rfl
    unfold cherryStep
    simp only
    simp only [show ¬ (cherryXs l l').length = 0 from
        fun h => hne (List.eq_nil_of_length_eq_zero h),
      decide_false, Bool.false_eq_true, ↓reduceIte]
  · rintro ⟨m, l, l', k⟩ ⟨m', T, T', k'⟩ hI h1
    obtain ⟨hm, hl, hl', hk, hc, hc'⟩ := hI
    simp only at hm hl hl' hk hc hc'
    subst hm hk
    have hne : cherryXs l l' ≠ [] := by
      intro h
      unfold cherryStep at h1
      simp [h] at h1
    obtain ⟨S, hS, hS', h2, hxs⟩ := cherryXs_spec hne
    obtain ⟨a, b, rfl⟩ : ∃ a b, S = [a, b] := by
      match S, h2 with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have hcan := hc _ hS
    have hab : a < b := by simpa using hcan.1
    have ha : a < m := hcan.2 a (by simp)
    have hb : b < m := hcan.2 b (by simp)
    -- the split {a, b} of both trees
    have hset : finsetOf m [a, b] = {⟨a, ha⟩, ⟨b, hb⟩} := by
      ext z
      simp only [mem_finsetOf, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have hK : ({⟨a, ha⟩, ⟨b, hb⟩} : Finset (Fin m)) ∈ edgeSplits T :=
      (hl _).2 ⟨_, hS, hset⟩
    have hK' : ({⟨a, ha⟩, ⟨b, hb⟩} : Finset (Fin m)) ∈ edgeSplits T' :=
      (hl' _).2 ⟨_, hS', hset⟩
    -- at least three taxa
    have hm3 : 3 ≤ m := by
      obtain ⟨z, hz⟩ := compl_nonempty_of_mem_edgeSplits hK
      have hcard := Finset.card_le_univ (insert z ({⟨a, ha⟩, ⟨b, hb⟩} : Finset (Fin m)))
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hz), Finset.card_pair
        (fun h => by simp [Fin.ext_iff] at h; omega), Fintype.card_fin] at hcard
      omega
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    set p : Fin (n + 1) := ⟨a, ha⟩ with hp
    have hx : ∀ z, z ≠ p ↔ ∃ j, p.succAboveEmb j = z := fun z => by
      simp only [Fin.coe_succAboveEmb, Fin.exists_succAbove_eq_iff]
    have hn : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    obtain ⟨T₁, hd⟩ := exists_deletesTo T hx hn
    obtain ⟨T₁', hd'⟩ := exists_deletesTo T' hx hn
    have hout : (cherryStep (n + 1, l, l', k)).2 =
        (n, delSplits (n + 1) (p : ℕ) l, delSplits (n + 1) (p : ℕ) l', k) := by
      unfold cherryStep
      simp only [hxs, List.take, List.length_cons, List.length_nil, zero_add,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Nat.add_sub_cancel]
      rfl
    -- the reduced splits
    have hlists : ∀ {L : List (List ℕ)} {U : UnrootedBinaryTree (Fin (n + 1))}
        {U₁ : UnrootedBinaryTree (Fin n)}, ListsSplits L U → Canon (n + 1) L →
        DeletesTo U p p.succAboveEmb U₁ → ListsSplits (delSplits (n + 1) (p : ℕ) L) U₁ ∧
          Canon n (delSplits (n + 1) (p : ℕ) L) := by
      intro L U U₁ hL hcL hdU
      refine ⟨fun A => ?_, fun S₁ hS₁ => ?_⟩
      · rw [hdU.2 A]
        constructor
        · rintro ⟨hA, hAc, C, hC, hAC⟩
          obtain ⟨S, hS, rfl⟩ := (hL C).1 hC
          have hcS := canon_delList p (hcL S hS)
          have hA' : finsetOf n (delList (p : ℕ) S) = A := by
            apply Finset.map_injective p.succAboveEmb
            rw [hAC]
            exact map_finsetOf_delList p S
          refine ⟨delList (p : ℕ) S, mem_delSplits.mpr ⟨S, hS, rfl, ?_, ?_⟩, hA'⟩
          · rw [← card_finsetOf hcS, hA']
            exact Finset.card_ne_zero.mpr hA
          · rw [← card_finsetOf hcS, hA', Nat.add_sub_cancel]
            intro h
            obtain ⟨z, hz⟩ := hAc
            exact Finset.mem_compl.mp hz (Finset.eq_univ_of_card A (by simpa using h) ▸
              Finset.mem_univ z)
        · rintro ⟨S₁, hS₁, rfl⟩
          obtain ⟨S, hS, rfl, h1, h2⟩ := mem_delSplits.mp hS₁
          have hcS := canon_delList p (hcL S hS)
          refine ⟨?_, ?_, finsetOf (n + 1) S, (hL _).2 ⟨S, hS, rfl⟩, map_finsetOf_delList p S⟩
          · exact Finset.card_pos.mp (by rw [card_finsetOf hcS]; omega)
          · rw [Finset.compl_eq_univ_sdiff]
            apply Finset.sdiff_nonempty.mpr
            intro h
            have h3 := Finset.card_le_card h
            have h4 := Finset.card_le_univ (finsetOf n (delList (p : ℕ) S))
            rw [Finset.card_univ, Fintype.card_fin, card_finsetOf hcS] at h3
            rw [Fintype.card_fin, card_finsetOf hcS] at h4
            omega
      · obtain ⟨S, hS, rfl, -, -⟩ := mem_delSplits.mp hS₁
        exact canon_delList p (hcL S hS)
    obtain ⟨hL₁, hc₁⟩ := hlists hl hc hd
    obtain ⟨hL₁', hc₁'⟩ := hlists hl' hc' hd'
    refine ⟨⟨n, T₁, T₁', k⟩, ⟨rfl, p, ⟨b, hb⟩, ?_, ?_, ?_, p.succAboveEmb, hd, hd'⟩, ?_⟩
    · simp only [hp, ne_eq, Fin.mk.injEq]
      omega
    · exact hK
    · exact hK'
    · rw [hout]
      exact ⟨rfl, hL₁, hL₁', rfl, hc₁, hc₁'⟩

/-! ### Deleting a listed taxon from a split instance -/

theorem listsSplits_delSplits {n : ℕ} {L : List (List ℕ)} {U : UnrootedBinaryTree (Fin (n + 1))}
    {U₁ : UnrootedBinaryTree (Fin n)} (p : Fin (n + 1)) (hL : ListsSplits L U)
    (hcL : Canon (n + 1) L) (hdU : DeletesTo U p p.succAboveEmb U₁) :
    ListsSplits (delSplits (n + 1) (p : ℕ) L) U₁ ∧ Canon n (delSplits (n + 1) (p : ℕ) L) := by
  refine ⟨fun A => ?_, fun S₁ hS₁ => ?_⟩
  · rw [hdU.2 A]
    constructor
    · rintro ⟨hA, hAc, C, hC, hAC⟩
      obtain ⟨S, hS, rfl⟩ := (hL C).1 hC
      have hcS := canon_delList p (hcL S hS)
      have hA' : finsetOf n (delList (p : ℕ) S) = A := by
        apply Finset.map_injective p.succAboveEmb
        rw [hAC]
        exact map_finsetOf_delList p S
      refine ⟨delList (p : ℕ) S, mem_delSplits.mpr ⟨S, hS, rfl, ?_, ?_⟩, hA'⟩
      · rw [← card_finsetOf hcS, hA']
        exact Finset.card_ne_zero.mpr hA
      · rw [← card_finsetOf hcS, hA', Nat.add_sub_cancel]
        intro h
        obtain ⟨z, hz⟩ := hAc
        exact Finset.mem_compl.mp hz (Finset.eq_univ_of_card A (by simpa using h) ▸
          Finset.mem_univ z)
    · rintro ⟨S₁, hS₁, rfl⟩
      obtain ⟨S, hS, rfl, h1, h2⟩ := mem_delSplits.mp hS₁
      have hcS := canon_delList p (hcL S hS)
      refine ⟨?_, ?_, finsetOf (n + 1) S, (hL _).2 ⟨S, hS, rfl⟩, map_finsetOf_delList p S⟩
      · exact Finset.card_pos.mp (by rw [card_finsetOf hcS]; omega)
      · rw [Finset.compl_eq_univ_sdiff]
        apply Finset.sdiff_nonempty.mpr
        intro h
        have h3 := Finset.card_le_card h
        have h4 := Finset.card_le_univ (finsetOf n (delList (p : ℕ) S))
        rw [Finset.card_univ, Fintype.card_fin, card_finsetOf hcS] at h3
        rw [Fintype.card_fin, card_finsetOf hcS] at h4
        omega
  · obtain ⟨S, hS, rfl, -, -⟩ := mem_delSplits.mp hS₁
    exact canon_delList p (hcL S hS)

/- Deleting a taxon `x` (with at least three taxa) from a split instance lists a reduced
instance whose trees are those of `I` with `x` deleted. -/
theorem delStep_rep {s : SInst} {I : AbsInst} (hI : Rep s I) {x : ℕ} (hx : x < I.m)
    (h3 : 3 ≤ I.m) : (delStep [x] s).1 = true ∧ ∃ J : AbsInst, J.k = I.k ∧
      ∃ e : Fin J.m ↪ Fin I.m, DeletesTo I.T ⟨x, hx⟩ e J.T ∧ DeletesTo I.T' ⟨x, hx⟩ e J.T' ∧
        Rep (delStep [x] s).2 J := by
  obtain ⟨m, l, l', k⟩ := s
  obtain ⟨m', T, T', k'⟩ := I
  obtain ⟨hm, hl, hl', hk, hc, hc'⟩ := hI
  simp only at hm hl hl' hk hc hc' hx h3 ⊢
  subst hm hk
  refine ⟨by simp [delStep], ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set p : Fin (n + 1) := ⟨x, hx⟩ with hp
  have hxe : ∀ z, z ≠ p ↔ ∃ j, p.succAboveEmb j = z := fun z => by
    simp only [Fin.coe_succAboveEmb, Fin.exists_succAbove_eq_iff]
  have hn : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨T₁, hd⟩ := exists_deletesTo T hxe hn
  obtain ⟨T₁', hd'⟩ := exists_deletesTo T' hxe hn
  obtain ⟨hL₁, hc₁⟩ := listsSplits_delSplits p hl hc hd
  obtain ⟨hL₁', hc₁'⟩ := listsSplits_delSplits p hl' hc' hd'
  refine ⟨⟨n, T₁, T₁', k⟩, rfl, p.succAboveEmb, hd, hd', ?_⟩
  have hout : (delStep [x] (n + 1, l, l', k)).2 =
      (n, delSplits (n + 1) (p : ℕ) l, delSplits (n + 1) (p : ℕ) l', k) := by
    simp [delStep, hp]
  rw [hout]
  exact ⟨rfl, hL₁, hL₁', rfl, hc₁, hc₁'⟩

/-! ### Chains in split lists -/

theorem flatMap_filter_eq (p : ℕ → Bool) (S : List ℕ) :
    (S.flatMap fun z => if p z then [z] else []) = S.filter p := by
  induction S with
  | nil => rfl
  | cons z S ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    split_ifs <;> simp

theorem mem_insL {a z : ℕ} {S : List ℕ} (ha : a ∉ S) : z ∈ insL a S ↔ z = a ∨ z ∈ S := by
  unfold insL
  rw [flatMap_filter_eq, flatMap_filter_eq]
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_cons]
  constructor
  · rintro (⟨h, -⟩ | rfl | ⟨h, -⟩)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inr (Or.inl rfl)
    · have : z ≠ a := fun e => ha (e ▸ h)
      rcases Nat.lt_or_gt_of_ne this with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr ⟨h, h'⟩)

theorem canon_insL {m a : ℕ} {S : List ℕ} (hS : S.Pairwise (· < ·) ∧ ∀ z ∈ S, z < m)
    (ham : a < m) (ha : a ∉ S) : (insL a S).Pairwise (· < ·) ∧ ∀ z ∈ insL a S, z < m := by
  refine ⟨?_, fun z hz => ?_⟩
  · unfold insL
    rw [flatMap_filter_eq, flatMap_filter_eq, List.pairwise_append, List.pairwise_cons]
    refine ⟨hS.1.filter _, ⟨fun z hz => ?_, hS.1.filter _⟩, fun x hx y hy => ?_⟩
    · simpa using (List.mem_filter.mp hz).2
    · have hx' : x < a := by simpa using (List.mem_filter.mp hx).2
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx'
      · have : a < y := by simpa using (List.mem_filter.mp hy).2
        omega
  · rcases (mem_insL ha).mp hz with rfl | h
    · exact ham
    · exact hS.2 z h

theorem finsetOf_insL {m a : ℕ} {S : List ℕ} (ham : a < m) (ha : a ∉ S) :
    finsetOf m (insL a S) = insert ⟨a, ham⟩ (finsetOf m S) := by
  ext i
  rw [mem_finsetOf, mem_insL ha, Finset.mem_insert, mem_finsetOf, Fin.ext_iff]

section ChainLists

variable {m : ℕ} {T : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l T) (hc : Canon m l)
include hl hc

theorem memL_iff_mem_edgeSplits {S : List ℕ} (hS : S.Pairwise (· < ·) ∧ ∀ z ∈ S, z < m) :
    memL S l = true ↔ finsetOf m S ∈ edgeSplits T := by
  rw [memL_iff]
  constructor
  · intro h
    exact (hl _).2 ⟨S, h, rfl⟩
  · intro h
    obtain ⟨S', hS', he⟩ := (hl _).1 h
    rwa [← eq_of_finsetOf_eq (hc S' hS') hS he]

theorem okL_iff {S : List ℕ} (hS : S.Pairwise (· < ·) ∧ ∀ z ∈ S, z < m) :
    okL m l S = true ↔ ((finsetOf m S).Nonempty → (finsetOf m S)ᶜ.Nonempty →
      finsetOf m S ∈ edgeSplits T) := by
  have hcard := card_finsetOf hS
  simp only [okL, Bool.or_eq_true, decide_eq_true_eq, memL_iff_mem_edgeSplits hl hc hS]
  constructor
  · rintro ((h | h) | h) hne hc'
    · rw [← hcard, Finset.card_eq_zero] at h
      rw [h] at hne
      exact absurd hne Finset.not_nonempty_empty
    · rw [← hcard] at h
      have : finsetOf m S = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h)
      rw [this, Finset.compl_univ] at hc'
      exact absurd hc' Finset.not_nonempty_empty
    · exact h
  · intro h
    by_cases h0 : S.length = 0
    · exact Or.inl (Or.inl h0)
    by_cases hm : S.length = m
    · exact Or.inl (Or.inr hm)
    refine Or.inr (h ?_ ?_)
    · exact Finset.card_pos.mp (by omega)
    · rw [Finset.compl_eq_univ_sdiff]
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_univ (finsetOf m S)
      rw [Fintype.card_fin] at this
      omega

end ChainLists

section ChainLists2

variable {m : ℕ} {T : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l T) (hc : Canon m l)
include hl hc

theorem chainAt_iff {L : List ℕ} (hL : L.Pairwise (· < ·) ∧ ∀ z ∈ L, z < m) (a₁ a₂ a₃ a₄ : ℕ) :
    chainAt m l L a₁ a₂ a₃ a₄ = true ↔ ∃ (h1 : a₁ < m) (h2 : a₂ < m) (h3 : a₃ < m)
      (h4 : a₄ < m), IsChain T (finsetOf m L) [⟨a₁, h1⟩, ⟨a₂, h2⟩, ⟨a₃, h3⟩, ⟨a₄, h4⟩] := by
  have hmemN : ∀ a, memN a L = false ↔ a ∉ L := fun a => by
    rw [← memN_iff]
    cases memN a L <;> simp
  -- the conditions in list form, once the taxa are known distinct and off the side
  have key : ∀ (h1 : a₁ < m) (h2 : a₂ < m) (h3 : a₃ < m) (h4 : a₄ < m), a₁ ≠ a₂ → a₁ ≠ a₃ →
      a₁ ≠ a₄ → a₂ ≠ a₃ → a₂ ≠ a₄ → a₃ ≠ a₄ → a₁ ∉ L → a₂ ∉ L → a₃ ∉ L → a₄ ∉ L →
      ((okL m l L = true ∧ okL m l (insL a₁ L) = true ∧ okL m l (insL a₂ (insL a₁ L)) = true ∧
        okL m l (insL a₃ (insL a₂ (insL a₁ L))) = true ∧
        okL m l (insL a₄ (insL a₃ (insL a₂ (insL a₁ L)))) = true) ↔
      IsChain T (finsetOf m L) [⟨a₁, h1⟩, ⟨a₂, h2⟩, ⟨a₃, h3⟩, ⟨a₄, h4⟩]) := by
    intro h1 h2 h3 h4 n12 n13 n14 n23 n24 n34 l1 l2 l3 l4
    have c1 := canon_insL hL h1 l1
    have m2 : a₂ ∉ insL a₁ L := fun h => ((mem_insL l1).mp h).elim n12.symm l2
    have c2 := canon_insL c1 h2 m2
    have m3 : a₃ ∉ insL a₂ (insL a₁ L) := fun h => ((mem_insL m2).mp h).elim n23.symm
      (fun h => ((mem_insL l1).mp h).elim n13.symm l3)
    have c3 := canon_insL c2 h3 m3
    have m4 : a₄ ∉ insL a₃ (insL a₂ (insL a₁ L)) := fun h => ((mem_insL m3).mp h).elim
      n34.symm (fun h => ((mem_insL m2).mp h).elim n24.symm
        (fun h => ((mem_insL l1).mp h).elim n14.symm l4))
    have c4 := canon_insL c3 h4 m4
    rw [isChain_four_iff, okL_iff hl hc hL, okL_iff hl hc c1, okL_iff hl hc c2,
      okL_iff hl hc c3, okL_iff hl hc c4, finsetOf_insL h4 m4, finsetOf_insL h3 m3,
      finsetOf_insL h2 m2, finsetOf_insL h1 l1]
    have hnd : [(⟨a₁, h1⟩ : Fin m), ⟨a₂, h2⟩, ⟨a₃, h3⟩, ⟨a₄, h4⟩].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_or, Fin.mk.injEq]
      tauto
    have hn : ∀ {a : ℕ} (ha : a < m), a ∉ L → (⟨a, ha⟩ : Fin m) ∉ finsetOf m L :=
      fun ha h h' => h (mem_finsetOf.mp h')
    simp only [ChainCond]
    exact ⟨fun h => ⟨hnd, hn h1 l1, hn h2 l2, hn h3 l3, hn h4 l4, h⟩,
      fun h => h.2.2.2.2.2⟩
  constructor
  · intro h
    simp only [chainAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hmemN,
      decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, n12⟩, n13⟩, n14⟩, n23⟩, n24⟩, n34⟩, l1⟩, l2⟩,
      l3⟩, l4⟩, o0⟩, o1⟩, o2⟩, o3⟩, o4⟩ := h
    exact ⟨h1, h2, h3, h4, (key h1 h2 h3 h4 n12 n13 n14 n23 n24 n34 l1 l2 l3 l4).mp
      ⟨o0, o1, o2, o3, o4⟩⟩
  · rintro ⟨h1, h2, h3, h4, hch⟩
    have hch' := (isChain_four_iff T _ _ _ _ _).mp hch
    obtain ⟨hnd, l1, l2, l3, l4, -⟩ := hch'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, Fin.mk.injEq] at hnd
    obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34, -⟩ := hnd
    have l1' : a₁ ∉ L := fun h => l1 (mem_finsetOf.mpr h)
    have l2' : a₂ ∉ L := fun h => l2 (mem_finsetOf.mpr h)
    have l3' : a₃ ∉ L := fun h => l3 (mem_finsetOf.mpr h)
    have l4' : a₄ ∉ L := fun h => l4 (mem_finsetOf.mpr h)
    obtain ⟨o0, o1, o2, o3, o4⟩ :=
      (key h1 h2 h3 h4 n12 n13 n14 n23 n24 n34 l1' l2' l3' l4').mpr hch
    simp only [chainAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hmemN,
      decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, n12⟩, n13⟩, n14⟩, n23⟩, n24⟩, n34⟩, l1'⟩, l2'⟩,
      l3'⟩, l4'⟩, o0⟩, o1⟩, o2⟩, o3⟩, o4⟩

end ChainLists2

section ChainLists3

variable {m : ℕ} {T : UnrootedBinaryTree (Fin m)} {l : List (List ℕ)}
variable (hl : ListsSplits l T) (hc : Canon m l)
include hl hc

theorem chainOK_iff (a₁ a₂ a₃ a₄ : ℕ) : chainOK m l a₁ a₂ a₃ a₄ = true ↔
    ∃ (h1 : a₁ < m) (h2 : a₂ < m) (h3 : a₃ < m) (h4 : a₄ < m) (Lf : Finset (Fin m)),
      IsChain T Lf [⟨a₁, h1⟩, ⟨a₂, h2⟩, ⟨a₃, h3⟩, ⟨a₄, h4⟩] := by
  have hnil : ([] : List ℕ).Pairwise (· < ·) ∧ ∀ z ∈ ([] : List ℕ), z < m := by simp
  have hfnil : finsetOf m [] = ∅ := by
    ext i
    simp [mem_finsetOf]
  constructor
  · intro h
    simp only [chainOK, Bool.or_eq_true, decide_eq_true_eq, List.length_pos_iff, ne_eq,
      List.flatMap_eq_nil_iff, ite_eq_right_iff, reduceCtorEq, imp_false, not_forall,
      not_not] at h
    rcases h with h | ⟨L, hL, hch⟩
    · obtain ⟨h1, h2, h3, h4, hch⟩ := (chainAt_iff hl hc hnil a₁ a₂ a₃ a₄).mp h
      exact ⟨h1, h2, h3, h4, _, hch⟩
    · obtain ⟨h1, h2, h3, h4, hch⟩ := (chainAt_iff hl hc (hc L hL) a₁ a₂ a₃ a₄).mp hch
      exact ⟨h1, h2, h3, h4, _, hch⟩
  · rintro ⟨h1, h2, h3, h4, Lf, hch⟩
    simp only [chainOK, Bool.or_eq_true, decide_eq_true_eq, List.length_pos_iff, ne_eq,
      List.flatMap_eq_nil_iff, ite_eq_right_iff, reduceCtorEq, imp_false, not_forall,
      not_not]
    by_cases hLf : Lf = ∅
    · subst hLf
      left
      rw [← hfnil] at hch
      exact (chainAt_iff hl hc hnil a₁ a₂ a₃ a₄).mpr ⟨h1, h2, h3, h4, hch⟩
    · right
      have hch' := (isChain_four_iff T _ _ _ _ _).mp hch
      obtain ⟨-, hx1, -, -, -, hc0, -⟩ := hch'
      have hmem : Lf ∈ edgeSplits T := hc0 (Finset.nonempty_iff_ne_empty.mpr hLf)
        ⟨_, Finset.mem_compl.mpr hx1⟩
      obtain ⟨L, hL, rfl⟩ := (hl Lf).1 hmem
      exact ⟨L, hL, (chainAt_iff hl hc (hc L hL) a₁ a₂ a₃ a₄).mpr ⟨h1, h2, h3, h4, hch⟩⟩

end ChainLists3

theorem mem_quads {R : List ℕ} {a b c d : ℕ} :
    (a, b, c, d) ∈ quads R ↔ a ∈ R ∧ b ∈ R ∧ c ∈ R ∧ d ∈ R := by
  simp [quads]

theorem chainXs_spec {m : ℕ} {l l' : List (List ℕ)} (h : chainXs m l l' ≠ []) :
    ∃ a₁ a₂ a₃ a₄, chainTest ((m, l, l'), (a₁, a₂, a₃, a₄)) = true ∧ chainXs m l l' = [a₄] := by
  unfold chainXs at h ⊢
  generalize hL : ((quads (List.range (l.length + 1))).flatMap fun q =>
    if chainTest ((m, l, l'), q) then [q.2.2.2] else []) = L at h ⊢
  cases L with
  | nil => simp at h
  | cons x L =>
    have hx : x ∈ (quads (List.range (l.length + 1))).flatMap fun q =>
        if chainTest ((m, l, l'), q) then [q.2.2.2] else [] := by
      rw [hL]
      exact List.mem_cons_self
    obtain ⟨⟨a₁, a₂, a₃, a₄⟩, -, hq⟩ := List.mem_flatMap.mp hx
    split_ifs at hq with ht
    · rw [List.mem_singleton] at hq
      refine ⟨a₁, a₂, a₃, a₄, ht, ?_⟩
      rw [hq]
      simp
    · simp at hq

theorem chainXs_ne_nil {m : ℕ} {l l' : List (List ℕ)} {a₁ a₂ a₃ a₄ : ℕ}
    (h : chainTest ((m, l, l'), (a₁, a₂, a₃, a₄)) = true) (h1 : a₁ ≤ l.length)
    (h2 : a₂ ≤ l.length) (h3 : a₃ ≤ l.length) (h4 : a₄ ≤ l.length) : chainXs m l l' ≠ [] := by
  unfold chainXs
  have hmem : a₄ ∈ (quads (List.range (l.length + 1))).flatMap fun q =>
      if chainTest ((m, l, l'), q) then [q.2.2.2] else [] := by
    refine List.mem_flatMap.mpr ⟨(a₁, a₂, a₃, a₄), mem_quads.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact List.mem_range.mpr (by omega)
    · exact List.mem_range.mpr (by omega)
    · exact List.mem_range.mpr (by omega)
    · exact List.mem_range.mpr (by omega)
    · simp [h]
  generalize ((quads (List.range (l.length + 1))).flatMap fun q =>
    if chainTest ((m, l, l'), q) then [q.2.2.2] else []) = L at hmem
  cases L with
  | nil => simp at hmem
  | cons x L => simp

/- The chain reduction runs in polynomial time on split instances. -/
theorem chainRule_simpl : ∃ f, chainRule.SImpl f := by
  refine ⟨chainStep, ⟨polyRaw_chainStep.isPolyTime, ⟨0, fun s => by
    change (bitEncode (delStep (chainXs s.1 s.2.1 s.2.2.1) s).2).length ≤ _ + 0
    exact len_delStep_le (length_chainXs_le _ _ _) s⟩, ?_, ?_⟩⟩
  · rintro ⟨m, l, l', k⟩ ⟨m', T, T', k'⟩ hI ⟨J, -, a₁, a₂, a₃, x, L, L', hch, hch', -⟩
    obtain ⟨hm, hl, hl', -, hc, hc'⟩ := hI
    simp only at hm hl hl' hc hc'
    subst hm
    have b1 : (a₁ : ℕ) < m := a₁.isLt
    have b2 : (a₂ : ℕ) < m := a₂.isLt
    have b3 : (a₃ : ℕ) < m := a₃.isLt
    have b4 : (x : ℕ) < m := x.isLt
    have hm0 : 0 < m := by omega
    have o1 := (chainOK_iff hl hc a₁ a₂ a₃ x).mpr ⟨a₁.isLt, a₂.isLt, a₃.isLt, x.isLt, L, hch⟩
    have o2 := (chainOK_iff hl' hc' a₁ a₂ a₃ x).mpr ⟨a₁.isLt, a₂.isLt, a₃.isLt, x.isLt, L', hch'⟩
    have ht : chainTest ((m, l, l'), ((a₁ : ℕ), (a₂ : ℕ), (a₃ : ℕ), (x : ℕ))) = true := by
      simp only [chainTest, o1, o2, Bool.and_self]
    have hlen := m_le_length hl hc
    have hne := chainXs_ne_nil ht (by omega) (by omega) (by omega) (by omega)
    change (delStep (chainXs m l l') (m, l, l', k)).1 = true
    unfold delStep
    simp [hne]
  · rintro ⟨m, l, l', k⟩ I hI h1
    have hne : chainXs m l l' ≠ [] := by
      intro h
      change (delStep (chainXs m l l') (m, l, l', k)).1 = true at h1
      simp [delStep, h] at h1
    obtain ⟨a₁, a₂, a₃, a₄, ht, hxs⟩ := chainXs_spec hne
    obtain ⟨m', T, T', k'⟩ := I
    have hI' := hI
    obtain ⟨hm, hl, hl', -, hc, hc'⟩ := hI'
    simp only at hm hl hl' hc hc'
    subst hm
    simp only [chainTest, Bool.and_eq_true] at ht
    obtain ⟨b1, b2, b3, b4, Lf, hch⟩ := (chainOK_iff hl hc a₁ a₂ a₃ a₄).mp ht.1
    obtain ⟨c1, c2, c3, c4, Lf', hch'⟩ := (chainOK_iff hl' hc' a₁ a₂ a₃ a₄).mp ht.2
    have hnd := ((isChain_four_iff T _ _ _ _ _).mp hch).1
    have h3 : 3 ≤ m := by
      have := List.Nodup.length_le_card hnd
      simp only [List.length_cons, List.length_nil, Fintype.card_fin] at this
      omega
    obtain ⟨-, J, hk, e, hd, hd', hrep⟩ := delStep_rep hI (x := a₄) b4 h3
    refine ⟨J, ⟨hk, ⟨a₁, b1⟩, ⟨a₂, b2⟩, ⟨a₃, b3⟩, ⟨a₄, b4⟩, Lf, Lf', hch, hch', e, hd, hd'⟩, ?_⟩
    change Rep (delStep (chainXs m l l') (m, l, l', k)).2 J
    rw [hxs]
    exact hrep


/- The chain reduction keeps the maximum agreement forest number (Allen and Steel 2001,
Theorem 3.4, with the correction of Bordewich and Semple 2005). -/
theorem chainRule_sound : chainRule.Sound := by
  rintro I J ⟨hk, a₁, a₂, a₃, x, L, L', hch, hch', e, hd, hd'⟩
  have hm := card_add_one_of_deletesTo hd.1
  simp only [Fintype.card_fin] at hm
  have h1 := mafNumber_le_of_deletesTo hd hd'
  have h2 := mafNumber_le_of_chain hd hd' hch hch'
  refine ⟨by omega, hk.le, ?_⟩
  rw [hk]
  constructor <;> intro h <;> omega

end WantedExt.Biology.TBRKernelWanted.Kernel
