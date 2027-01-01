/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# MAXIMUM MINIMUM METRIC K-SPANNING TREE belongs to NP

The certificate orders the chosen vertices and gives each position a charge. The first charge
is zero; each other charge bounds below the length of every edge from an earlier position to
that position or a later one. Prim's greedy order realizes charges whose sum is the length of
a spanning tree. Conversely, at each threshold the cuts with larger charges split the order
into blocks. In any connected graph each block except the first supplies a distinct edge above
the threshold: take a step towards the root from a closest vertex in the block.

The certificate includes a list covering the matrix indices and a table of possible sums of two
lengths. The verifier checks coverage by successor closure and each triangle by a witnessed sum,
so it never iterates up to a number given only in binary. The decoded sum of the charges is
compared with the claimed total. On positive inputs we use all pairs of matrix entries for the
sum table, giving a cubic certificate bound in the raw input size.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests
open Decoded (Readable)
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)

section Cuts

variable {V : Type} [Fintype V] {k : ℕ} [NeZero k]

-- Truncating both sums at successive heights turns the comparison into a counting problem.
omit [Fintype V] [NeZero k] in
private theorem compareCharges (w : Fin k → ℕ) (E : Finset (Sym2 V)) (d : Sym2 V → ℕ)
    (h : ∀ t, #{j | t < w j} ≤ #{e ∈ E | t < d e}) : (∑ j, w j) ≤ ∑ e ∈ E, d e := by
  have step {α : Type} (s : Finset α) (f : α → ℕ) (t : ℕ) :
      ∑ a ∈ s, min (f a) (t + 1) = (∑ a ∈ s, min (f a) t) + #{a ∈ s | t < f a} := by
    rw [card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by split <;> omega
  have bound (t : ℕ) : (∑ j, min (w j) t) ≤ ∑ e ∈ E, min (d e) t := by
    induction t with
    | zero => simp
    | succ t ih => rw [step, step]; exact Nat.add_le_add ih (h t)
  refine le_trans (le_of_eq ?_) ((bound (univ.sup w)).trans (sum_le_sum fun _ _ => min_le_left _ _))
  exact sum_congr rfl fun j hj => (min_eq_left (le_sup hj)).symm

open Classical in
private theorem cut_bound (f : Fin k ≃ V) (d : Sym2 V → ℕ) (w : Fin k → ℕ) (hz : w 0 = 0)
    (cut : ∀ a j b, a < j → j ≤ b → w j ≤ d s(f a, f b))
    (G : SimpleGraph V) (hG : G.Connected) : (∑ j, w j) ≤ ∑ e ∈ G.edgeFinset, d e := by
  classical
  apply compareCharges
  intro t
  let H := univ.filter fun j => t < w j
  let block (j a : Fin k) := j ≤ a ∧ ∀ l ∈ H, l ≤ a → l ≤ j
  let r := f 0
  have pick (j : H) : ∃ a : Fin k, ∃ p : V, block j a ∧ G.Adj (f a) p ∧
      G.dist r p < G.dist r (f a) ∧ t < d s(f a, p) := by
    obtain ⟨a, ha, hmin⟩ := (univ.filter (block j)).exists_min_image (fun a => G.dist r (f a))
      ⟨j, mem_filter.mpr ⟨mem_univ _, le_rfl, fun _ _ hl => hl⟩⟩
    have hb := (mem_filter.mp ha).2
    have hj := (mem_filter.mp j.property).2
    have hne : f a ≠ r := by
      intro he
      have ha0 : a = 0 := f.injective he
      have hj0 : j.val = 0 := le_antisymm (ha0 ▸ hb.1) (Fin.zero_le _)
      rw [hj0, hz] at hj
      omega
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hG hne
    refine ⟨a, p, hb, hp, by omega, ?_⟩
    obtain ⟨b, rfl⟩ := f.surjective p
    by_cases hbj : b < j.val
    · rw [Sym2.eq_swap]
      exact hj.trans_le (cut b j a hbj hb.1)
    have hn : ¬ block j b := fun h => by
      have := hmin b (mem_filter.mpr ⟨mem_univ _, h⟩)
      omega
    obtain ⟨l, hl, hlb, hlj⟩ := not_forall.mp (fun h => hn ⟨le_of_not_gt hbj, h⟩) |>.imp
      (fun l h => by simpa only [not_forall, Classical.not_imp] using h)
    have hal : a < l := lt_of_not_ge fun h => hlj (hb.2 l hl h)
    exact (mem_filter.mp hl).2.trans_le (cut a l b hal hlb)
  choose a p ha hp hd hw using pick
  let send (j : H) : ↥(G.edgeFinset.filter fun e => t < d e) :=
    ⟨s(f (a j), p j), mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hp j), hw j⟩⟩
  have inj : Function.Injective send := by
    intro i j he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨he, -⟩ | ⟨he, he'⟩
    · have hij := f.injective he
      exact Subtype.ext (le_antisymm ((ha j).2 i i.property (hij ▸ (ha i).1))
        ((ha i).2 j j.property (hij.symm ▸ (ha j).1)))
    · have h₁ := hd i
      rw [he, he'] at h₁
      exact absurd h₁ (not_lt_of_ge (hd j).le)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective send inj

-- Build a prefix of the greedy order. Each earlier minimum is still a lower bound for
-- edges to every vertex outside the prefix that preceded that minimum.
private theorem greedyOrder (d : Sym2 V → ℕ) (hc : Fintype.card V = k) :
    ∃ f : Fin k ≃ V, ∀ j : Fin k, j ≠ 0 → ∃ p < j, ∀ a b, a < j → j ≤ b →
      d s(f p, f j) ≤ d s(f a, f b) := by
  classical
  have h (m : ℕ) (hm : m ≤ k) : ∃ f : Fin k → V,
      (∀ a b, a.val < m → b.val < m → f a = f b → a = b) ∧
      ∀ j : Fin k, j.val < m → j ≠ 0 → ∃ p < j, ∀ a, a < j → ∀ v : V,
        (∀ i, i < j → f i ≠ v) → d s(f p, f j) ≤ d s(f a, v) := by
    induction m with
    | zero =>
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (hc.symm ▸ NeZero.pos k : 0 < Fintype.card V)
      exact ⟨fun _ => v, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨f, hi, hcut⟩ := ih (by omega)
      let j : Fin k := ⟨m, hm⟩
      let R := univ \ (Iio j).image f
      have hr : R.Nonempty := by
        apply sdiff_nonempty.mpr
        intro hs
        have hle := (card_le_card hs).trans card_image_le
        rw [card_univ, hc, Fin.card_Iio] at hle
        exact (not_le.mpr j.isLt) hle
      have chooseNext : ∃ v ∈ R, j ≠ 0 → ∃ p < j, ∀ a, a < j → ∀ b ∈ R,
          d s(f p, v) ≤ d s(f a, b) := by
        by_cases hz : j = 0
        · exact ⟨hr.choose, hr.choose_spec, fun h => (h hz).elim⟩
        have hp : (Iio j).Nonempty :=
          ⟨0, mem_Iio.mpr (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hz))⟩
        obtain ⟨⟨p, v⟩, hv, hmin⟩ := ((Iio j) ×ˢ R).exists_min_image
          (fun z => d s(f z.1, z.2)) (hp.product hr)
        obtain ⟨h₁, h₂⟩ := mem_product.mp hv
        exact ⟨v, h₂, fun _ => ⟨p, mem_Iio.mp h₁, fun a ha b hb =>
          hmin (a, b) (mem_product.mpr ⟨mem_Iio.mpr ha, hb⟩)⟩⟩
      obtain ⟨v, hv, hmin⟩ := chooseNext
      let g (i : Fin k) := if i < j then f i else v
      have old (i : Fin k) (h : i < j) : g i = f i := ite_eq_left h
      have fresh (i : Fin k) (h : i < j) : f i ≠ v := fun e =>
        (mem_sdiff.mp hv).2 (mem_image.mpr ⟨i, mem_Iio.mpr h, e⟩)
      refine ⟨g, ?_, ?_⟩
      · intro a b ha hb he
        unfold g at he
        split_ifs at he with h₁ h₂ h₂
        · exact hi _ _ h₁ h₂ he
        · exact (fresh _ h₁ he).elim
        · exact (fresh _ h₂ he.symm).elim
        · simp only [Fin.lt_def, j] at h₁ h₂
          omega
      · intro l hl hn
        have hlj : l ≤ j := Nat.le_of_lt_succ hl
        rcases hlj.eq_or_lt with rfl | hlt
        · obtain ⟨p, hp, h⟩ := hmin hn
          refine ⟨p, hp, fun a ha b hb => ?_⟩
          rw [old p hp, old a ha, show g j = v from ite_eq_right (lt_irrefl _)]
          apply h a ha b
          simp only [R, mem_sdiff, mem_univ, true_and, mem_image, mem_Iio, not_exists, not_and]
          exact fun i hi => old i hi ▸ hb i hi
        · obtain ⟨p, hp, h⟩ := hcut l hlt hn
          refine ⟨p, hp, fun a ha b hb => ?_⟩
          rw [old p (hp.trans hlt), old l hlt, old a (ha.trans hlt)]
          exact h a ha b fun i hi => old i (hi.trans hlt) ▸ hb i hi
  obtain ⟨f, hf, hcut⟩ := h k le_rfl
  have hinj : Function.Injective f := fun a b => hf a b a.isLt b.isLt
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp [hc]⟩), fun j hj => ?_⟩
  obtain ⟨p, hp, hmin⟩ := hcut j j.isLt hj
  exact ⟨p, hp, fun a b ha hb => hmin a ha (f b) fun i hi he =>
    (ne_of_lt (hi.trans_le hb)) (hinj he)⟩

open Classical in
private theorem greedyCharges (d : Sym2 V → ℕ) (hc : Fintype.card V = k) (K : ℕ)
    (h : ∀ T : SimpleGraph V, T.IsTree → K ≤ ∑ e ∈ T.edgeFinset, d e) :
    ∃ (f : Fin k ≃ V) (w : Fin k → ℕ), w 0 = 0 ∧ K ≤ ∑ j, w j ∧
      ∀ a j b, a < j → j ≤ b → w j ≤ d s(f a, f b) := by
  classical
  obtain ⟨f, hf⟩ := greedyOrder d hc
  have hp (j : Fin k) : ∃ p : Fin k, j ≠ 0 → p < j ∧ ∀ a b, a < j → j ≤ b →
      d s(f p, f j) ≤ d s(f a, f b) := by
    by_cases hj : j = 0
    · exact ⟨0, fun hn => (hn hj).elim⟩
    obtain ⟨p, h₁, h₂⟩ := hf j hj
    exact ⟨p, fun _ => ⟨h₁, h₂⟩⟩
  choose p hp using hp
  let e (j : Fin k) := s(f (p j), f j)
  let w (j : Fin k) := if j = 0 then 0 else d (e j)
  let E := (univ.erase 0).image e
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have path (j : Fin k) : G.Reachable (f 0) (f j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases hj : j = 0
      · subst j; exact .refl _
      have hadj : G.Adj (f (p j)) (f j) := (SimpleGraph.fromEdgeSet_adj _).mpr
        ⟨mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, rfl⟩,
          f.injective.ne (hp j hj).1.ne⟩
      exact (ih _ (hp j hj).1).trans hadj.reachable
  have : Nonempty V := ⟨f 0⟩
  have conn : G.Connected := by
    constructor
    intro a b
    obtain ⟨i, rfl⟩ := f.surjective a
    obtain ⟨j, rfl⟩ := f.surjective b
    exact (path i).symm.trans (path j)
  obtain ⟨T, ht, hT⟩ := conn.exists_isTree_le
  have sub : T.edgeFinset ⊆ E := by
    intro z hz
    have he := SimpleGraph.mem_edgeFinset.mp (SimpleGraph.edgeFinset_mono ht hz)
    unfold G at he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    exact he.1
  refine ⟨f, w, by simp [w], ?_, fun a j b ha hb => ?_⟩
  · calc K ≤ ∑ z ∈ E, d z := (h T hT).trans (sum_le_sum_of_subset sub)
         _ ≤ ∑ j ∈ univ.erase 0, d (e j) := sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
         _ = ∑ j ∈ univ.erase 0, w j :=
           sum_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
         _ ≤ ∑ j, w j := sum_le_sum_of_subset (erase_subset _ _)
  · have hn : j ≠ 0 := ne_of_gt ((Fin.zero_le a).trans_lt ha)
    rw [show w j = d (e j) from ite_eq_right hn]
    exact (hp j hn).2 a b ha hb

end Cuts

private abbrev Bits := List Bool

/-! ### The certificate and the conditions on it -/

private abbrev Inst := MaximumMinimumMetricKSpanningTreeInstance

-- The indices, possible sums of two lengths, ordered vertices, charges and total charge.
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ × ℕ

private def Covers (n : ℕ) (I : List ℕ) : Prop :=
  (∃ a ∈ I, a = 0) ∧ ∀ a ∈ I, a < n ∧ (a + 1 = n ∨ ∃ b ∈ I, a + 1 = b)

private def MetricCheck (i : Inst) (I S : List ℕ) : Prop :=
  i.2.1.length = i.1 ∧ (∀ row ∈ i.2.1, row.length = i.1) ∧
  1 ≤ i.2.2.1 ∧ i.2.2.1 ≤ i.1 ∧
  ∀ a ∈ I, dist i a a = 0 ∧ ∀ b ∈ I, (a ≠ b → 0 < dist i a b) ∧
    dist i a b = dist i b a ∧ ∀ c ∈ I, ∃ s ∈ S, dist i a b + dist i b c = s ∧ dist i a c ≤ s

private def OrderCheck (i : Inst) (I L B : List ℕ) : Prop :=
  B.length = i.2.2.1 ∧ B.getD 0 0 = 0 ∧
  ∀ a ∈ I, a < i.2.2.1 → L.getD a 0 < i.1 ∧ ∀ b ∈ I, b < i.2.2.1 →
    (L.getD a 0 = L.getD b 0 → a = b) ∧
    ∀ j ∈ I, a < j → j ≤ b → B.getD j 0 ≤ dist i (L.getD a 0) (L.getD b 0)

private def Valid (i : Inst) (c : Cert) : Prop :=
  Covers i.1 c.1 ∧ MetricCheck i c.1 c.2.1 ∧ OrderCheck i c.1 c.2.2.1 c.2.2.2.1 ∧
  c.2.2.2.1.sum = c.2.2.2.2 ∧ i.2.2.2 ≤ c.2.2.2.2

section Checking

variable {A : Type} [BitstringEncoding A] {i : A → Inst} {I : A → List ℕ}

private theorem readDistance (hi : Reads i) {a b : A → ℕ} (ha : Reads a) (hb : Reads b) :
    Reads (fun x => dist (i x) (a x) (b x)) :=
  Readable.get (Readable.get hi.snd.fst ha []) hb 0

private theorem testCovers (hi : Reads i) (hI : Reads I) :
    Checks (fun x => Covers (i x).1 (I x)) := by
  unfold Covers
  have a := (Reads.self (α := A × ℕ)).snd
  refine Checks.and (Checks.any hI (Checks.eq a (.const 0))) (Checks.all hI ?_)
  have next := Readable.add a (.const 1)
  refine (Checks.lt a hi.fst.lift).and ((Checks.eq next hi.fst.lift).or ?_)
  apply Checks.any hI.lift
  exact Checks.eq (Readable.lift next) Reads.self.snd

private theorem testMetric (hi : Reads i) (hI : Reads I) {S : A → List ℕ} (hs : Reads S) :
    Checks (fun x => MetricCheck (i x) (I x) (S x)) := by
  unfold MetricCheck
  have k := hi.snd.snd.fst
  refine (Checks.lengthEq hi.snd.fst hi.fst).and (Checks.and (Checks.all hi.snd.fst ?_)
    (Checks.and (Decoded.Test.le (.const 1) k) (Checks.and (Decoded.Test.le k hi.fst) ?_)))
  · exact Checks.lengthEq Reads.self.snd hi.fst.lift
  apply Checks.all hI
  have a := (Reads.self (α := A × ℕ)).snd
  refine (Checks.eq (readDistance hi.lift a a) (.const 0)).and (Checks.all hI.lift ?_)
  have b := (Reads.self (α := (A × ℕ) × ℕ)).snd
  have ab := readDistance hi.lift.lift a.lift b
  refine ((Checks.eq a.lift b).not.imp (Checks.lt (.const 0) ab)).and
    ((Checks.eq ab (readDistance hi.lift.lift b a.lift)).and (Checks.all hI.lift.lift ?_))
  have c := (Reads.self (α := ((A × ℕ) × ℕ) × ℕ)).snd
  have bc := readDistance hi.lift.lift.lift b.lift c
  have ac := readDistance hi.lift.lift.lift a.lift.lift c
  apply Checks.any hs.lift.lift.lift
  exact (Checks.eq (Readable.add ab.lift.lift bc.lift) Reads.self.snd).and
    (Decoded.Test.le ac.lift Reads.self.snd)

private theorem testOrder (hi : Reads i) (hI : Reads I) {L B : A → List ℕ}
    (hl : Reads L) (hb : Reads B) : Checks (fun x => OrderCheck (i x) (I x) (L x) (B x)) := by
  unfold OrderCheck
  have k := hi.snd.snd.fst
  refine (Checks.lengthEq hb k).and
    ((Checks.eq (Readable.get hb (.const 0) 0) (.const 0)).and (Checks.all hI ?_))
  have a := (Reads.self (α := A × ℕ)).snd
  have va : Reads (fun z : A × ℕ => (L z.1).getD z.2 0) := Readable.get hl.lift a 0
  refine (Checks.lt a k.lift).imp ((Checks.lt va hi.fst.lift).and (Checks.all hI.lift ?_))
  have b := (Reads.self (α := (A × ℕ) × ℕ)).snd
  have vb := Readable.get hl.lift.lift b 0
  refine (Checks.lt b k.lift.lift).imp (((Checks.eq va.lift vb).imp (Checks.eq a.lift b)).and
    (Checks.all hI.lift.lift ?_))
  have j := (Reads.self (α := ((A × ℕ) × ℕ) × ℕ)).snd
  have d := readDistance hi.lift.lift va.lift vb
  exact (Checks.lt a.lift.lift j).imp (Checks.imp (Decoded.Test.le j b.lift)
    (Decoded.Test.le (Readable.get hb.lift.lift.lift j 0) d.lift))

private theorem testValid : Checks (fun x : Inst × Cert => Valid x.1 x.2) := by
  have hi := (Reads.self (α := Inst × Cert)).fst
  have hc := (Reads.self (α := Inst × Cert)).snd
  have ht := hc.snd.snd.snd.snd
  have hb := hc.snd.snd.snd.fst
  exact (testCovers hi hc.fst).and ((testMetric hi hc.fst hc.snd.fst).and
    ((testOrder hi hc.fst hc.snd.snd.fst hb).and
      ((Checks.eq (Readable.sum hb) ht).and (Decoded.Test.le hi.snd.snd.snd ht))))

end Checking

/-! ### Correctness and certificate size -/

private theorem Covers.mem {n : ℕ} {I : List ℕ} (h : Covers n I) {a : ℕ} (ha : a < n) :
    a ∈ I := by
  induction a with
  | zero => simpa using h.1
  | succ a ih =>
    obtain he | ⟨b, hb, he⟩ := (h.2 a (ih (by omega))).2
    · omega
    · exact he.symm ▸ hb

private theorem MetricCheck.wf {i : Inst} {I S : List ℕ} (h : MetricCheck i I S)
    (hc : Covers i.1 I) : WellFormed i := by
  obtain ⟨hn, hr, hk, hkn, hm⟩ := h
  refine ⟨hn, hr, fun _ ha => (hm _ (hc.mem ha)).1, ?_, ?_, ?_, hk, hkn⟩
  · exact fun _ ha _ hb => ((hm _ (hc.mem ha)).2 _ (hc.mem hb)).1
  · exact fun _ ha _ hb => ((hm _ (hc.mem ha)).2 _ (hc.mem hb)).2.1
  · intro a ha b hb c hc'
    obtain ⟨s, -, he, hle⟩ := ((hm _ (hc.mem ha)).2 _ (hc.mem hb)).2.2 _ (hc.mem hc')
    exact he.symm ▸ hle

private theorem edge_eq {i : Inst} (hw : WellFormed i) (S : Finset (Fin i.1)) (a b : S) :
    edgeLength i S s(a, b) = dist i a.val b.val := by
  simp only [edgeLength, Sym2.lift_mk]
  exact min_eq_left (hw.2.2.2.2.1 _ a.val.isLt _ b.val.isLt).le

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ MaximumMinimumMetricKSpanningTreeFeasible i := by
  classical
  obtain ⟨I, S, L, B, t⟩ := c
  obtain ⟨hc, hm, ho, ht, hk⟩ := h
  have hw := hm.wf hc
  obtain ⟨hl, hz, horder⟩ := ho
  let k := i.2.2.1
  have : NeZero k := ⟨Nat.ne_of_gt hm.2.2.1⟩
  have mem (a : Fin k) : a.val ∈ I := hc.mem (a.isLt.trans_le hm.2.2.2.1)
  let f (a : Fin k) : Fin i.1 := ⟨L.getD a 0, (horder a (mem a) a.isLt).1⟩
  have inj : Function.Injective f := by
    intro a b he
    exact Fin.ext (((horder a (mem a) a.isLt).2 b (mem b) b.isLt).1 (congrArg Fin.val he))
  let V := univ.image f
  have hv : V.card = k := by simp [V, card_image_of_injective _ inj]
  let g (a : Fin k) : V := ⟨f a, mem_image.mpr ⟨a, mem_univ _, rfl⟩⟩
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun _ _ he => inj (congrArg Subtype.val he), by simp [hv]⟩)
  let w (a : Fin k) := B.getD a 0
  have hs : (∑ j, w j) = B.sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hl, k]
    · intro j hj hj'
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ hj'
  refine ⟨hw, V, hv, fun T hT => ?_⟩
  refine (hk.trans_eq ht.symm).trans (hs.ge.trans (cut_bound e (edgeLength i V) w hz ?_ T
    hT.connected))
  intro a j b ha hb
  rw [edge_eq hw]
  exact ((horder a (mem a) a.isLt).2 b (mem b) b.isLt).2 j (mem j) ha hb

-- The possible right sides for triangle comparisons. Repetitions are harmless.
private def sums (i : Inst) :=
  (i.2.1.flatten ×ˢ i.2.1.flatten).map fun p => p.1 + p.2

private theorem dist_mem {i : Inst} (hw : WellFormed i) {a b : ℕ} (ha : a < i.1)
    (hb : b < i.1) : dist i a b ∈ i.2.1.flatten := by
  have hr : a < i.2.1.length := hw.1.symm ▸ ha
  have hm := List.getElem_mem hr
  have he : b < i.2.1[a].length := (hw.2.1 _ hm).symm ▸ hb
  rw [dist, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ he]
  exact List.mem_flatten.mpr ⟨_, hm, List.getElem_mem he⟩

private theorem inputBounds {i : Inst} {x : Bits} (hx : bitDecode x = some i) :
    i.2.1.flatten.length ≤ x.length ∧ ∀ e ∈ i.2.1.flatten, e < 2 ^ (x.length + 1) := by
  obtain ⟨p, r, hp, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, u, hq, h, -⟩ := decoded_pair_parts hr
  have hlen : q.length ≤ x.length := by
    simp only [hp, hq, List.length_append, length_delimit]
    omega
  constructor
  · rw [List.length_flatten]
    exact (sum_le_of_decode List.length (fun _ _ h' => decoded_list_length_le h') h).trans hlen
  · intro e he
    obtain ⟨row, hm, he⟩ := List.mem_flatten.mp he
    -- A noncanonical binary payload may omit one high bit. Sum the remaining sizes
    -- over rows and then over the matrix, bounding each sum by its raw input length.
    let cost (a : ℕ) := a.size - 1
    have hc (b : Bits) (a : ℕ) (hb : bitDecode b = some a) : cost a ≤ b.length := by
      have hn := length_normalizeNat_le b
      rw [normalizeNat_eq_encode_decode, Option.some.inj hb,
        BinaryNatEncoding.length_encodeNat] at hn
      exact Nat.sub_le_iff_le_add.mpr hn
    have hsum := sum_le_of_decode (fun r : List ℕ => (r.map cost).sum)
      (fun _ _ => sum_le_of_decode cost hc) h
    have hrow := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r => (r.map cost).sum) hm)
    have he' := List.le_sum_of_mem (List.mem_map_of_mem (f := cost) he)
    exact Nat.size_le.mp (Nat.sub_le_iff_le_add.mp (he'.trans (hrow.trans (hsum.trans hlen))))

private theorem short {i : Inst} {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    {L B : List ℕ} (hl : L.length ≤ i.1) (hv : ∀ a ∈ L, a < i.1)
    (hb : B.length ≤ i.1) (hd : ∀ a ∈ B, a < 2 ^ (x.length + 1)) :
    (bitEncode (List.range i.1, sums i, L, B, B.sum)).length ≤ 50 * (x.length + 1) ^ 3 := by
  obtain ⟨hf, he⟩ := inputBounds hx
  have hn := hw.1.symm.le.trans (decoded_middle_list_length_le hx)
  have hI := bounded_nat_list_encode_length_le (List.range i.1) x.length (by simpa using hn)
    (fun _ ha => (List.mem_range.mp ha).trans_le hn)
  have hL := bounded_nat_list_encode_length_le L x.length (hl.trans hn)
    (fun a ha => (hv a ha).trans_le hn)
  have hB := (list_nat_encode_length_le B (x.length + 1)
    (fun a ha => Nat.size_le.mpr (hd a ha))).trans (Nat.mul_le_mul_right _ (hb.trans hn))
  have hS : (bitEncode (sums i)).length ≤ x.length * x.length * (2 * (x.length + 2) + 1) := by
    apply (list_nat_encode_length_le _ (x.length + 2) ?_).trans
    · apply Nat.mul_le_mul_right
      simp only [sums, List.length_map, List.length_product]
      exact Nat.mul_le_mul hf hf
    · intro s hs
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hs
      obtain ⟨ha, hb⟩ := List.mem_product.mp hab
      apply Nat.size_le.mpr
      rw [pow_succ]
      dsimp only
      have := he a ha
      have := he b hb
      omega
  have ht : B.sum.size ≤ x.length + (x.length + 1) := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have hs := List.sum_le_length_nsmul B _ (fun a ha => (hd a ha).le)
    rw [smul_eq_mul] at hs
    exact hs.trans_lt (Nat.mul_lt_mul_of_pos_right
      ((hb.trans hn).trans_lt Nat.lt_two_pow_self) (by positivity))
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  ring_nf at hI hL hB hS ⊢
  omega

private theorem complete {i : Inst} {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MaximumMinimumMetricKSpanningTreeFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ 50 * (x.length + 1) ^ 3 ∧ Valid i c := by
  classical
  obtain ⟨V, hV, htree⟩ := hf
  let k := i.2.2.1
  have hk : 1 ≤ k := hw.2.2.2.2.2.2.1
  have hkn : k ≤ i.1 := hw.2.2.2.2.2.2.2
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  obtain ⟨f, w, hz, hsum, cut⟩ := greedyCharges (edgeLength i V)
    (show Fintype.card V = k by rw [Fintype.card_coe, hV]) i.2.2.2 htree
  let v (a : Fin k) := (f a).val.val
  let L := List.ofFn v
  let B := List.ofFn w
  have readL {a : ℕ} (ha : a < k) : L.getD a 0 = v ⟨a, ha⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa [L] using ha), List.getElem_ofFn]
  have readB {a : ℕ} (ha : a < k) : B.getD a 0 = w ⟨a, ha⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa [B] using ha), List.getElem_ofFn]
  refine ⟨(List.range i.1, sums i, L, B, B.sum), ?_, ?_⟩
  · apply short hx hw (by simpa [L] using hkn) _ (by simpa [B] using hkn)
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      by_cases hj : j = 0
      · rw [hj, hz]; positivity
      have hd := cut 0 j j (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj)) le_rfl
      rw [edge_eq hw] at hd
      exact hd.trans_lt ((inputBounds hx).2 _ (dist_mem hw (f 0).val.isLt (f j).val.isLt))
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (f j).val.isLt
  · refine ⟨?_, ?_, ?_, rfl, by simpa [B, List.sum_ofFn] using hsum⟩
    · refine ⟨⟨0, List.mem_range.mpr (hk.trans hkn), rfl⟩, fun a ha => ?_⟩
      have h : a + 1 ≤ i.1 := List.mem_range.mp ha
      exact ⟨h, h.eq_or_lt.imp_right fun hl => ⟨_, List.mem_range.mpr hl, rfl⟩⟩
    · refine ⟨hw.1, hw.2.1, hk, hkn, fun a ha => ?_⟩
      have ha' := List.mem_range.mp ha
      refine ⟨hw.2.2.1 a ha', fun b hb => ?_⟩
      have hb' := List.mem_range.mp hb
      refine ⟨hw.2.2.2.1 a ha' b hb', hw.2.2.2.2.1 a ha' b hb', fun c hc => ?_⟩
      have hc' := List.mem_range.mp hc
      exact ⟨_, List.mem_map.mpr ⟨(dist i a b, dist i b c),
        List.mem_product.mpr ⟨dist_mem hw ha' hb', dist_mem hw hb' hc'⟩, rfl⟩,
        rfl, hw.2.2.2.2.2.1 a ha' b hb' c hc'⟩
    · change OrderCheck i _ L B
      refine ⟨List.length_ofFn, (readB hk).trans hz, fun a _ ha => ?_⟩
      rw [readL ha]
      refine ⟨(f ⟨a, ha⟩).val.isLt, fun b _ hb => ?_⟩
      rw [readL hb]
      constructor
      · intro he
        exact congrArg Fin.val (f.injective (Subtype.ext (Fin.ext he)))
      · intro j _ haj hjb
        have hj : j < k := hjb.trans_lt hb
        rw [readB hj]
        have h := cut ⟨a, ha⟩ ⟨j, hj⟩ ⟨b, hb⟩ haj hjb
        rw [edge_eq hw] at h
        exact h

/-- **MAXIMUM MINIMUM METRIC K-SPANNING TREE belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumMinimumMetricKSpanningTree_mem_NP :
    maximumMinimumMetricKSpanningTreeDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Inst :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hl) (polyDecodable_prod hn hn))
  have hc : PolyDecodable Cert := polyDecodable_prod hl (polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_prod hl hn)))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MaximumMinimumMetricKSpanningTreeFeasible i)
    hi hc (Polynomial.C 50 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    testValid (fun _ _ => sound) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [maximumMinimumMetricKSpanningTreeDec, hx]
  · obtain ⟨c, hs, hv⟩ := complete hx h.1 h.2
    exact ⟨c, hv, by simpa using hs⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree
