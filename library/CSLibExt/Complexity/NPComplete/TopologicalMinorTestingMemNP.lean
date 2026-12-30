/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TopologicalMinorTestingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fintype

/-! # TOPOLOGICAL MINOR TESTING belongs to NP via a sparse table of ranked path vertices -/

namespace MetaMathlibExt.Complexity.NPComplete.TopologicalMinorTesting

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open CodeGenerationUnfixedVariableLocationsFixedBound (Reads Tests readsId)
open MinimumEquivalentDigraph (exists_polyNodupPairs length_encode_list_le size_decodeNat_le)

-- A row records a pattern edge, a slot, the host vertex in that slot and a rank.
-- In a permutation of the host, the first k slots are the branch vertices. Only slots
-- occurring on paths need rows, even if the pattern has exponentially many isolates.
private abbrev Row := (ℕ × ℕ) × ℕ × ℕ × ℕ
private abbrev Edges := List (ℕ × ℕ)

private def Compatible (k : ℕ) (r s : Row) : Prop :=
  (r.2.1 = s.2.1 ↔ r.2.2.1 = s.2.2.1) ∧
    (r.2.2.1 = s.2.2.1 → r.1 = s.1 ∨ r.2.1 < k)

private def Next (E : Edges) (r s : Row) : Prop :=
  s.1 = r.1 ∧ s.2.2.2 < r.2.2.2 ∧ r.2.2.1 ≠ s.2.2.1 ∧
    ((r.2.2.1, s.2.2.1) ∈ E ∨ (s.2.2.1, r.2.2.1) ∈ E)

private def Traces (i : TopologicalMinorTestingInstance) (T : List Row) : Prop :=
  i.2.2.1 ≤ i.1 ∧
  (∀ e ∈ i.2.2.2, ∃ r ∈ T, r.1 = e ∧ r.2.1 = e.1) ∧
  ∀ r ∈ T, r.2.1 < i.1 ∧ r.2.2.1 < i.1 ∧
    (i.2.2.1 ≤ r.2.1 ∨ r.2.1 = r.1.1 ∨ r.2.1 = r.1.2) ∧
    (r.2.1 = r.1.2 ∨ ∃ s ∈ T, Next i.2.1 r s) ∧
    ∀ s ∈ T, Compatible i.2.2.1 r s

/-! ### Recovering a subdivision -/

variable {i : TopologicalMinorTestingInstance} {T : List Row}

/-- Extend the slot correspondence as in `InducedSubgraphIsomorphismMemNP`, here allowing
several ranks or pattern edges to refer to the same slot. -/
private theorem placement (h : Traces i T) :
    ∃ φ : Fin i.2.2.1 → Fin i.1, Function.Injective φ ∧
      ∀ r ∈ T, ∀ c, (φ c).val = r.2.2.1 ↔ c.val = r.2.1 := by
  let D := {p : Fin i.1 × Fin i.1 // ∃ r ∈ T, p.1.val = r.2.1 ∧ p.2.val = r.2.2.1}
  have same (p q : D) : p.val.1 = q.val.1 ↔ p.val.2 = q.val.2 := by
    obtain ⟨r, hr, h₁, h₂⟩ := p.property
    obtain ⟨s, hs, h₃, h₄⟩ := q.property
    rw [Fin.ext_iff, Fin.ext_iff, h₁, h₂, h₃, h₄]
    exact ((h.2.2 r hr).2.2.2.2 s hs).1
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun p : D => p.val.1) (fun p => p.val.2)
    (fun p q e => Subtype.ext (Prod.ext e ((same p q).mp e)))
    (fun p q e => Subtype.ext (Prod.ext ((same p q).mpr e) e))
  refine ⟨σ ∘ Fin.castLE h.1, σ.injective.comp (Fin.castLE_injective h.1), fun r hr c => ?_⟩
  have b := h.2.2 r hr
  let p : D := ⟨(⟨_, b.1⟩, ⟨_, b.2.1⟩), r, hr, rfl, rfl⟩
  change (σ (Fin.castLE h.1 c)).val = p.val.2.val ↔ (Fin.castLE h.1 c).val = p.val.1.val
  rw [← Fin.ext_iff, ← Fin.ext_iff, ← hσ, σ.injective.eq_iff]

-- Strictly decreasing ranks force the walk to reach the second endpoint.
private theorem follow (h : Traces i T) {φ : Fin i.2.2.1 → Fin i.1}
    (agrees : ∀ r ∈ T, ∀ c, (φ c).val = r.2.2.1 ↔ c.val = r.2.1)
    (e : ℕ × ℕ) (b : Fin i.2.2.1) (hb : b.val = e.2)
    (r : Row) (hr : r ∈ T) (he : r.1 = e) (v : Fin i.1) (hv : v.val = r.2.2.1) :
    ∃ p : (Graph i).Walk v (φ b), ∀ w ∈ p.support, ∃ s ∈ T, s.1 = e ∧ w.val = s.2.2.1 := by
  induction hd' : r.2.2.2 using Nat.strong_induction_on generalizing r v with
  | ind d ih =>
    rcases (h.2.2 r hr).2.2.2.1 with ht | ⟨s, hs, hse, hd, hne, hadj⟩
    · have eq : φ b = v := Fin.ext (((agrees r hr b).mpr (by rw [ht, he, hb])).trans hv.symm)
      subst v
      exact ⟨.nil, fun w hw => by
        rw [SimpleGraph.Walk.mem_support_nil_iff.mp hw]; exact ⟨r, hr, he, hv⟩⟩
    · let u : Fin i.1 := ⟨_, (h.2.2 s hs).2.1⟩
      obtain ⟨q, hq⟩ := ih _ (hd.trans_eq hd') s hs (hse.trans he) u rfl rfl
      have a : (Graph i).Adj v u := by
        rw [← hv] at hne hadj
        exact ⟨fun eq => hne (congrArg Fin.val eq), hadj⟩
      refine ⟨.cons a q, fun w hw => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨r, hr, he, hv⟩
      · exact hq w hw

private theorem sound (hw : WellFormed i) (h : Traces i T) : TopologicalMinorTestingFeasible i := by
  obtain ⟨φ, hinj, agrees⟩ := placement h
  have each (j : Fin i.2.2.2.length) :
      ∃ p : (u : Fin i.1) × (v : Fin i.1) × (Graph i).Walk u v,
        (∃ a b : Fin i.2.2.1, a.val = (i.2.2.2.get j).1 ∧ b.val = (i.2.2.2.get j).2 ∧
          p.1 = φ a ∧ p.2.1 = φ b ∧ p.2.2.IsPath) ∧
        ∀ w ∈ p.2.2.support, ∃ r ∈ T, r.1 = i.2.2.2.get j ∧ w.val = r.2.2.1 := by
    have hj := i.2.2.2.get_mem j
    obtain ⟨ha, hb, -⟩ := hw.2.2 _ hj
    obtain ⟨r, hr, he, hs⟩ := h.2.1 _ hj
    let a : Fin i.2.2.1 := ⟨_, ha⟩
    let b : Fin i.2.2.1 := ⟨_, hb⟩
    obtain ⟨p, hp⟩ := follow h agrees _ b rfl r hr he (φ a) ((agrees r hr a).mpr hs.symm)
    exact ⟨⟨φ a, φ b, p.toPath.val⟩, ⟨a, b, rfl, rfl, rfl, rfl, p.toPath.property⟩,
      fun w hw => hp w (p.support_toPath_subset_support hw)⟩
  choose paths hp using each
  refine ⟨φ, paths, hinj, fun j => (hp j).1, ?_, ?_⟩
  · intro j w hw c hc
    obtain ⟨r, hr, he, hv⟩ := (hp j).2 w hw
    obtain ⟨a, b, ha, hb, hu, ht, -⟩ := (hp j).1
    have hslot := (agrees r hr c).mp ((congrArg Fin.val hc).trans hv)
    rw [← hc, ht, hu]
    rcases (h.2.2 r hr).2.2.1 with hle | hleft | hright
    · exact (not_lt_of_ge hle (hslot ▸ c.isLt)).elim
    · exact Or.inl (congrArg φ (Fin.ext (by rw [hslot, hleft, he, ha])))
    · exact Or.inr (congrArg φ (Fin.ext (by rw [hslot, hright, he, hb])))
  · intro j l hjl w hj hl
    obtain ⟨r, hr, he, hv⟩ := (hp j).2 w hj
    obtain ⟨s, hs, he', hv'⟩ := (hp l).2 w hl
    rcases ((h.2.2 r hr).2.2.2.2 s hs).2 (hv.symm.trans hv') with eq | lt
    · exact (hjl (hw.2.1.get_inj_iff.mp (he.symm.trans (eq.trans he')))).elim
    · exact ⟨⟨_, lt⟩, Fin.ext (((agrees r hr _).mpr rfl).trans hv.symm)⟩

/-! ### From a subdivision to a short certificate -/

/-- A path uses at most as many edges as the host list contains. As in `path_bound`
in `MinMaxDisjointConnectingPathsMemNP`, count distinct unordered edges, here on the
unweighted list. -/
private theorem path_length {u v : Fin i.1} {p : (Graph i).Walk u v} (hp : p.IsPath) :
    p.length ≤ i.2.1.length := by
  have sub : p.edges.map (Sym2.map Fin.val) ⊆ i.2.1.map (fun e => s(e.1, e.2)) := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases (p.adj_of_mem_edges he).2 with h | h
      · exact List.mem_map.mpr ⟨_, h, rfl⟩
      · exact List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩
  have nd := hp.isTrail.edges_nodup.map (Sym2.map.injective Fin.val_injective)
  simpa using (nd.subperm sub).length_le

private theorem complete (hf : TopologicalMinorTestingFeasible i) :
    ∃ T : List Row, Traces i T ∧ T.length ≤ i.2.2.2.length * (i.2.1.length + 1) ∧
      ∀ r ∈ T, r.1 ∈ i.2.2.2 ∧ r.2.2.2 < i.1 := by
  obtain ⟨φ, paths, hinj, ends, branch, shared⟩ := hf
  have hk : i.2.2.1 ≤ i.1 := by simpa using Fintype.card_le_of_injective φ hinj
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hk) φ
    (Fin.castLE_injective hk) hinj
  let slot (w : Fin i.1) := (σ.symm w).val
  have atBranch (c : Fin i.2.2.1) : slot (φ c) = c.val := by
    simp [slot, ← hσ]
  let J := Fin i.2.2.2.length
  let p (j : J) := (paths j).2.2
  have hp (j : J) : (p j).IsPath := by
    obtain ⟨_, _, _, _, _, _, h⟩ := ends j
    exact h
  let row (j : J) (a : Fin ((p j).length + 1)) : Row :=
    let w := (p j).getVert a
    (i.2.2.2.get j, slot w, w.val, (p j).length - a.val)
  let S := List.ofFn fun j => List.ofFn (row j)
  let T := S.flatten
  have mem (j : J) (a) : row j a ∈ T := List.mem_flatten.mpr
    ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨a, rfl⟩⟩
  have source (r) (hr : r ∈ T) : ∃ j a, row j a = r := by
    obtain ⟨l, hl, hr⟩ := List.mem_flatten.mp hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨j, List.mem_ofFn.mp hr⟩
  refine ⟨T, ⟨hk, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨a, _, ha, _, hu, -⟩ := ends j
    refine ⟨_, mem j 0, rfl, ?_⟩
    change slot ((p j).getVert 0) = _
    rw [SimpleGraph.Walk.getVert_zero, hu, atBranch, ha]
  · intro r hr
    obtain ⟨j, a, rfl⟩ := source r hr
    obtain ⟨c, d, hc, hd, hu, hv, -⟩ := ends j
    let w := (p j).getVert a
    have hw := (p j).getVert_mem_support a
    refine ⟨(σ.symm w).isLt, w.isLt, ?_, ?_, ?_⟩
    · by_cases h : i.2.2.1 ≤ slot w
      · exact Or.inl h
      let b : Fin i.2.2.1 := ⟨slot w, lt_of_not_ge h⟩
      have hb : φ b = w := by
        rw [← hσ]; exact σ.apply_symm_apply w
      change _ ∨ slot w = _ ∨ slot w = _
      rcases branch j w hw b hb with he | he
      · exact Or.inr (Or.inl (by rw [he, hu, atBranch, hc]))
      · exact Or.inr (Or.inr (by rw [he, hv, atBranch, hd]))
    · by_cases h : a.val < (p j).length
      · have adj := (p j).adj_getVert_succ h
        exact Or.inr ⟨_, mem j ⟨a.val + 1, Nat.succ_lt_succ h⟩, rfl,
          Nat.sub_lt_sub_left h (Nat.lt_succ_self _), fun eq => adj.ne (Fin.ext eq), adj.2⟩
      · left
        change slot ((p j).getVert a) = _
        rw [(p j).getVert_of_length_le (le_of_not_gt h), hv, atBranch, hd]
    · intro s hs
      obtain ⟨l, b, rfl⟩ := source s hs
      refine ⟨?_, fun he => ?_⟩
      · simp only [row, slot, ← Fin.ext_iff, σ.symm.injective.eq_iff]
      · by_cases h : j = l
        · exact Or.inl (congrArg i.2.2.2.get h)
        have eq : w = (p l).getVert b := Fin.ext he
        obtain ⟨x, hx⟩ := shared j l h w hw (eq.symm ▸ (p l).getVert_mem_support b)
        change _ ∨ slot w < i.2.2.1
        exact Or.inr (by rw [← hx, atBranch]; exact x.isLt)
  · rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (i.2.1.length + 1) ?_).trans (by simp [S, smul_eq_mul])
    intro m hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    rw [List.length_ofFn]
    exact Nat.succ_le_succ (path_length (hp j))
  · intro r hr
    obtain ⟨j, a, rfl⟩ := source r hr
    have hlen : (p j).length < i.1 := by simpa using (hp j).length_lt
    exact ⟨i.2.2.2.get_mem j, lt_of_le_of_lt (Nat.sub_le _ _) hlen⟩

/-! ### Polynomial-time tests on decoded fields -/

section Tests

variable {α : Type} [enc : BitstringEncoding α]

private theorem graphTest {n : α → ℕ} {E : α → Edges} (hn : Reads n) (hE : Reads E) :
    Tests fun x => (E x).Nodup ∧ ∀ e ∈ E x,
      e.1 < n x ∧ e.2 < n x ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E x := by
  have distinct : Tests fun x => (E x).Nodup := by
    obtain ⟨f, hf, hf'⟩ := hE
    obtain ⟨g, hg, hg'⟩ := exists_polyNodupPairs
    exact ⟨_, hf.comp hg, fun s x hs => hg' _ _ (hf' s x hs)⟩
  have avoid (L : Edges) (a b : ℕ) : (a, b) ∉ L ↔ ∀ e ∈ L, a ≠ e.1 ∨ b ≠ e.2 := by
    constructor
    · intro h e he
      by_cases ha : a = e.1
      · exact Or.inr fun hb => h (by rwa [ha, hb, Prod.mk.eta])
      · exact Or.inl ha
    · exact fun h he => (h _ he).elim (· rfl) (· rfl)
  have e := (readsId (α := α × (ℕ × ℕ))).snd
  have d := (readsId (α := (α × (ℕ × ℕ)) × (ℕ × ℕ))).snd
  simp only [avoid, ne_iff_lt_or_gt]
  refine distinct.and (hE.all ((e.fst.lt hn.up).and ((e.snd.lt hn.up).and
    (((e.fst.lt e.snd).or (e.snd.lt e.fst)).and (hE.up.all ?_)))))
  exact ((e.snd.up.lt d.fst).or (d.fst.lt e.snd.up)).or
    ((e.fst.up.lt d.snd).or (d.snd.lt e.fst.up))

private theorem compatibleTest {k : α → ℕ} {r s : α → Row} (hk : Reads k) (hr : Reads r)
    (hs : Reads s) : Tests fun x => Compatible (k x) (r x) (s x) := by
  have a := hr.snd.fst
  have b := hs.snd.fst
  have v := hr.snd.snd.fst
  have w := hs.snd.snd.fst
  have different := (v.lt w).or (w.lt v)
  simp only [Compatible, iff_iff_implies_and_implies, imp_iff_not_or, ← ne_eq,
    ne_iff_lt_or_gt, Prod.ext_iff]
  exact ((((a.lt b).or (b.lt a)).or (v.eq w)).and (different.or (a.eq b))).and
    (different.or (((hr.fst.fst.eq hs.fst.fst).and (hr.fst.snd.eq hs.fst.snd)).or (a.lt hk)))

private theorem nextTest {E : α → Edges} {r s : α → Row} (hE : Reads E) (hr : Reads r)
    (hs : Reads s) : Tests fun x => Next (E x) (r x) (s x) := by
  have v := hr.snd.snd.fst
  have w := hs.snd.snd.fst
  have e := (readsId (α := α × (ℕ × ℕ))).snd
  have arc {a b : α → ℕ} (ha : Reads a) (hb : Reads b) : Tests fun x => (a x, b x) ∈ E x := by
    have test := hE.ex (p := fun x e => a x = e.1 ∧ b x = e.2)
      ((ha.up.eq e.fst).and (hb.up.eq e.snd))
    convert test using 1
    funext x
    exact propext ⟨fun h => ⟨_, h, rfl, rfl⟩, fun ⟨d, hd, h₁, h₂⟩ => by
      rwa [h₁, h₂, Prod.mk.eta]⟩
  simp only [Next, Prod.ext_iff, ne_iff_lt_or_gt]
  exact ((hs.fst.fst.eq hr.fst.fst).and (hs.fst.snd.eq hr.fst.snd)).and
    ((hs.snd.snd.snd.lt hr.snd.snd.snd).and
      (((v.lt w).or (w.lt v)).and ((arc v w).or (arc w v))))

private theorem tableTest : Tests fun z : TopologicalMinorTestingInstance × List Row =>
    WellFormed z.1 ∧ Traces z.1 z.2 := by
  have input := (readsId (α := TopologicalMinorTestingInstance × List Row)).fst
  have T := (readsId (α := TopologicalMinorTestingInstance × List Row)).snd
  have n := input.fst
  have E := input.snd.fst
  have k := input.snd.snd.fst
  have F := input.snd.snd.snd
  have r := (readsId (α := (TopologicalMinorTestingInstance × List Row) × Row)).snd
  unfold WellFormed Traces
  refine ((graphTest n E).and (graphTest k F)).and
    ((k.le n).and ((F.all (T.up.ex ?_)).and (T.all ?_)))
  · simp only [Prod.ext_iff]
    have e := (readsId (α := (TopologicalMinorTestingInstance × List Row) × (ℕ × ℕ))).snd
    have s := (readsId (α := ((TopologicalMinorTestingInstance × List Row) × (ℕ × ℕ)) × Row)).snd
    exact ((s.fst.fst.eq e.up.fst).and (s.fst.snd.eq e.up.snd)).and (s.snd.fst.eq e.up.fst)
  · have a := r.snd.fst
    exact (a.lt n.up).and ((r.snd.snd.fst.lt n.up).and
      (((k.up.le a).or ((a.eq r.fst.fst).or (a.eq r.fst.snd))).and
        (((a.eq r.fst.snd).or (T.up.ex (nextTest E.up.up r.up readsId.snd))).and
          (T.up.all (compatibleTest k.up.up r.up readsId.snd)))))

end Tests

/-- Following the verifier pattern in `CodeGenerationUnfixedVariableLocationsFixedBoundMemNP`,
check decoding before using the table test. Here a single decoding check on the packed pair
rejects both malformed inputs and malformed certificates. -/
private theorem verifier :
    ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) = true ↔
      ∃ i T, bitDecode x = some i ∧ bitDecode w = some T ∧ WellFormed i ∧ Traces i T := by
  obtain ⟨g, hg, spec⟩ := tableTest
  let accept (s : List Bool) :=
    (bitDecode (α := TopologicalMinorTestingInstance × List Row) s).isSome && g s
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have graph := polyDecodable_prod polyDecodable_nat (polyDecodable_list pair)
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pair)
    graph)
  have cert := polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod polyDecodable_nat
    pair))
  refine ⟨fun z => accept (delimit z.1 ++ z.2), ?_, fun x w => ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have pack := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    have check := IsPolyTime.combine Bool.and (polyDecodable_prod inst cert _ pack) (pack.comp hg)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw check fun ⟨x, w⟩ => ?_
    rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, accept]
  · have ok (s : List Bool) : accept s = true ↔
        ∃ z : TopologicalMinorTestingInstance × List Row,
          bitDecode s = some z ∧ WellFormed z.1 ∧ Traces z.1 z.2 := by
      cases h : bitDecode (α := TopologicalMinorTestingInstance × List Row) s with
      | none => simp [accept, h]
      | some z => simp [accept, h, spec s z h]
    rw [ok, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    cases hx : bitDecode (α := TopologicalMinorTestingInstance) x <;>
      cases hw : bitDecode (α := List Row) w <;> simp [hx, hw]

/-! ### Bit length and membership -/

private theorem short {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    (ht : Traces i T) (hlen : T.length ≤ i.2.2.2.length * (i.2.1.length + 1))
    (hb : ∀ r ∈ T, r.1 ∈ i.2.2.2 ∧ r.2.2.2 < i.1) :
    (bitEncode T).length ≤ 33 * (x.length + 1) ^ 3 := by
  have hE := decoded_middle_list_length_le hx
  have hF : i.2.2.2.length ≤ x.length :=
    (decoded_snd_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))
  have hn : i.1.size ≤ x.length + 1 := by
    have h : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [← h]
    exact (size_decodeNat_le _).trans (by have := length_frames x; omega)
  have size {a : ℕ} (ha : a < i.1) : a.size ≤ x.length + 1 :=
    (Nat.size_le_size ha.le).trans hn
  have row (r : Row) (hr : r ∈ T) : (bitEncode r).length ≤ 11 * (x.length + 1) + 5 := by
    obtain ⟨he, hd⟩ := hb r hr
    obtain ⟨ha, hb, -⟩ := hw.2.2 _ he
    obtain ⟨hs, hv, -⟩ := ht.2.2 r hr
    have h₁ := size (ha.trans_le ht.1)
    have h₂ := size (hb.trans_le ht.1)
    have h₃ := size hs
    have h₄ := size hv
    have h₅ := size hd
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    omega
  have hT := hlen.trans (Nat.mul_le_mul hF (Nat.succ_le_succ hE))
  refine (length_encode_list_le T _ row).trans ((Nat.mul_le_mul_right _ hT).trans ?_)
  generalize x.length = m
  nlinarith [Nat.zero_le (m ^ 3)]

/-- **TOPOLOGICAL MINOR TESTING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem topologicalMinorTesting_mem_NP :
    topologicalMinorTestingDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hV, spec⟩ := verifier
  refine ⟨Polynomial.C 33 * (Polynomial.X + 1) ^ 3, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := TopologicalMinorTestingInstance) x with
  | none => simp [topologicalMinorTestingDec, hx, spec]
  | some i =>
    simp only [topologicalMinorTestingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, ht, hlen, hb⟩ := complete hf
      exact ⟨bitEncode T, by simpa using short hx hw ht hlen hb,
        (spec _ _).mpr ⟨i, T, hx, bitDecode_bitEncode T, hw, ht⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, T, hj, -, hw, ht⟩ := (spec _ _).mp h
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact ⟨hw, sound hw ht⟩

end MetaMathlibExt.Complexity.NPComplete.TopologicalMinorTesting
