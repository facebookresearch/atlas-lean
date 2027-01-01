/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolutionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BALANCED MINIMUM EVOLUTION belongs to NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

private abbrev Inst := BalancedMinimumEvolutionInstance
private abbrev Lf (n : ℕ) := Fin n × ℝ × ℕ
private abbrev Pr (n : ℕ) := Fin n × Fin n × ℝ × ℕ

-- For a subtree, store each leaf's label and 2^depth, and each pair's labels and 2^distance.
-- A join multiplies these powers and a fixed factor instead of exponentiating by input data.
private abbrev Record := List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)
private abbrev Cert := ℕ × List ℕ × List Record

private def leafCode {n : ℕ} (p : Lf n) : ℕ × ℕ := (p.1.val, 2 ^ p.2.2)
private def pairCode {n : ℕ} (p : Pr n) : ℕ × ℕ × ℕ := (p.1.val, p.2.1.val, 2 ^ p.2.2.2)
private def record {n : ℕ} (t : RTree (Fin n)) : Record :=
  (t.leaves.map leafCode, t.pairs.map pairCode)

private def joinPairs (k : ℕ) (a b : Record) :=
  a.2 ++ b.2 ++ a.1.flatMap fun p => b.1.map fun q => (p.1, q.1, p.2 * q.2 * 2 ^ k)

private def joinRecord (a b : Record) : Record :=
  ((a.1 ++ b.1).map fun p => (p.1, p.2 * 2), joinPairs 2 a b)

private theorem joinEq {n : ℕ} (a b : RTree (Fin n)) (u v : ℝ) :
    joinRecord (record a) (record b) = record (.node u a v b) := by
  simp [joinRecord, joinPairs, record, RTree.leaves, RTree.pairs, List.flatMap_map,
    List.map_flatMap, Function.comp_def, leafCode, pairCode, pow_add]

private theorem rootEq {n : ℕ} (t : UTree (Fin n)) :
    joinPairs 1 (record t.left) (record t.right) = t.pairs.map pairCode := by
  simp [joinPairs, record, UTree.pairs, List.flatMap_map, List.map_flatMap, Function.comp_def,
    leafCode, pairCode, pow_add]

private theorem leavesPos {n : ℕ} (a : RTree (Fin n)) : 0 < a.leaves.length := by
  induction a with
  | leaf => simp [RTree.leaves]
  | node _ _ _ _ ih _ => simp only [RTree.leaves, List.length_append, List.length_map]; omega

private def baseOK (n : ℕ) (s : Record) :=
  let i := (s.1.headD (0, 0)).1
  decide (i < n) && decide (s = ([(i, 1)], []))

private def forkOK (s a b : Record) :=
  decide (a.1.length < s.1.length) && decide (b.1.length < s.1.length) &&
    decide (s = joinRecord a b)

private def derived (n : ℕ) (ss : List Record) (s : Record) :=
  baseOK n s || ss.any fun a => ss.any fun b => forkOK s a b

-- The strict decreases exclude circular justifications, even in an unordered table.
private theorem realize {n : ℕ} {ss : List Record} (h : ∀ s ∈ ss, derived n ss s = true)
    {s : Record} (hs : s ∈ ss) : ∃ t : RTree (Fin n), s = record t := by
  induction s using (measure fun a : Record => a.1.length).wf.induction with
  | h s ih =>
    have hd := h s hs
    simp only [derived, Bool.or_eq_true, List.any_eq_true] at hd
    rcases hd with h₀ | ⟨a, ha, b, hb, hf⟩
    · simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at h₀
      exact ⟨.leaf ⟨_, h₀.1⟩, by simpa [record, RTree.leaves, RTree.pairs, leafCode] using h₀.2⟩
    · simp only [forkOK, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨l, hl⟩ := ih a hf.1.1 ha
      obtain ⟨r, hr⟩ := ih b hf.1.2 hb
      exact ⟨.node 0 l 0 r, by rw [hf.2, hl, hr, joinEq l r 0 0]⟩

private def trace {n : ℕ} : RTree (Fin n) → List Record
  | .leaf x => [record (.leaf x)]
  | .node u l v r => record (.node u l v r) :: trace l ++ trace r

private theorem topMem {n : ℕ} (t : RTree (Fin n)) : record t ∈ trace t := by
  cases t <;> simp [trace]

private theorem traceDerived {n : ℕ} (t : RTree (Fin n)) {ss : List Record} (ht : trace t ⊆ ss)
    {s : Record} (hs : s ∈ trace t) : derived n ss s = true := by
  induction t with
  | leaf x =>
    rw [trace, List.mem_singleton] at hs
    simp [hs, derived, baseOK, record, RTree.leaves, RTree.pairs, leafCode]
  | node u l v r il ir =>
    have hl : trace l ⊆ ss := fun _ h => ht (by simp [trace, h])
    have hr : trace r ⊆ ss := fun _ h => ht (by simp [trace, h])
    simp only [trace, List.mem_append, List.mem_cons] at hs
    rcases hs with (rfl | hs) | hs
    · simp only [derived, Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨_, hl (topMem l), _, hr (topMem r), ?_⟩
      rw [forkOK, joinEq l r u v]
      simp [record, RTree.leaves, leavesPos]
    · exact il hl hs
    · exact ir hr hs

-- Use the same lookup as `entry` before we have bounds on the indices.
private def atPos (i : Inst) (a b : ℕ) := (i.2.1.getD a []).getD b (0, 1)

-- Enumerate positions from the matrix itself, not from the untrusted binary count.
private def wfOK (i : Inst) :=
  let js := List.range i.2.1.length
  decide (i.2.1.length = i.1) &&
    (i.2.1.all fun r => decide (r.length = i.1) && r.all fun q => decide (0 < q.2)) &&
    (js.all fun a => decide ((atPos i a a).1 = 0)) &&
    (js.all fun a => js.all fun b =>
      decide ((atPos i a b).1 * (atPos i b a).2 = (atPos i b a).1 * (atPos i a b).2)) &&
    decide (0 < i.2.2.2)

private theorem wfIff (i : Inst) : wfOK i = true ↔ WellFormed i := by
  simp only [wfOK, WellFormed, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  apply and_congr_right
  intro h
  simp only [h, ← List.map_coe_finRange_eq_range, List.all_map, Function.comp_def]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq]
  rfl

private def labelsOK (i : Inst) (a b : Record) :=
  let ls := (a.1 ++ b.1).map Prod.fst
  decide (ls.length = i.1) && (List.range i.2.1.length).all fun j => decide (j ∈ ls)

private theorem labelsIff {i : Inst} (hw : WellFormed i) (t : UTree (Fin i.1)) :
    labelsOK i (record t.left) (record t.right) = true ↔ t.labels.Perm (List.finRange i.1) := by
  have he : ((record t.left).1 ++ (record t.right).1).map Prod.fst = t.labels.map Fin.val := by
    simp [record, UTree.labels, leafCode, Function.comp_def]
  simp only [labelsOK, he, List.length_map, hw.1, ← List.map_coe_finRange_eq_range,
    List.all_eq_true, List.forall_mem_map, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [List.mem_map, Fin.val_inj, exists_eq_right]
  constructor
  · rintro ⟨hl, h⟩
    exact ((List.subperm_of_subset (List.nodup_finRange _) (fun a _ => h a)).perm_of_length_le
      (by simp [hl])).symm
  · intro h
    exact ⟨by simpa using h.length_eq, fun a => h.mem_iff.mpr (List.mem_finRange a)⟩

-- Clear all denominators at once. A witness gives a common scale and the exact scaled
-- contribution of each pair, in the same order as the tree's list of pairs.
private def num (i : Inst) (p : Pr i.1) := (entry i p.1 p.2.1).1 * 2
private def divisor (i : Inst) (p : Pr i.1) := (entry i p.1 p.2.1).2 * 2 ^ p.2.2.2
private def Scaled (i : Inst) (d : ℕ) (p : Pr i.1) (w : ℕ) := w * divisor i p = d * num i p
private def Paid (i : Inst) (t : UTree (Fin i.1)) (d : ℕ) (ws : List ℕ) :=
  0 < d ∧ List.Forall₂ (Scaled i d) t.pairs ws ∧ ws.sum * i.2.2.2 ≤ d * i.2.2.1

private theorem entryPos {i : Inst} (hw : WellFormed i) (a b : Fin i.1) :
    0 < (entry i a b).2 := by
  have ha : a.val < i.2.1.length := by rw [hw.1]; exact a.isLt
  have hr := hw.2.1 _ (List.getElem_mem ha)
  have hb : b.val < i.2.1[a.val].length := by rw [hr.1]; exact b.isLt
  simpa [entry, List.getD_eq_getElem?_getD, ha, hb] using hr.2 _ (List.getElem_mem hb)

private theorem divisorPos {i : Inst} (hw : WellFormed i) (p : Pr i.1) : 0 < divisor i p :=
  Nat.mul_pos (entryPos hw _ _) (by positivity)

private theorem valueIff {i : Inst} (hw : WellFormed i) {t : UTree (Fin i.1)}
    {d : ℕ} {ws : List ℕ} (hd : 0 < d) (hp : List.Forall₂ (Scaled i d) t.pairs ws) :
    ws.sum * i.2.2.2 ≤ d * i.2.2.1 ↔ t.bmeLength (dissim i) ≤ (i.2.2.1 : ℝ) / i.2.2.2 := by
  have hsym (a b : Fin i.1) : dissim i b a = dissim i a b := by
    apply (div_eq_div_iff (by exact_mod_cast (entryPos hw b a).ne')
      (by exact_mod_cast (entryPos hw a b).ne')).mpr
    exact_mod_cast hw.2.2.2.1 b a
  have hs : (ws.sum : ℝ) = (d : ℝ) * t.bmeLength (dissim i) := by
    unfold UTree.bmeLength
    rw [Nat.cast_list_sum, ← List.sum_map_mul_left]
    generalize t.pairs = ps at hp ⊢
    induction hp with
    | nil => simp
    | @cons p w ps ws he _ ih =>
      simp only [List.map_cons, List.sum_cons, ih, hsym p.1 p.2.1]
      congr 1
      have hh : (w : ℝ) * ((entry i p.1 p.2.1).2 * (2 : ℝ) ^ p.2.2.2) =
          d * ((entry i p.1 p.2.1).1 * (2 : ℝ)) := by
        unfold Scaled divisor num at he
        exact_mod_cast he
      have hb : (0 : ℝ) < (entry i p.1 p.2.1).2 := by exact_mod_cast entryPos hw _ _
      unfold pauplinCoeff dissim
      field_simp
      nlinarith only [hh]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : (0 : ℝ) < i.2.2.2 := by exact_mod_cast hw.2.2.2.2
  rw [le_div_iff₀ hL, ← mul_le_mul_iff_right₀ hd', ← mul_assoc, ← hs]
  exact_mod_cast Iff.rfl

private def weightOK (i : Inst) (d : ℕ) (p : ℕ × ℕ × ℕ) (w : ℕ) :=
  let u := atPos i p.1 p.2.1
  decide (w * (u.2 * p.2.2) = d * (u.1 * 2))

private def scoreOK (i : Inst) (d : ℕ) (ws : List ℕ) (ps : List (ℕ × ℕ × ℕ)) :=
  decide (0 < d) &&
    ((decide (ps.length = ws.length) && (ps.zip ws).all fun pw => weightOK i d pw.1 pw.2) &&
      decide (ws.sum * i.2.2.2 ≤ d * i.2.2.1))

private theorem scoreIff (i : Inst) (d : ℕ) (t : UTree (Fin i.1)) (ws : List ℕ) :
    scoreOK i d ws (t.pairs.map pairCode) = true ↔ Paid i t d ws := by
  have he (ps : List (ℕ × ℕ × ℕ)) :
      (ps.length = ws.length ∧ ∀ pw ∈ ps.zip ws, weightOK i d pw.1 pw.2 = true) ↔
        List.Forall₂ (fun p w => weightOK i d p w = true) ps ws := by
    rw [List.forall₂_iff_zip]
    exact and_congr_right fun _ => ⟨fun h _ _ hm => h _ hm, fun h ⟨_, _⟩ hm => h hm⟩
  simp only [scoreOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, he,
    List.forall₂_map_left_iff, Paid]
  simp only [weightOK, decide_eq_true_eq]
  rfl

private def atRoot (i : Inst) (d : ℕ) (ws : List ℕ) (a b : Record) :=
  labelsOK i a b && scoreOK i d ws (joinPairs 1 a b)

private def verify (p : Inst × Cert) :=
  let ss := p.2.2.2
  wfOK p.1 && (ss.all (derived p.1.1 ss) &&
    ss.any fun a => ss.any fun b => atRoot p.1 p.2.1 p.2.2.1 a b)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyVerify : PolyRaw verify := by
  unfold verify derived baseOK forkOK joinRecord atRoot labelsOK scoreOK weightOK wfOK atPos
    joinPairs
  fun_prop

private theorem atRootIff {i : Inst} (hw : WellFormed i) (d : ℕ) (ws : List ℕ)
    (t : UTree (Fin i.1)) :
    atRoot i d ws (record t.left) (record t.right) = true ↔
      t.labels.Perm (List.finRange i.1) ∧ Paid i t d ws := by
  rw [atRoot, Bool.and_eq_true, labelsIff hw t, rootEq t, scoreIff]

private theorem sound (i : Inst) (w : Cert) (h : verify (i, w) = true) :
    WellFormed i ∧ BalancedMinimumEvolutionFeasible i := by
  simp only [verify, Bool.and_eq_true, wfIff, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hw, hz, a, ha, b, hb, h⟩ := h
  obtain ⟨l, rfl⟩ := realize hz ha
  obtain ⟨r, rfl⟩ := realize hz hb
  let t : UTree (Fin i.1) := ⟨l, 0, r⟩
  obtain ⟨hl, hd, hp, hv⟩ := (atRootIff hw _ _ t).mp h
  exact ⟨hw, t, hl, (valueIff hw (t := t) hd hp).mp hv⟩

private def witness {n : ℕ} (t : UTree (Fin n)) (d : ℕ) (ws : List ℕ) : Cert :=
  (d, ws, trace t.left ++ trace t.right)

private theorem accept {i : Inst} (hw : WellFormed i)
    {t : UTree (Fin i.1)} (hl : t.labels.Perm (List.finRange i.1))
    {d : ℕ} {ws : List ℕ} (hp : Paid i t d ws) : verify (i, witness t d ws) = true := by
  simp only [verify, witness, Bool.and_eq_true, wfIff, List.all_eq_true, List.any_eq_true]
  refine ⟨hw, ?_, _, List.mem_append_left _ (topMem t.left), _,
    List.mem_append_right _ (topMem t.right), (atRootIff hw d ws t).mpr ⟨hl, hp⟩⟩
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact traceDerived t.left (fun _ => List.mem_append_left _) h
  · exact traceDerived t.right (fun _ => List.mem_append_right _) h

private def Within {n : ℕ} (ps : List (Pr n)) (m : ℕ) :=
  ps.length ≤ m * m ∧ ∀ p ∈ ps, p.2.2.2 ≤ m

private theorem pairBounds {n : ℕ} {l r : RTree (Fin n)}
    (hl : Within l.pairs l.leaves.length) (hr : Within r.pairs r.leaves.length)
    (dl : ∀ p ∈ l.leaves, p.2.2 < l.leaves.length)
    (dr : ∀ q ∈ r.leaves, q.2.2 < r.leaves.length)
    (d : Lf n → Lf n → ℝ) (k : ℕ) (hk : k ≤ 2) :
    Within (l.pairs ++ r.pairs ++ l.leaves.flatMap fun p =>
      r.leaves.map fun q => (p.1, q.1, d p q, p.2.2 + q.2.2 + k))
      (l.leaves.length + r.leaves.length) := by
  constructor
  · simp only [List.length_append, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, Nat.add_mul, Nat.mul_add]
    have := hl.1
    have := hr.1
    omega
  · intro p hp
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hp
    rcases hp with (hp | hp) | ⟨a, ha, b, hb, rfl⟩
    · exact (hl.2 _ hp).trans (Nat.le_add_right _ _)
    · exact (hr.2 _ hp).trans (Nat.le_add_left _ _)
    · have := dl a ha
      have := dr b hb
      dsimp
      omega

private theorem treeBounds {n : ℕ} (t : RTree (Fin n)) :
    Within t.pairs t.leaves.length ∧ (∀ p ∈ t.leaves, p.2.2 < t.leaves.length) ∧
    (trace t).length < 2 * t.leaves.length := by
  induction t with
  | leaf => simp [RTree.leaves, RTree.pairs, Within, trace]
  | node u l v r il ir =>
    simp only [RTree.leaves, List.length_append, List.length_map]
    refine ⟨pairBounds il.1 ir.1 il.2.1 ir.2.1 (fun p q => p.2.1 + u + v + q.2.1) 2 le_rfl,
      ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · have := il.2.1 a ha
        have := leavesPos r
        dsimp
        omega
      · have := ir.2.1 b hb
        have := leavesPos l
        dsimp
        omega
    · simp only [trace, List.length_append, List.length_cons]
      have := il.2.2
      have := ir.2.2
      omega

private abbrev recordBound (N : ℕ) :=
  2 * (N * (2 * (3 * N + 2) + 1)) + 1 + N * N * (2 * (5 * N + 3) + 1)

private theorem recordLength {n N : ℕ} (hn : n ≤ N) (t : RTree (Fin n))
    (ht : t.leaves.length ≤ N) : (bitEncode (record t)).length ≤ recordBound N := by
  have hv (x : Fin n) : x.val.size ≤ N := Nat.size_le.mpr
    ((x.isLt.trans_le hn).trans Nat.lt_two_pow_self)
  obtain ⟨⟨hs, hp⟩, hl, -⟩ := treeBounds t
  have ha := PolyRaw.length_encode_list_le (t.leaves.map leafCode) (3 * N + 2) fun x h => by
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp h
    simp only [leafCode, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      Nat.size_pow]
    have := hv p.1
    have := hl p hm
    omega
  have hb := PolyRaw.length_encode_list_le (t.pairs.map pairCode) (5 * N + 3) fun x h => by
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp h
    simp only [pairCode, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      Nat.size_pow]
    have := hv p.1
    have := hv p.2.1
    have := hp p hm
    omega
  rw [List.length_map] at ha hb
  have h₁ := ha.trans (Nat.mul_le_mul_right _ ht)
  have h₂ := hb.trans (Nat.mul_le_mul_right _ (hs.trans (Nat.mul_le_mul ht ht)))
  simp only [record, PolyRaw.length_encode_prod, recordBound]
  omega

private theorem inTrace {n N : ℕ} (hn : n ≤ N) (t : RTree (Fin n))
    (ht : t.leaves.length ≤ N) (a : Record) (ha : a ∈ trace t) :
    (bitEncode a).length ≤ recordBound N := by
  induction t with
  | leaf x =>
    rw [trace, List.mem_singleton] at ha
    exact ha ▸ recordLength hn _ ht
  | node u l v r il ir =>
    simp only [trace, List.mem_append, List.mem_cons] at ha
    rcases ha with (rfl | ha) | ha
    · exact recordLength hn _ ht
    · simp only [RTree.leaves, List.length_append, List.length_map] at ht
      exact il (by omega) ha
    · simp only [RTree.leaves, List.length_append, List.length_map] at ht
      exact ir (by omega) ha

private theorem inputWidth (i : Inst) (a b : Fin i.1) :
    (entry i a b).1.size ≤ (bitEncode i).length + 1 ∧
    (entry i a b).2.size ≤ (bitEncode i).length + 1 := by
  have hm := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hr := PolyRaw.length_encode_getD_le i.2.1 a []
  have h := PolyRaw.length_encode_getD_le (i.2.1.getD a []) b (0, 1)
  simp only [PolyRaw.encode_nil, List.length_nil] at hr
  change (bitEncode (entry i a b)).length ≤ _ + 2 at h
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.length_bitEncode] at h
  omega

private theorem commonScale {i : Inst} (hw : WellFormed i)
    {t : UTree (Fin i.1)} (hp : Within t.pairs (bitEncode i).length) :
    let N := (bitEncode i).length
    ∃ d ws, 0 < d ∧ List.Forall₂ (Scaled i d) t.pairs ws ∧
      d.size ≤ 1 + N * N * (2 * N + 2) ∧ ∀ w ∈ ws, w.size ≤ d.size + (N + 3) := by
  intro N
  let ds := t.pairs.map (divisor i)
  let d := ds.prod
  let pay := fun p => d / divisor i p * num i p
  have hd : 0 < d := List.prod_pos fun a ha => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
    exact divisorPos hw _
  refine ⟨d, t.pairs.map pay, hd, ?_, ?_, ?_⟩
  · have h (p) (hp : p ∈ t.pairs) : Scaled i d p (pay p) := by
      have hdiv : divisor i p ∣ d := List.dvd_prod (List.mem_map_of_mem hp)
      unfold Scaled pay
      rw [mul_right_comm, Nat.div_mul_cancel hdiv]
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact h
  · have hs (ps : List (Pr i.1)) (hs : ∀ p ∈ ps, p.2.2.2 ≤ N) :
        (ps.map (divisor i)).prod.size ≤ 1 + ps.length * (2 * N + 2) := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        have h₁ := hs p (by simp)
        have h₂ := (inputWidth i p.1 p.2.1).2
        have h₃ := ih (fun a ha => hs a (by simp [ha]))
        rw [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
        apply (size_mul_le _ _).trans
        have h₄ := size_mul_le (entry i p.1 p.2.1).2 (2 ^ p.2.2.2)
        rw [Nat.size_pow] at h₄
        simp only [divisor] at h₃ ⊢
        omega
    exact (hs t.pairs hp.2).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.1) _)
  · intro w h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    apply (size_mul_le _ _).trans
    refine Nat.add_le_add (Nat.size_le_size (Nat.div_le_self _ _)) ((size_mul_le _ _).trans ?_)
    have := (inputWidth i p.1 p.2.1).1
    change (entry i p.1 p.2.1).1.size + 2 ≤ _
    omega

open Polynomial (X C) in
private noncomputable def bound : Polynomial ℕ :=
  let m := C 2 * (X * (C 2 * (C 3 * X + C 2) + 1)) + 1 +
    X * X * (C 2 * (C 5 * X + C 3) + 1)
  let d := 1 + X * X * (C 2 * X + C 2)
  C 2 * d + 1 + (C 2 * (X * X * (C 2 * (d + (X + C 3)) + 1)) + 1 +
    C 2 * X * (C 2 * m + 1))

private theorem complete {i : Inst} (hw : WellFormed i) (hf : BalancedMinimumEvolutionFeasible i) :
    ∃ w, verify (i, w) = true ∧ (bitEncode w).length ≤ bound.eval (bitEncode i).length := by
  obtain ⟨t, ht, hv⟩ := hf
  let N := (bitEncode i).length
  have hn : i.1 ≤ N := hw.1 ▸ (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hl : t.left.leaves.length + t.right.leaves.length ≤ N := by
    simpa [UTree.labels] using ht.length_eq.le.trans
      (show (List.finRange i.1).length ≤ N by simpa using hn)
  obtain ⟨pl, dl, tl⟩ := treeBounds t.left
  obtain ⟨pr, dr, tr⟩ := treeBounds t.right
  have hps : Within t.pairs N := by
    have h := pairBounds pl pr dl dr (fun p q => p.2.1 + t.len + q.2.1) 1 (by decide)
    exact ⟨h.1.trans (Nat.mul_le_mul hl hl), fun p hp => (h.2 p hp).trans hl⟩
  obtain ⟨d, ws, hd, hp, hdb, hwb⟩ := commonScale hw (t := t) hps
  refine ⟨witness t d ws, accept hw ht ⟨hd, hp, (valueIff hw (t := t) hd hp).mpr hv⟩, ?_⟩
  let D := 1 + N * N * (2 * N + 2)
  have hs := PolyRaw.length_encode_list_le ws (D + (N + 3)) fun w h => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (hwb w h).trans (Nat.add_le_add_right hdb _)
  have hwlen := hs.trans (Nat.mul_le_mul_right _ (hp.length_eq.symm.le.trans hps.1))
  have hrec := PolyRaw.length_encode_list_le (trace t.left ++ trace t.right) (recordBound N)
    fun a ha => by
      rcases List.mem_append.mp ha with h | h
      · exact inTrace hn t.left (by omega) a h
      · exact inTrace hn t.right (by omega) a h
  have htl : (trace t.left ++ trace t.right).length ≤ 2 * N := by
    rw [List.length_append]
    omega
  have htab := hrec.trans (Nat.mul_le_mul_right _ htl)
  conv_lhs => simp only [witness, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hdb) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hwlen) _) htab)

/-- **BALANCED MINIMUM EVOLUTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem balancedMinimumEvolution_mem_NP :
    balancedMinimumEvolutionDec ∈ Cslib.Complexity.NP := by
  classical
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cr : PolyCanonical Record := polyCanonical_prod (polyCanonical_list cp)
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat cp))
  have dr : PolyDecodable Record := polyDecodable_prod (polyDecodable_list dp)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat dp))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BalancedMinimumEvolutionFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list cp)) cp))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list dp)) dp))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list polyCanonical_nat) (polyCanonical_list cr)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) (polyDecodable_list dr)))
    ?_ polyVerify sound bound (fun _ h => complete h.1 h.2)
  intro x
  cases hx : bitDecode (α := Inst) x <;> simp [balancedMinimumEvolutionDec, hx]

end MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution
