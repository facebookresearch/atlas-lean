/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ODD HOLE THROUGH A GIVEN VERTEX is NP-complete

Source:
D. Bienstock, "On the complexity of testing for odd holes and induced odd paths", Discrete
Mathematics 90 (1991), 85-92, doi:10.1016/0012-365X(91)90098-M, and "Corrigendum", Discrete
Mathematics 102 (1992), 109;
M. Chudnovsky, A. Scott, P. Seymour and S. Spirkl, "Detecting an odd hole", Journal of the ACM
67 (2020), Article 5, doi:10.1145/3375720 (arXiv:1903.00208; Section 1: "D. Bienstock [2, 3]
showed that testing if a graph has an odd hole containing a given vertex is NP-complete").
-/
module

public import CSLibExt.Complexity.NPComplete.OddHoleThroughVertexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Enum
import Mathlib.Data.List.FinRange

/-!
# ODD HOLE THROUGH A GIVEN VERTEX is NP-complete

INSTANCE: a graph `G = (V, E)` and a vertex `v ∈ V`. QUESTION: does `G` have an odd hole
containing `v`, i.e., an induced cycle of odd length at least `5` through `v`?

Chudnovsky, Scott, Seymour and Spirkl (Section 1): "A hole of `G` is an induced subgraph of `G`
that is a cycle of length at least four", and "D. Bienstock [2, 3] showed that testing if a graph
has an odd hole containing a given vertex is NP-complete" (in contrast, they show that testing
for an odd hole anywhere in the graph is polynomial).

A hole of length `k` is an induced copy of Mathlib's `SimpleGraph.cycleGraph k`: a graph
embedding `cycleGraph k ↪g G` (`SimpleGraph.Embedding`, an injective map that preserves and
reflects adjacency, so the copy is induced, i.e. chordless). The hole is odd when `k` is odd, and
it contains `v` when `v` is the image of one of its vertices. The given vertex is a natural number
`v < n`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.OddHoleThroughVertex

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity (PolyManyOneRed)
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness (colorable_target_iff convF_encodeE gad gad_good reduceCol_range)
open GraphColoring.Transducer (convF isPolyTime_convF)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-! ### Cycles and lists of edges -/

private abbrev Edges := List (ℕ × ℕ)

-- Positions `a` and `b` are neighbors on a cycle of length `k`.
private def Cyc (k a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = k) ∨ (b = 0 ∧ a + 1 = k)

private theorem cycle_iff {k : ℕ} (hk : 4 ≤ k) (a b : Fin k) :
    (SimpleGraph.cycleGraph k).Adj a b ↔ Cyc k a b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have next (a b : Fin (m + 4)) : a - b = 1 ↔ b.val + 1 = a ∨ a.val = 0 ∧ b.val + 1 = m + 4 := by
    rw [sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add, Fin.val_one]
    by_cases h : b.val + 1 = m + 4
    · rw [h, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [SimpleGraph.cycleGraph_adj, next, next]
  unfold Cyc
  omega

private theorem exists_adj {k : ℕ} (hk : 4 ≤ k) (a : Fin k) :
    ∃ b, (SimpleGraph.cycleGraph k).Adj a b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨a + 1, SimpleGraph.cycleGraph_adj.mpr (.inr (add_sub_cancel_left a 1))⟩

-- The graph on all natural numbers with the listed edges.
private def listGraph (F : Edges) : SimpleGraph ℕ := .fromRel fun u w => (u, w) ∈ F

private theorem graph_eq_comap (i : OddHoleThroughVertexInstance) :
    Graph i = (listGraph i.2.1).comap Fin.val := by
  ext a b
  exact and_congr_left' (not_congr Fin.ext_iff)

/-! ### Polynomial-time predicates -/

section Predicates

open PolyRaw (const fst ite length listFlatMap natAdd nil singleton snd snd_fst snd_snd zipIdx)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {P Q R : α → Prop}

private theorem poly_filter {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw p) : PolyRaw fun a => (l a).filter fun b => p (a, b) := by
  refine (listFlatMap (f := fun a b => if p (a, b) then [b] else []) hl
    (ite hp (singleton snd) nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => by_cases h : p (a, b) <;> simp [h, ih]

-- The predicate `P` has a polynomial-time test.
private def PolyPred (P : α → Prop) : Prop := ∃ p : α → Bool, PolyRaw p ∧ ∀ a, p a = true ↔ P a

namespace PolyPred

private theorem comp {S : β → Prop} (hS : PolyPred S) {f : α → β} (hf : PolyRaw f) :
    PolyPred fun a => S (f a) :=
  have ⟨_, hp, h⟩ := hS
  ⟨_, hf.comp hp, fun _ => h _⟩

-- Every Boolean operation on two predicates.
private theorem op (f : Bool → Bool → Bool) (hP : PolyPred P) (hQ : PolyPred Q)
    (h : ∀ a p q, (p = true ↔ P a) → (q = true ↔ Q a) → (f p q = true ↔ R a)) : PolyPred R := by
  obtain ⟨p, hp, hP⟩ := hP
  obtain ⟨q, hq, hQ⟩ := hQ
  exact ⟨_, PolyRaw.boolOp f hp hq, fun a => h a _ _ (hP a) (hQ a)⟩

private theorem congr (hP : PolyPred P) (h : ∀ a, P a ↔ Q a) : PolyPred Q :=
  op (fun p _ => p) hP hP fun a _ _ hp _ => hp.trans (h a)

private theorem not (hP : PolyPred P) : PolyPred fun a => ¬ P a :=
  op (fun p _ => !p) hP hP fun _ p _ h _ => by cases p <;> simp_all

private theorem and (hP : PolyPred P) (hQ : PolyPred Q) : PolyPred fun a => P a ∧ Q a :=
  op (fun p q => p && q) hP hQ fun _ p q h h' => by cases p <;> cases q <;> simp_all

private theorem or (hP : PolyPred P) (hQ : PolyPred Q) : PolyPred fun a => P a ∨ Q a :=
  op (fun p q => p || q) hP hQ fun _ p q h h' => by cases p <;> cases q <;> simp_all

private theorem iff (hP : PolyPred P) (hQ : PolyPred Q) : PolyPred fun a => (P a ↔ Q a) :=
  op (fun p q => p == q) hP hQ fun _ p q h h' => by cases p <;> cases q <;> simp_all

private theorem eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyPred fun a => f a = g a := ⟨_, (hf.pair hg).comp PolyRaw.natEq, by simp⟩

private theorem lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyPred fun a => f a < g a := ⟨_, (hf.pair hg).comp PolyRaw.natLt, by simp⟩

private theorem all {l : α → List β} (hl : PolyRaw l) {S : α → β → Prop}
    (hS : PolyPred fun q : α × β => S q.1 q.2) : PolyPred fun a => ∀ b ∈ l a, S a b := by
  obtain ⟨p, hp, hS⟩ := hS.not
  -- No element fails the test.
  refine (eq ((poly_filter hl hp).comp length) (const 0)).congr fun a => ?_
  simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, hS, not_not]

private theorem mem {F : α → Edges} {u w : α → ℕ} (hF : PolyRaw F) (hu : PolyRaw u)
    (hw : PolyRaw w) : PolyPred fun a => (u a, w a) ∈ F a := by
  refine (all hF (S := fun a e => ¬ (e.1 = u a ∧ e.2 = w a))
    ((eq snd_fst (fst.comp hu)).and (eq snd_snd (fst.comp hw))).not).not.congr fun a => ?_
  simp only [not_forall, not_not]
  exact ⟨fun ⟨_, he, h₁, h₂⟩ => h₁ ▸ h₂ ▸ he, fun h => ⟨_, h, rfl, rfl⟩⟩

private theorem adj {F : α → Edges} {u w : α → ℕ} (hF : PolyRaw F) (hu : PolyRaw u)
    (hw : PolyRaw w) : PolyPred fun a => (listGraph (F a)).Adj (u a) (w a) :=
  (eq hu hw).not.and ((mem hF hu hw).or (mem hF hw hu))

private theorem cyc {k a b : α → ℕ} (hk : PolyRaw k) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyPred fun x => Cyc (k x) (a x) (b x) :=
  have ha' := natAdd ha (const 1)
  have hb' := natAdd hb (const 1)
  (eq ha' hb).or ((eq hb' ha).or
    (((eq ha (const 0)).and (eq hb' hk)).or ((eq hb (const 0)).and (eq ha' hk))))

private theorem nodup : PolyPred fun E : Edges => E.Nodup := by
  have x : PolyRaw fun q : (Edges × (ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => q.1.2 := fst.comp snd
  have y : PolyRaw fun q : (Edges × (ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => q.2 := snd
  refine (all zipIdx (S := fun E x => ∀ y ∈ E.zipIdx,
      ¬ (x.1.1 = y.1.1 ∧ x.1.2 = y.1.2) ∨ x.2 = y.2) (all (fst.comp zipIdx)
    (S := fun (q : Edges × (ℕ × ℕ) × ℕ) y => ¬ (q.2.1.1 = y.1.1 ∧ q.2.1.2 = y.1.2) ∨ q.2.2 = y.2)
    (((eq ((x.comp fst).comp fst) ((y.comp fst).comp fst)).and
      (eq ((x.comp fst).comp snd) ((y.comp fst).comp snd))).not.or
        (eq (x.comp snd) (y.comp snd))))).congr fun E => ?_
  simp only [List.forall_mem_zipIdx', ← Prod.ext_iff, List.nodup_iff_injective_getElem,
    Function.Injective, Fin.forall_iff, Fin.mk.injEq, or_iff_not_imp_left, not_not]

private theorem wellFormed : PolyPred WellFormed := by
  let I := OddHoleThroughVertexInstance
  have e₁ : PolyRaw fun q : I × ℕ × ℕ => q.2.1 := snd_fst
  have e₂ : PolyRaw fun q : I × ℕ × ℕ => q.2.2 := snd_snd
  have n : PolyRaw fun q : I × ℕ × ℕ => q.1.1 := fst.comp fst
  have E : PolyRaw fun q : I × ℕ × ℕ => q.1.2.1 := fst.comp snd_fst
  exact ((nodup.comp snd_fst).and (all snd_fst
    (S := fun i e => e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1)
    ((lt e₁ n).and ((lt e₂ n).and ((eq e₁ e₂).not.and (mem E e₂ e₁).not))))).and (lt snd_snd fst)

private theorem decide [DecidablePred P] (hP : PolyPred P) :
    PolyRaw fun a => Decidable.decide (P a) := by
  obtain ⟨p, hp, hP⟩ := hP
  exact hp.congr fun a => by rw [Bool.eq_iff_iff, hP, decide_eq_true_iff]

end PolyPred

end Predicates

/-! ### Certificates -/

-- The list `T` gives the vertices of an odd hole through the given vertex, in cyclic order.
private def Valid (i : OddHoleThroughVertexInstance) (T : List ℕ) : Prop :=
  3 < T.length ∧ 2 * (T.length / 2) + 1 = T.length ∧ i.2.2 ∈ T ∧ (∀ u ∈ T, u < i.1) ∧
    ∀ x ∈ T.zipIdx, ∀ y ∈ T.zipIdx, ((listGraph i.2.1).Adj x.1 y.1 ↔ Cyc T.length x.2 y.2)

private theorem feasible_of_valid {i : OddHoleThroughVertexInstance} {T : List ℕ}
    (h : Valid i T) : OddHoleThroughVertexFeasible i := by
  obtain ⟨hk, hodd, hv, hlt, hadj⟩ := h
  simp only [List.forall_mem_zipIdx'] at hadj
  -- Two places with the same vertex have the same neighbors, and the length is at least 5.
  have hinj (a b : ℕ) (ha : a < T.length) (hb : b < T.length) (hab : T[a] = T[b]) : a = b := by
    have same (c : ℕ) (hc : c < T.length) (h : Cyc T.length a c) : Cyc T.length b c := by
      rwa [← hadj b hb c hc, ← hab, hadj a ha c hc]
    have next := same (if a + 1 = T.length then 0 else a + 1) (by split <;> omega)
      (by unfold Cyc; split <;> omega)
    have prev := same (if a = 0 then T.length - 1 else a - 1) (by split <;> omega)
      (by unfold Cyc; split <;> omega)
    unfold Cyc at next prev
    split at next <;> split at prev <;> omega
  obtain ⟨x, hx, hxv⟩ := List.mem_iff_getElem.mp hv
  refine ⟨T.length, hk, ⟨T.length / 2, hodd.symm⟩, ⟨⟨fun a => ⟨T[a], hlt _ (List.getElem_mem _)⟩,
    fun a b hab => Fin.ext (hinj a b a.isLt b.isLt (congrArg Fin.val hab))⟩, fun {a b} => ?_⟩,
      ⟨x, hx⟩, hxv⟩
  rw [cycle_iff hk, graph_eq_comap]
  exact hadj a a.isLt b b.isLt

private theorem exists_valid {i : OddHoleThroughVertexInstance}
    (h : OddHoleThroughVertexFeasible i) :
    ∃ T, Valid i T ∧ T.length ≤ 2 * i.2.1.length := by
  rw [OddHoleThroughVertexFeasible, graph_eq_comap] at h
  obtain ⟨k, hk, ⟨d, hd⟩, f, x, hx⟩ := h
  refine ⟨List.ofFn fun a => (f a).val, ⟨?_, ?_, List.mem_ofFn.mpr ⟨x, hx⟩, ?_, ?_⟩, ?_⟩
  · rwa [List.length_ofFn]
  · rw [List.length_ofFn]
    omega
  · intro u hu
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hu
    exact (f a).isLt
  · simp only [List.forall_mem_zipIdx', List.length_ofFn, List.getElem_ofFn]
    intro a ha b hb
    exact f.map_rel_iff.trans (cycle_iff hk ⟨a, ha⟩ ⟨b, hb⟩)
  · have hsub : (List.ofFn fun a => (f a).val) ⊆ i.2.1.flatMap fun e => [e.1, e.2] := by
      intro u hu
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hu
      obtain ⟨b, hab⟩ := exists_adj hk a
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact (f.map_rel_iff.mpr hab).2.elim (fun h => ⟨_, h, .inl rfl⟩) fun h => ⟨_, h, .inr rfl⟩
    have hn := (List.nodup_ofFn.mpr (Fin.val_injective.comp f.injective)).subperm hsub
    simpa [List.length_flatMap, mul_comm] using hn.length_le

/-! ### Membership in NP -/

open PolyRaw PolyPred in
private theorem polyPred_valid :
    PolyPred fun q : OddHoleThroughVertexInstance × List ℕ => Valid q.1 q.2 := by
  let C := OddHoleThroughVertexInstance × List ℕ
  have T : PolyRaw fun q : C => q.2 := snd
  have k := T.comp length
  have hT : PolyRaw fun q : C => q.2.zipIdx := T.comp zipIdx
  have x : PolyRaw fun q : (C × ℕ × ℕ) × ℕ × ℕ => q.1.2 := fst.comp snd
  have E : PolyRaw fun q : (C × ℕ × ℕ) × ℕ × ℕ => q.1.1.1.2.1 :=
    (fst.comp fst).comp (fst.comp snd_fst)
  refine (lt (const 3) k).and ((eq (natAdd (natMul (const 2) (natDiv k (const 2))) (const 1)) k).and
    (.and ?_ (.and (all T (S := fun q u => u < q.1.1) (lt snd (fst.comp (fst.comp fst)))) ?_)))
  · exact (all T (S := fun q u => ¬ u = q.1.2.2)
      (eq snd (fst.comp (fst.comp snd_snd))).not).not.congr fun q => by simp
  · exact all hT (S := fun q x => ∀ y ∈ q.2.zipIdx,
      ((listGraph q.1.2.1).Adj x.1 y.1 ↔ Cyc q.2.length x.2 y.2)) (all (fst.comp hT)
        (S := fun (q : C × ℕ × ℕ) y =>
          ((listGraph q.1.1.2.1).Adj q.2.1 y.1 ↔ Cyc q.1.2.length q.2.2 y.2))
        ((adj E (x.comp fst) snd_fst).iff
          (cyc ((fst.comp fst).comp k) (x.comp snd) snd_snd)))

private theorem length_certificate_le {x : List Bool} {i : OddHoleThroughVertexInstance}
    (hx : bitDecode x = some i) {T : List ℕ} (hl : T.length ≤ 2 * i.2.1.length)
    (hT : ∀ u ∈ T, u < i.1) :
    (bitEncode T).length ≤ (10 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval x.length := by
  have hE : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length + 1 := by
    rw [← Option.some.inj (decode_pair_fields hx).1, ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    have := length_normalizeNat_le (firstFrame x)
    have := length_frames x
    omega
  have h := list_nat_encode_length_le T (x.length + 1) fun u hu =>
    (Nat.size_le_size (hT u hu).le).trans hn
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith [Nat.mul_le_mul_right (2 * (x.length + 1) + 1) (hl.trans (Nat.mul_le_mul_left 2 hE))]

private theorem oddHoleThroughVertex_mem_NP :
    oddHoleThroughVertexDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  obtain ⟨p, hp, hP⟩ := (PolyPred.wellFormed.comp PolyRaw.fst).and polyPred_valid
  -- The verifier decodes the input and the certificate as one pair.
  have canonical : PolyCanonical (OddHoleThroughVertexInstance × List ℕ) :=
    have n := polyCanonical_nat
    polyCanonical_prod (polyCanonical_prod n (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod n n)) n)) (polyCanonical_list n)
  have decodable : PolyDecodable (OddHoleThroughVertexInstance × List ℕ) :=
    have n := polyDecodable_nat
    polyDecodable_prod (polyDecodable_prod n (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod n n)) n)) (polyDecodable_list n)
  have join : PolyRaw fun q : List Bool × List Bool => delimit q.1 ++ q.2 :=
    (PolyRaw.fst.comp (.of_bits StreamScan.polyDelimit)).append PolyRaw.snd
  refine ⟨10 * (Polynomial.X + 1) ^ 2, fun q => (bitDecode (delimit q.1 ++ q.2)).elim false p,
    (join.comp (.of_bits (PolyRaw.decodeElim canonical decodable hp false))).isPolyTime,
    fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => ?_⟩⟩
  · cases hi : bitDecode (α := OddHoleThroughVertexInstance) x with
    | none => simp [oddHoleThroughVertexDec, hi] at hx
    | some i =>
      simp only [oddHoleThroughVertexDec, hi, decide_eq_true_eq] at hx
      obtain ⟨T, hT, hl⟩ := exists_valid hx.2
      refine ⟨bitEncode T, length_certificate_le hi hl hT.2.2.2.1, ?_⟩
      have h : bitDecode (delimit x ++ bitEncode T) = some (i, T) := by
        rw [ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hi,
          Option.bind_some, bitDecode_bitEncode, Option.map_some]
      simp only [h, Option.elim_some]
      exact (hP (i, T)).mpr ⟨hx.1, hT⟩
  · cases hq : bitDecode (α := OddHoleThroughVertexInstance × List ℕ) (delimit x ++ w) with
    | none => simp [hq] at hw
    | some q =>
      simp only [hq, Option.elim_some] at hw
      obtain ⟨hwf, hT⟩ := (hP q).mp hw
      have hi := (decode_pair_fields hq).1
      rw [firstFrame_delimit] at hi
      simp only [oddHoleThroughVertexDec, hi, decide_eq_true_eq]
      exact ⟨hwf, feasible_of_valid hT⟩

/-! ### The graph -/

-- The vertices of the graph of a list `E` of edges on the vertices `0, …, K - 1`. Two tracks start
-- at the ends of the path `p 0, v, s, t`. In layer `i < K`, the first one goes from `p i` through
-- `P i c` to `p (i + 1)` and the second one passes `A i c` and then `B i c`, for a color `c`. The
-- first track then goes from `p (K + j)` through `L j c` to `p (K + j + 1)` for each edge `E[j]`,
-- and meets the second one at `A K 0`.
private inductive Vtx
  | v | s | t
  | p (i : ℕ)
  | P (i : ℕ) (c : Fin 3)
  | A (i : ℕ) (c : Fin 3)
  | B (i : ℕ) (c : Fin 3)
  | L (j : ℕ) (c : Fin 3)

-- The vertex `L j c` says that the first endpoint of the edge `E[j]` has color `c` and that the
-- second one does not. The color `d` of the vertex `i` conflicts with it.
private def Conflict (E : Edges) (j : ℕ) (c : Fin 3) (i : ℕ) (d : Fin 3) : Prop :=
  ∃ h : j < E.length, (c ≠ d ∧ i = E[j].1) ∨ (c = d ∧ i = E[j].2)

-- The pairs of adjacent vertices, each in at least one of its two orders.
@[reducible] private def Rel (K : ℕ) (E : Edges) : Vtx → Vtx → Prop
  | .v, .p i => i = 0
  | .v, .s => True
  | .s, .t => True
  | .t, .A i _ => i = 0
  | .P i _, .p j => i < K ∧ (j = i ∨ j = i + 1)
  | .P i c, .A j d => i < K ∧ j = i ∧ c ≠ d
  | .P i c, .B j d => i < K ∧ j = i ∧ c ≠ d
  | .A i c, .B j d => i < K ∧ j = i ∧ c = d
  | .B i c, .B j d => i < K ∧ j = i ∧ c ≠ d
  | .B i _, .A j _ => i < K ∧ j = i + 1
  | .L j _, .p i => j < E.length ∧ (i = K + j ∨ i = K + j + 1)
  | .L j c, .P i d => Conflict E j c i d
  | .L j c, .B i d => Conflict E j c i d
  | .p i, .A j c => i = K + E.length ∧ j = K ∧ c = 0
  | _, _ => False

private def Adj (K : ℕ) (E : Edges) (x y : Vtx) : Prop := Rel K E x y ∨ Rel K E y x

-- The vertices `g 0, …, g (k - 1)` form an induced cycle, in this order.
private structure IsHole (K : ℕ) (E : Edges) (k : ℕ) (g : ℕ → Vtx) : Prop where
  inj : ∀ a < k, ∀ b < k, g a = g b → a = b
  adj : ∀ a < k, ∀ b < k, (Adj K E (g a) (g b) ↔ Cyc k a b)

/-! ### From an odd hole to a coloring -/

section Coloring

variable {K : ℕ} {E : Edges} {k r : ℕ} {g : ℕ → Vtx}

private theorem IsHole.next (h : IsHole K E k g) {a : ℕ} (b : ℕ) {x : Vtx} (hx : g a = x)
    (hab : a + 1 = b ∨ b + 1 = a := by omega) (ha : a < k := by omega) (hb : b < k := by omega) :
    Rel K E x (g b) ∨ Rel K E (g b) x := by
  subst hx
  exact (h.adj a ha b hb).mpr (hab.imp_right Or.inl)

-- Two rules to exclude a vertex: none occurs twice on the hole, and the hole has no chord.
private theorem IsHole.taken {p : Prop} (h : IsHole K E k g) {a b : ℕ} {x : Vtx} (hx : g a = x)
    (hy : g b = x) (ha : a < k := by omega) (hb : b < k := by omega) (hab : a ≠ b := by omega) :
    p :=
  absurd (h.inj a ha b hb (hx.trans hy.symm)) hab

private theorem IsHole.chord {p : Prop} (h : IsHole K E k g) {a b : ℕ} {x y : Vtx} (hx : g a = x)
    (hy : g b = y) (hxy : Rel K E x y) (ha : a < k := by omega) (hb : b < k := by omega)
    (hab : ¬ Cyc k a b := by unfold Cyc; omega) : p := by
  subst hx hy
  exact absurd ((h.adj a ha b hb).mp (Or.inl hxy)) hab

-- Both tracks pass the layers below `i`, with the same colors.
private def Stage (k : ℕ) (g : ℕ → Vtx) (i : ℕ) : Prop :=
  4 * i + 5 ≤ k ∧ g (2 * i + 1) = .p i ∧ ∀ j < i, g (2 * j + 1) = .p j ∧
    ∃ c, g (2 * j + 2) = .P j c ∧ g (k - (2 * j + 3)) = .A j c ∧ g (k - (2 * j + 4)) = .B j c

private theorem stage_succ (h : IsHole K E k g) (hk : k = 2 * r + 1) (h0 : g 0 = .v)
    (hs : g (k - 1) = .s) (ht : g (k - 2) = .t) {i : ℕ} (hi : i < K) (S : Stage k g i) :
    Stage k g (i + 1) := by
  obtain ⟨hki, hp, hprev⟩ := S
  -- The first track goes from `p i` to a vertex `P i b`.
  obtain ⟨b, hb⟩ : ∃ b, g (2 * i + 2) = .P i b := by
    have hx := h.next (2 * i + 2) hp
    generalize hy : g (2 * i + 2) = y at hx
    cases y with
    | v => exact h.taken h0 hy
    | A j c => simp only [Rel, or_false] at hx; omega
    | L j c => simp only [Rel, false_or] at hx; omega
    | P j c =>
      simp only [Rel, false_or] at hx
      obtain ⟨hj, rfl | rfl⟩ := hx
      · exact ⟨c, rfl⟩
      · exact h.chord hy (hprev j (by omega)).1 ⟨hj, .inl rfl⟩
    | _ => simp [Rel] at hx
  -- The second track goes from its end to a vertex `A i c`.
  obtain ⟨c, hc⟩ : ∃ c, g (k - (2 * i + 3)) = .A i c := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hx := h.next (k - 3) ht
      generalize hy : g (k - 3) = y at hx
      cases y with
      | s => exact h.taken hs hy
      | A j c =>
        simp only [Rel, or_false] at hx
        exact ⟨c, by rw [hx]⟩
      | _ => simp [Rel] at hx
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨hpj, d, hP, hA, hB⟩ := hprev j (by omega)
      have hx := h.next (k - (2 * (j + 1) + 3)) hB
      generalize hy : g (k - (2 * (j + 1) + 3)) = y at hx
      cases y with
      | A l c =>
        simp only [Rel] at hx
        rcases hx with ⟨-, rfl⟩ | ⟨-, rfl, rfl⟩
        · exact ⟨c, rfl⟩
        · exact h.taken hA hy
      | P l c =>
        simp only [Rel, false_or] at hx
        obtain ⟨hl, rfl, -⟩ := hx
        exact h.chord hy hpj ⟨hl, .inl rfl⟩
      | B l c =>
        obtain ⟨rfl, hne⟩ : l = j ∧ c ≠ d := by
          simp only [Rel] at hx
          rcases hx with ⟨-, rfl, hne⟩ | ⟨-, rfl, hne⟩
          · exact ⟨rfl, hne.symm⟩
          · exact ⟨rfl, hne⟩
        exact h.chord hP hy ⟨by omega, rfl, hne.symm⟩
      | L l c =>
        simp only [Rel, false_or] at hx
        exact h.chord hy hP hx
      | _ => simp [Rel] at hx
  -- With two different colors, the tracks would close an even cycle.
  obtain rfl : c = b := by
    by_contra hne
    exact h.chord hb hc ⟨hi, rfl, Ne.symm hne⟩
  -- The second track goes on to `B i c`.
  have hB : g (k - (2 * i + 4)) = .B i c := by
    have hx := h.next (k - (2 * i + 4)) hc
    generalize hy : g (k - (2 * i + 4)) = y at hx
    cases y with
    | t => exact h.taken ht hy
    | p j => simp only [Rel, false_or] at hx; omega
    | P j d =>
      simp only [Rel, false_or] at hx
      obtain ⟨-, rfl, -⟩ := hx
      exact h.chord hy hp ⟨hi, .inl rfl⟩
    | B j d =>
      simp only [Rel] at hx
      rcases hx with ⟨-, rfl, rfl⟩ | ⟨hj, rfl⟩
      · rfl
      · obtain ⟨-, e, -, -, hBj⟩ := hprev j (by omega)
        by_cases hde : d = e
        · subst hde
          exact h.taken hBj hy
        · exact h.chord hy hBj ⟨by omega, rfl, hde⟩
    | _ => simp [Rel] at hx
  -- The first track goes on to `p (i + 1)`.
  have hp' : g (2 * i + 3) = .p (i + 1) := by
    have hx := h.next (2 * i + 3) hb
    generalize hy : g (2 * i + 3) = y at hx
    cases y with
    | p j =>
      simp only [Rel, or_false] at hx
      obtain ⟨-, rfl | rfl⟩ := hx
      · exact h.taken hp hy
      · rfl
    | A j d =>
      simp only [Rel, or_false] at hx
      obtain ⟨-, rfl, -⟩ := hx
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact h.chord ht hy rfl
      · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        obtain ⟨-, e, -, -, hBl⟩ := hprev l (by omega)
        exact h.chord hBl hy ⟨by omega, rfl⟩
    | B j d =>
      simp only [Rel, or_false] at hx
      obtain ⟨-, rfl, hne⟩ := hx
      exact h.chord hy hB ⟨hi, rfl, hne.symm⟩
    | L j d =>
      simp only [Rel, false_or] at hx
      exact h.chord hy hB hx
    | _ => simp [Rel] at hx
  have hne₁ : 2 * i + 2 ≠ k - (2 * i + 3) := fun e => by rw [← e, hb] at hc; cases hc
  have hne₂ : 2 * i + 3 ≠ k - (2 * i + 4) := fun e => by rw [← e, hp'] at hB; cases hB
  refine ⟨by omega, hp', fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact hprev j hj
  · exact ⟨hp, c, hb, hc, hB⟩

-- After the layers of the vertices, the first track passes those of the first `j` edges.
private def EdgeStage (K k : ℕ) (g : ℕ → Vtx) (j : ℕ) : Prop :=
  4 * K + 2 * j + 5 ≤ k ∧ g (2 * (K + j) + 1) = .p (K + j) ∧
    ∀ l < j, g (2 * (K + l) + 1) = .p (K + l) ∧ ∃ c, g (2 * (K + l) + 2) = .L l c

private theorem edgeStage_succ (h : IsHole K E k g) (hk : k = 2 * r + 1) (hK : 0 < K)
    (hE : ∀ e ∈ E, e.1 < K ∧ e.2 < K) (S : Stage k g K) {j : ℕ} (hj : j < E.length)
    (T : EdgeStage K k g j) : EdgeStage K k g (j + 1) := by
  obtain ⟨hki, hp, hprev⟩ := T
  obtain ⟨-, -, hcol⟩ := S
  have lt_of_conflict {i : ℕ} {c d : Fin 3} (hc : Conflict E j c i d) : i < K := by
    obtain ⟨hl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hc
    · exact (hE _ (List.getElem_mem hl)).1
    · exact (hE _ (List.getElem_mem hl)).2
  obtain ⟨c, hc⟩ : ∃ c, g (2 * (K + j) + 2) = .L j c := by
    have hx := h.next (2 * (K + j) + 2) hp
    generalize hy : g (2 * (K + j) + 2) = y at hx
    cases y with
    | v => simp only [Rel, false_or] at hx; omega
    | A i c => simp only [Rel, or_false] at hx; omega
    | P i c =>
      simp only [Rel, false_or] at hx
      exact h.chord hy (hcol i hx.1).1 ⟨hx.1, .inl rfl⟩
    | L l c =>
      simp only [Rel, false_or] at hx
      by_cases hlj : l = j
      · subst hlj; exact ⟨c, rfl⟩
      · exact h.chord hy (hprev l (by omega)).1 ⟨hx.1, .inl rfl⟩
    | _ => simp [Rel] at hx
  have hp' : g (2 * (K + j) + 3) = .p (K + j + 1) := by
    have hx := h.next (2 * (K + j) + 3) hc
    generalize hy : g (2 * (K + j) + 3) = y at hx
    cases y with
    | p i =>
      simp only [Rel, or_false] at hx
      obtain ⟨-, rfl | rfl⟩ := hx
      · exact h.taken hp hy
      · rfl
    | P i d =>
      simp only [Rel, or_false] at hx
      have hi := lt_of_conflict hx
      exact h.chord hy (hcol i hi).1 ⟨hi, .inl rfl⟩
    | B i d =>
      simp only [Rel, or_false] at hx
      have hi := lt_of_conflict hx
      obtain ⟨-, b, hP, -, -⟩ := hcol i hi
      by_cases hd : b = d
      · subst hd
        exact h.chord hc hP hx
      · exact h.chord hP hy ⟨hi, rfl, hd⟩
    | _ => simp [Rel] at hx
  have hne : 2 * (K + j) + 3 ≠ k - (2 * (K - 1) + 4) := fun e => by
    obtain ⟨-, b, -, -, hB⟩ := hcol (K - 1) (by omega)
    rw [← e, hp'] at hB
    cases hB
  refine ⟨by omega, hp', fun l hl => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
  · exact hprev l hl
  · exact ⟨hp, c, hc⟩

private theorem coloring_of_oriented (h : IsHole K E k g) (hk : k = 2 * r + 1) (hk4 : 4 ≤ k)
    (hK : 0 < K) (hE : ∀ e ∈ E, e.1 < K ∧ e.2 < K) (h0 : g 0 = .v) (h1 : g 1 = .p 0)
    (hs : g (k - 1) = .s) : ∃ c, ColProper c E := by
  have ht : g (k - 2) = .t := by
    have hx := h.next (k - 2) hs
    generalize hy : g (k - 2) = y at hx
    cases y with
    | v => exact h.taken h0 hy
    | t => rfl
    | _ => simp [Rel] at hx
  have S : ∀ i ≤ K, Stage k g i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨by omega, h1, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ i ih => exact fun hi => stage_succ h hk h0 hs ht (by omega) (ih (by omega))
  have T : ∀ j ≤ E.length, EdgeStage K k g j := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨(S K le_rfl).1, (S K le_rfl).2.1, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
    | succ j ih => exact fun hj => edgeStage_succ h hk hK hE (S K le_rfl) (by omega) (ih (by omega))
  obtain ⟨-, -, hcol⟩ := S K le_rfl
  obtain ⟨hbound, -, hlit⟩ := T E.length le_rfl
  have hex (i : ℕ) : ∃ c, i < K → g (2 * i + 2) = .P i c := by
    by_cases hi : i < K
    · obtain ⟨-, c, hc, -⟩ := hcol i hi
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun hi' => absurd hi' hi⟩
  choose c hc using hex
  refine ⟨c, fun e he heq => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨-, d, hd⟩ := hlit j hj
  have key (i : ℕ) (hi : i < K) (hconf : Conflict E j d i (c i)) : False :=
    h.chord hd (hc i hi) hconf
  by_cases hcd : c E[j].1 = d
  · exact key _ (hE _ he).2 ⟨hj, .inr ⟨heq ▸ hcd.symm, rfl⟩⟩
  · exact key _ (hE _ he).1 ⟨hj, .inl ⟨Ne.symm hcd, rfl⟩⟩

private theorem IsHole.reverse (h : IsHole K E k g) :
    IsHole K E k fun a => if a = 0 then g 0 else g (k - a) := by
  have hg (a : ℕ) : (if a = 0 then g 0 else g (k - a)) = g (if a = 0 then 0 else k - a) := by
    split <;> rfl
  constructor
  · intro a ha b hb hab
    simp only [hg] at hab
    have := h.inj _ (by split <;> omega) _ (by split <;> omega) hab
    split at this <;> split at this <;> omega
  · intro a ha b hb
    simp only [hg]
    rw [h.adj _ (by split <;> omega) _ (by split <;> omega)]
    unfold Cyc
    split <;> split <;> omega

-- Every odd hole through `v` gives a proper 3-coloring.
private theorem coloring_of_hole (h : IsHole K E k g) (hk : Odd k) (hk4 : 4 ≤ k) (hK : 0 < K)
    (hE : ∀ e ∈ E, e.1 < K ∧ e.2 < K) (h0 : g 0 = .v) :
    ∃ c, ColProper c E := by
  obtain ⟨r, hr⟩ := hk
  have nbr (a : ℕ) (ha : a < k) (hc : Cyc k 0 a) : g a = .p 0 ∨ g a = .s := by
    have hx := (h.adj 0 (by omega) a ha).mpr hc
    rw [h0] at hx
    unfold Adj at hx
    generalize g a = y at hx
    cases y <;> simp_all [Rel]
  have h1 := nbr 1 (by omega) (.inl rfl)
  have h2 := nbr (k - 1) (by omega) (.inr (.inr (.inl ⟨rfl, by omega⟩)))
  have hne (x : Vtx) (ha : g 1 = x) : g (k - 1) ≠ x := fun hb =>
    h.taken ha hb
  rcases h1 with h1 | h1
  · exact coloring_of_oriented h hr hk4 hK hE h0 h1 (h2.resolve_left (hne _ h1))
  · refine coloring_of_oriented h.reverse hr hk4 hK hE h0 (h2.resolve_right (hne _ h1)) ?_
    rw [ite_eq_right (by omega), show k - (k - 1) = 1 by omega]
    exact h1

end Coloring

/-! ### From a coloring to an odd hole -/

section Hole

variable {K k : ℕ} {E : Edges} {b : ℕ → Fin 3}

-- The place of a vertex on a hole of length `k` that uses it. It does not depend on the colors.
private def place (K k : ℕ) : Vtx → ℕ
  | .v => 0
  | .s => k - 1
  | .t => k - 2
  | .p i => 2 * i + 1
  | .P i _ => 2 * i + 2
  | .L j _ => 2 * (K + j) + 2
  | .A i _ => k - (2 * i + 3)
  | .B i _ => k - (2 * i + 4)

-- The vertices on the hole of a coloring `b`.
private def Chosen (K : ℕ) (E : Edges) (b : ℕ → Fin 3) : Vtx → Prop
  | .p i => i ≤ K + E.length
  | .P i c => i < K ∧ c = b i
  | .L j c => ∃ h : j < E.length, c = b E[j].1
  | .A i c => i ≤ K ∧ c = if i < K then b i else 0
  | .B i c => i < K ∧ c = b i
  | _ => True

private theorem not_conflict (hb : ColProper b E) {j i : ℕ} {c : Fin 3}
    (hc : ∃ h : j < E.length, c = b E[j].1) : ¬ Conflict E j c i (b i) := by
  obtain ⟨hj, rfl⟩ := hc
  rintro ⟨_, ⟨hne, rfl⟩ | ⟨he, rfl⟩⟩
  · exact hne rfl
  · exact hb _ (List.getElem_mem hj) he

private theorem cyc_of_rel (hK : 0 < K) (hb : ColProper b E)
    (hk : k = 4 * K + 2 * E.length + 5) {x y : Vtx} (hx : Chosen K E b x) (hy : Chosen K E b y)
    (h : Rel K E x y) : Cyc k (place K k x) (place K k y) := by
  unfold Cyc
  cases x <;> cases y <;> simp only [Rel, Chosen, place, true_and] at * <;> try omega
  case P.A i c j d => exact absurd (by rw [hx.2, hy.2, h.2.1, ite_eq_left hx.1]) h.2.2
  case P.B i c j d => exact absurd (by rw [hx.2, hy.2, h.2.1]) h.2.2
  case B.B i c j d => exact absurd (by rw [hx.2, hy.2, h.2.1]) h.2.2
  case L.P j c i d | L.B j c i d => exact absurd (hy.2 ▸ h) (not_conflict hb hx)

private theorem adj_of_next (hK : 0 < K) (hk : k = 4 * K + 2 * E.length + 5) {x y : Vtx}
    (hx : Chosen K E b x) (hy : Chosen K E b y)
    (h : place K k x + 1 = place K k y ∨ (place K k x = 0 ∧ place K k y + 1 = k)) :
    Adj K E x y := by
  unfold Adj
  cases x <;> cases y <;> simp only [Rel, Chosen, place, true_and] at * <;> try omega
  case v.s => exact .inl trivial
  case t.s => exact .inr trivial
  case v.L | t.L | p.L | B.L => obtain ⟨hj, -⟩ := hy; omega
  case L.t | L.B => obtain ⟨hj, -⟩ := hx; omega
  case p.A i j c =>
    obtain rfl : j = K := by omega
    exact .inl ⟨by omega, rfl, by simpa using hy.2⟩
  case B.A i c j d =>
    rcases (by omega : j = i + 1 ∨ j = i) with rfl | rfl
    · exact .inl ⟨hx.1, rfl⟩
    · exact .inr ⟨hx.1, rfl, by rw [hx.2, hy.2, ite_eq_left hx.1]⟩

private theorem exists_place (hK : 0 < K) (hk : k = 4 * K + 2 * E.length + 5) {a : ℕ}
    (ha : a < k) : ∃ x, Chosen K E b x ∧ place K k x = a := by
  by_cases h₀ : a = 0
  · exact ⟨.v, trivial, h₀.symm⟩
  by_cases h₁ : a % 2 = 1 ∧ a ≤ 2 * (K + E.length) + 1
  · exact ⟨.p (a / 2), by simp only [Chosen]; omega, by simp only [place]; omega⟩
  by_cases h₂ : a % 2 = 0 ∧ a ≤ 2 * K
  · exact ⟨.P (a / 2 - 1) _, ⟨by omega, rfl⟩, by simp only [place]; omega⟩
  by_cases h₃ : a % 2 = 0 ∧ a ≤ 2 * (K + E.length)
  · exact ⟨.L (a / 2 - 1 - K) _, ⟨by omega, rfl⟩, by simp only [place]; omega⟩
  by_cases h₄ : a = k - 1
  · exact ⟨.s, trivial, h₄.symm⟩
  by_cases h₅ : a = k - 2
  · exact ⟨.t, trivial, h₅.symm⟩
  by_cases h₆ : a % 2 = 0
  · exact ⟨.A ((k - a - 3) / 2) _, ⟨by omega, rfl⟩, by simp only [place]; omega⟩
  · exact ⟨.B ((k - a - 4) / 2) _, ⟨by omega, rfl⟩, by simp only [place]; omega⟩

-- A proper 3-coloring gives an odd hole through `v`.
private theorem hole_of_coloring (hK : 0 < K) (hb : ColProper b E) :
    ∃ g, g 0 = .v ∧ (∀ a < 4 * K + 2 * E.length + 5, Chosen K E b (g a)) ∧
      IsHole K E (4 * K + 2 * E.length + 5) g := by
  obtain ⟨k, hk⟩ : ∃ k, k = 4 * K + 2 * E.length + 5 := ⟨_, rfl⟩
  rw [← hk]
  have hex (a : ℕ) : ∃ x, a < k → Chosen K E b x ∧ place K k x = a := by
    by_cases ha : a < k
    · obtain ⟨x, hx⟩ := exists_place (b := b) hK hk ha
      exact ⟨x, fun _ => hx⟩
    · exact ⟨.v, fun h => absurd h ha⟩
  choose g hg using hex
  refine ⟨g, ?_, fun a ha => (hg a ha).1, fun x hx y hy h => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨hc, h⟩ := hg 0 (by omega)
    generalize g 0 = z at hc h
    cases z <;> simp only [place, Chosen] at hc h <;> first | rfl | omega
  · rw [← (hg x hx).2, ← (hg y hy).2, h]
  · obtain ⟨cx, px⟩ := hg x hx
    obtain ⟨cy, py⟩ := hg y hy
    constructor
    · rintro (h | h)
      · have := cyc_of_rel hK hb hk cx cy h
        rwa [px, py] at this
      · have := cyc_of_rel hK hb hk cy cx h
        rw [px, py] at this
        unfold Cyc at this ⊢
        omega
    · rintro (h | h | h | h)
      · exact adj_of_next hK hk cx cy (by rw [px, py]; exact .inl h)
      · exact (adj_of_next hK hk cy cx (by rw [px, py]; exact .inl h)).symm
      · exact adj_of_next hK hk cx cy (by rw [px, py]; exact .inr h)
      · exact (adj_of_next hK hk cy cx (by rw [px, py]; exact .inr h)).symm

end Hole

/-! ### Simple graphs from lists of pairs -/

section Simplify

variable {n v : ℕ} {F : Edges}

-- The edges of `listGraph F` between numbers below `n`, each of them once.
private def simplify (n : ℕ) (F : Edges) : Edges :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter fun b => a < b ∧ ((a, b) ∈ F ∨ (b, a) ∈ F)).map fun b => (a, b)

private theorem mem_simplify {a b : ℕ} :
    (a, b) ∈ simplify n F ↔ a < n ∧ b < n ∧ a < b ∧ ((a, b) ∈ F ∨ (b, a) ∈ F) := by
  simp [simplify]

private theorem simplify_wellFormed (hv : v < n) : WellFormed (n, simplify n F, v) := by
  refine ⟨⟨List.nodup_flatMap.mpr ⟨fun a _ => (List.nodup_range.filter _).map
    fun _ _ h => (Prod.ext_iff.mp h).2, List.nodup_range.pairwise_of_forall_ne ?_⟩, ?_⟩, hv⟩
  · refine fun a _ c _ hne => List.disjoint_left.mpr fun x hx hx' => hne ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, h⟩ := List.mem_map.mp hx'
    exact (Prod.ext_iff.mp h).1.symm
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb, hab, -⟩ := mem_simplify.mp h
    exact ⟨ha, hb, hab.ne, fun h => hab.asymm (mem_simplify.mp h).2.2.1⟩

private theorem graph_simplify (a b : Fin n) :
    (Graph (n, simplify n F, v)).Adj a b ↔ (listGraph F).Adj a b := by
  rw [graph_eq_comap]
  simp only [listGraph, SimpleGraph.comap_adj, SimpleGraph.fromRel_adj, mem_simplify]
  refine and_congr_right fun hne => ⟨?_, fun h => ?_⟩
  · rintro (⟨-, -, -, h⟩ | ⟨-, -, -, h⟩)
    exacts [h, h.symm]
  · exact (lt_or_gt_of_ne hne).imp (fun hab => ⟨a.isLt, b.isLt, hab, h⟩)
      fun hab => ⟨b.isLt, a.isLt, hab, h.symm⟩

end Simplify

/-! ### The instance -/

section Instance

variable {K : ℕ} {E : Edges}

private def colors : List (Fin 3 × Fin 3) := List.finRange 3 ×ˢ List.finRange 3

private theorem mem_colors (q : Fin 3 × Fin 3) : q ∈ colors := by decide +revert

-- The pairs of `Rel` at the layer `i < K`, for a pair of colors.
private def colorArcs (i : ℕ) (q : Fin 3 × Fin 3) : List (Vtx × Vtx) :=
  (.B i q.1, .A (i + 1) q.2) ::
    if q.1 = q.2 then [(.P i q.1, .p i), (.P i q.1, .p (i + 1)), (.A i q.1, .B i q.1)]
    else [(.P i q.1, .A i q.2), (.P i q.1, .B i q.2), (.B i q.1, .B i q.2)]

-- The pairs of `Rel` at the layer of `E[j] = e`, for a pair of colors.
private def edgeArcs (K j : ℕ) (e : ℕ × ℕ) (q : Fin 3 × Fin 3) : List (Vtx × Vtx) :=
  if q.1 = q.2 then [(.L j q.1, .p (K + j)), (.L j q.1, .p (K + j + 1)), (.L j q.1, .P e.2 q.1),
    (.L j q.1, .B e.2 q.1)]
  else [(.L j q.1, .P e.1 q.2), (.L j q.1, .B e.1 q.2)]

private def endArcs (K m : ℕ) : List (Vtx × Vtx) :=
  (.p (K + m), .A K 0) :: (.v, .p 0) :: (.v, .s) :: (.s, .t) ::
    (List.finRange 3).map fun c => (.t, .A 0 c)

private def arcs (K : ℕ) (E : Edges) : List (Vtx × Vtx) :=
  ((List.range K).flatMap fun i => colors.flatMap (colorArcs i)) ++
    ((E.zipIdx.flatMap fun x => colors.flatMap (edgeArcs K x.2 x.1)) ++ endArcs K E.length)

private theorem mem_arcs {x y : Vtx} : (x, y) ∈ arcs K E ↔ Rel K E x y := by
  have h₁ (i : ℕ) (c d : Fin 3) : (x, y) ∈ colorArcs i (c, d) ↔ (x = .B i c ∧ y = .A (i + 1) d) ∨
      (c = d ∧ ((x = .P i c ∧ (y = .p i ∨ y = .p (i + 1))) ∨ (x = .A i c ∧ y = .B i c))) ∨
      (c ≠ d ∧ ((x = .P i c ∧ (y = .A i d ∨ y = .B i d)) ∨ (x = .B i c ∧ y = .B i d))) := by
    unfold colorArcs
    split <;> simp [*] <;> tauto
  have h₂ (j : ℕ) (e : ℕ × ℕ) (c d : Fin 3) : (x, y) ∈ edgeArcs K j e (c, d) ↔ x = .L j c ∧
      ((c = d ∧ (y = .p (K + j) ∨ y = .p (K + j + 1) ∨ y = .P e.2 c ∨ y = .B e.2 c)) ∨
        (c ≠ d ∧ (y = .P e.1 d ∨ y = .B e.1 d))) := by
    unfold edgeArcs
    split <;> simp [*] <;> tauto
  simp only [arcs, List.mem_append, List.mem_flatMap, List.mem_range, mem_colors, true_and,
    List.exists_mem_zipIdx']
  simp only [Prod.exists, h₁, h₂]
  clear h₁ h₂
  cases x <;> cases y <;> simp [endArcs, Rel, Conflict] <;> aesop

-- The number of a vertex is 32 times its index, plus a tag that gives its kind and its color.
private def code : Vtx → ℕ
  | .P i c => 32 * i + c
  | .L j c => 32 * j + 4 + c
  | .A i c => 32 * i + 8 + c
  | .B i c => 32 * i + 12 + c
  | .p i => 32 * i + 16
  | .v => 17
  | .s => 18
  | .t => 19

private theorem code_injective : Function.Injective code := by
  intro x y h
  cases x <;> cases y <;> simp only [code] at h <;> try first | rfl | omega
  all_goals
    simp only [Vtx.p.injEq, Vtx.P.injEq, Vtx.A.injEq, Vtx.B.injEq, Vtx.L.injEq]
    omega

private def pairs (K : ℕ) (E : Edges) : Edges := (arcs K E).map (Prod.map code code)

private def inst (K : ℕ) (E : Edges) : OddHoleThroughVertexInstance :=
  (32 * (K + E.length + 1), simplify (32 * (K + E.length + 1)) (pairs K E), 17)

private theorem inst_wellFormed : WellFormed (inst K E) := simplify_wellFormed (by omega)

private theorem graph_adj {a b : Fin (inst K E).1} {x y : Vtx} (hx : code x = a)
    (hy : code y = b) : (Graph (inst K E)).Adj a b ↔ Adj K E x y := by
  have hm (x y : Vtx) : (code x, code y) ∈ pairs K E ↔ Rel K E x y := by
    rw [← mem_arcs]
    exact List.mem_map_of_injective (code_injective.prodMap code_injective) (a := (x, y))
  refine (graph_simplify a b).trans ?_
  rw [← hx, ← hy, listGraph, SimpleGraph.fromRel_adj, hm, hm]
  refine ⟨And.right, fun h => ⟨fun hxy => ?_, h⟩⟩
  obtain rfl := code_injective hxy
  cases x <;> simp [Adj, Rel] at h

private theorem coloring_of_feasible (hK : 0 < K) (hE : ∀ e ∈ E, e.1 < K ∧ e.2 < K)
    (h : OddHoleThroughVertexFeasible (inst K E)) : ∃ c, ColProper c E := by
  obtain ⟨k, hk, hodd, f, x₀, hx₀⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hex (a : Fin (m + 2)) : ∃ x, code x = (f a).val := by
    obtain ⟨b, hab⟩ := exists_adj hk a
    rcases ((graph_simplify _ _).mp (f.map_rel_iff.mpr hab)).2 with h | h
    · obtain ⟨⟨x, y⟩, -, h⟩ := List.mem_map.mp h
      exact ⟨x, congrArg Prod.fst h⟩
    · obtain ⟨⟨x, y⟩, -, h⟩ := List.mem_map.mp h
      exact ⟨y, congrArg Prod.snd h⟩
  choose g hg using hex
  let t (a : ℕ) : Fin (m + 2) := Fin.ofNat (m + 2) a
  have ht {a : ℕ} (ha : a < m + 2) : (t a).val = a := Nat.mod_eq_of_lt ha
  refine coloring_of_hole (k := m + 2) (g := fun a => g (x₀ + t a)) ⟨?_, ?_⟩ hodd hk hK hE ?_
  · intro a ha b hb hab
    have h := f.injective (Fin.ext ((hg _).symm.trans ((congrArg code hab).trans (hg _))))
    rw [← ht ha, ← ht hb, add_left_cancel h]
  · intro a ha b hb
    rw [← graph_adj (hg _) (hg _), f.map_rel_iff, ← ht ha, ← ht hb, ← cycle_iff hk, ht ha, ht hb,
      SimpleGraph.cycleGraph_adj, SimpleGraph.cycleGraph_adj, add_sub_add_left_eq_sub,
      add_sub_add_left_eq_sub]
  · apply code_injective
    rw [hg, show t 0 = 0 from rfl, add_zero]
    exact hx₀

private theorem feasible_of_coloring (hK : 0 < K) {c : ℕ → Fin 3} (hc : ColProper c E) :
    OddHoleThroughVertexFeasible (inst K E) := by
  obtain ⟨g, h0, hmem, hg⟩ := hole_of_coloring hK hc
  obtain ⟨k, hk⟩ : ∃ k, k = 4 * K + 2 * E.length + 5 := ⟨_, rfl⟩
  rw [← hk] at hg hmem
  have hlt (a : Fin k) : code (g a) < 32 * (K + E.length + 1) := by
    have h := hmem a a.isLt
    generalize g a = x at h
    cases x <;> simp only [Chosen, code] at h ⊢ <;> try omega
    case L => obtain ⟨hj, -⟩ := h; omega
  refine ⟨k, by omega, ⟨2 * K + E.length + 2, by omega⟩, ⟨⟨fun a => ⟨code (g a), hlt a⟩, ?_⟩, ?_⟩,
    ⟨0, by omega⟩, congrArg code h0⟩
  · intro a b hab
    exact Fin.ext (hg.inj _ a.isLt _ b.isLt (code_injective (congrArg Fin.val hab)))
  · intro a b
    rw [cycle_iff (by omega), ← hg.adj a a.isLt b b.isLt]
    exact graph_adj rfl rfl

end Instance

/-! ### The reduction from 3-COLOR -/

section Writing

open PolyRaw (append cons const fst listFlatMap listMap natAdd natMul nil pair singleton snd
  snd_fst snd_snd)

variable {α : Type} [BitstringEncoding α] {i j k n : α → ℕ}

private theorem poly_simplify {F : α → Edges} (hn : PolyRaw n) (r : Polynomial ℕ)
    (hr : ∀ a, n a ≤ r.eval (bitEncode a).length) (hF : PolyRaw F) :
    PolyRaw fun a => simplify (n a) (F a) := by
  have hl := PolyRaw.range hn r hr
  have hu : PolyRaw fun q : (α × ℕ) × ℕ => q.1.2 := fst.comp snd
  have hF' : PolyRaw fun q : (α × ℕ) × ℕ => F q.1.1 := (fst.comp fst).comp hF
  have h := ((PolyPred.lt hu snd).and ((PolyPred.mem hF' hu snd).or (.mem hF' snd hu))).decide
  exact listFlatMap (f := fun a u => ((List.range (n a)).filter fun w =>
      u < w ∧ ((u, w) ∈ F a ∨ (w, u) ∈ F a)).map fun w => (u, w)) hl
    (listMap (f := fun (q : α × ℕ) w => (q.2, w)) (poly_filter (fst.comp hl) h) (pair hu snd))

private theorem poly_colors {γ : Type} [BitstringEncoding γ] {f : α → Fin 3 × Fin 3 → List γ}
    (hf : ∀ q, PolyRaw fun a => f a q) : PolyRaw fun a => colors.flatMap (f a) := by
  induction colors with
  | nil => exact nil
  | cons q l ih => exact (append (hf q) ih).congr fun a => List.flatMap_cons.symm

private theorem poly_tag (hi : PolyRaw i) (r : ℕ) : PolyRaw fun a => 32 * i a + r :=
  natAdd (natMul (const 32) hi) (const r)

private theorem poly_tag_color (hi : PolyRaw i) (r c : ℕ) : PolyRaw fun a => 32 * i a + r + c :=
  natAdd (poly_tag hi r) (const c)

private theorem poly_colorArcs (hi : PolyRaw i) (q : Fin 3 × Fin 3) :
    PolyRaw fun a => (colorArcs (i a) q).map (Prod.map code code) := by
  have hi' := natAdd hi (const 1)
  have hP := poly_tag hi q.1
  have hA (c : ℕ) := poly_tag_color hi 8 c
  have hB (c : ℕ) := poly_tag_color hi 12 c
  unfold colorArcs
  refine cons (pair (hB _) (poly_tag_color hi' 8 _)) ?_
  split
  · exact cons (pair hP (poly_tag hi 16)) (cons (pair hP (poly_tag hi' 16))
      (singleton (pair (hA _) (hB _))))
  · exact cons (pair hP (hA _)) (cons (pair hP (hB _)) (singleton (pair (hB _) (hB _))))

private theorem poly_edgeArcs {e : α → ℕ × ℕ} (hk : PolyRaw k) (hj : PolyRaw j) (he : PolyRaw e)
    (q : Fin 3 × Fin 3) :
    PolyRaw fun a => (edgeArcs (k a) (j a) (e a) q).map (Prod.map code code) := by
  have hL := poly_tag_color hj 4 q.1
  have hp := natAdd hk hj
  unfold edgeArcs
  split
  · exact cons (pair hL (poly_tag hp 16)) (cons (pair hL (poly_tag (natAdd hp (const 1)) 16))
      (cons (pair hL (poly_tag (he.comp snd) _))
        (singleton (pair hL (poly_tag_color (he.comp snd) 12 _)))))
  · exact cons (pair hL (poly_tag (he.comp fst) _))
      (singleton (pair hL (poly_tag_color (he.comp fst) 12 _)))

private theorem poly_pairs : PolyRaw fun p : List Bool × Edges => pairs p.1.length p.2 := by
  have hK : PolyRaw fun p : List Bool × Edges => p.1.length := fst.comp PolyRaw.length
  have hm : PolyRaw fun p : List Bool × Edges => p.2.length := snd.comp PolyRaw.length
  have h₁ := listFlatMap
    (f := fun _ i => colors.flatMap fun q => (colorArcs i q).map (Prod.map code code))
    (fst.comp PolyRaw.rangeLength) (poly_colors (poly_colorArcs (snd (α := List Bool × Edges))))
  have h₂ := PolyRaw.listFlatMapIdx (f := fun (p : List Bool × Edges) x =>
      colors.flatMap fun q => (edgeArcs p.1.length x.2 x.1 q).map (Prod.map code code)) snd
    (poly_colors (poly_edgeArcs (fst.comp hK) snd_snd snd_fst))
  have h₃ : PolyRaw fun p : List Bool × Edges =>
      (endArcs p.1.length p.2.length).map (Prod.map code code) :=
    cons (pair (poly_tag (natAdd hK hm) 16) (poly_tag_color hK 8 0)) (const _)
  refine (append h₁ (append h₂ h₃)).congr fun p => ?_
  simp only [pairs, arcs, List.map_append, List.map_flatMap]

private theorem poly_inst : PolyRaw fun p : List Bool × Edges => inst p.1.length p.2 := by
  have hn : PolyRaw fun p : List Bool × Edges => 32 * (p.1.length + p.2.length + 1) :=
    natMul (const 32) (natAdd (natAdd (fst.comp PolyRaw.length) (snd.comp PolyRaw.length))
      (const 1))
  refine pair hn (pair (poly_simplify hn (32 * (Polynomial.X + 1)) (fun p => ?_) poly_pairs)
    (const 17))
  have h₁ := PolyRaw.length_le_encode_list p.1
  have h₂ := PolyRaw.length_le_encode_list p.2
  simp [PolyRaw.encode_prod, length_delimit]
  omega

end Writing

-- SAT as a coloring problem: `convF` writes a list of edges in binary, on vertices that are
-- smaller than the length of the word it reads.
private theorem exists_source (x : List Bool) : ∃ n E,
    convF (reduceCol x) = bitEncode ((n, E, 3) : GraphColoringInstance) ∧
      0 < (reduceCol x).length ∧
        (∀ e ∈ E, e.1 < (reduceCol x).length ∧ e.2 < (reduceCol x).length) ∧
          (Cslib.CookLevin.satDec x = true ↔ ∃ c, ColProper c E) := by
  obtain ⟨n, es, hx, hes⟩ := reduceCol_range x
  have hn : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hes e he).1, (hes e he).2.1⟩
  have hE := (gad_good n es n le_rfl hn).2
  -- The word spends at least 3 letters on every edge.
  have hlen : n + 3 * es.length < (reduceCol x).length := by
    have := List.length_nsmul_le_sum (es.map fun e => e.1 + (e.2 + 1 + 1)) 3 fun k hk => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      have := (hes e he).2.2
      omega
    simp [hx, encodeE, List.length_flatMap] at this ⊢
    omega
  refine ⟨n + 3 * es.length, gad n es, ?_, by omega, fun e he => ?_, ?_⟩
  · rw [hx, convF_encodeE]
    rfl
  · have := hE e he
    omega
  · rw [satDec_eq_col3Dec_reduceCol, hx, col3Dec_encodeE_eq_true, and_iff_right hn,
      ← colorable_target_iff hes]
    exact colorable_iff_exists_colProper fun e he =>
      ⟨(hE e he).2.1, (hE e he).2.2.1, (hE e he).2.2.2.1⟩

private theorem satDec_polyManyOneRed_oddHoleThroughVertex :
    PolyManyOneRed Cslib.CookLevin.satDec oddHoleThroughVertexDec := by
  obtain ⟨F, hF, hinst⟩ := poly_inst
  -- The list of edges is the middle component of the word that `convF` writes.
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++
    firstFrame (afterFrame (convF (reduceCol x)))), ?_, fun x => ?_⟩
  · have h := isPolyTime_reduceCol.comp isPolyTime_convF
    exact (polyPack (isPolyTime_reduceCol.comp polyEncode)
      ((h.comp polyAfterFrame).comp polyFirstFrame)).comp hF
  · obtain ⟨n, E, hconv, hK, hE, hsat⟩ := exists_source x
    beta_reduce
    rw [Bool.eq_iff_iff, hsat, hconv, PolyRaw.encode_pair, afterFrame_delimit,
      PolyRaw.encode_pair, firstFrame_delimit, ← PolyRaw.encode_pair, hinst]
    simp only [oddHoleThroughVertexDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨fun ⟨c, hc⟩ => ⟨inst_wellFormed, feasible_of_coloring hK hc⟩,
      fun h => coloring_of_feasible hK hE h.2⟩

/-- **ODD HOLE THROUGH A GIVEN VERTEX is NP-complete.** Source: Bienstock (1991, 1992);
Chudnovsky, Scott, Seymour and Spirkl (2020), Section 1. -/
public theorem oddHoleThroughVertex_npComplete :
    oddHoleThroughVertexDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L oddHoleThroughVertexDec :=
  ⟨oddHoleThroughVertex_mem_NP, fun L hL =>
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL).trans
      satDec_polyManyOneRed_oddHoleThroughVertex⟩

end MetaMathlibExt.Complexity.NPComplete.OddHoleThroughVertex
