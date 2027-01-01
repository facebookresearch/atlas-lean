/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import CSLibExt.Complexity.NPComplete.TopologicalMinorTestingDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# SAT reduces to topological minor testing

`satDec_polyManyOneRed_topologicalMinorTesting` uses the occurrence graph of SAT.
Padding the clique pattern with isolated vertices fills the host, so no path can
have an internal vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TopologicalMinorTesting

section Helpers

open Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private theorem direct {α : Type} {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (hne : u ≠ v) (h : ∀ w ∈ p.support, w = u ∨ w = v) : G.Adj u v := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons x y z e q =>
    have hy := h y (List.mem_cons_of_mem _ q.start_mem_support)
    rcases hy with hy | hy
    · exact (e.ne hy.symm).elim
    · exact hy ▸ e

private theorem graph_adj {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (u v : Fin n) :
    (edgeGraph n (edgesOfBits n bits)).Adj u v ↔ (toGraph n bits).Adj u v := by
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, (mem_edges hb (edge_increasing h).1 v.isLt).mp h⟩
    · exact SimpleGraph.Adj.symm (G := toGraph n bits)
        ⟨hne.symm, (mem_edges hb (edge_increasing h).1 u.isLt).mp h⟩
  · intro h
    refine ⟨h.1, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h.1) with l | l
    · exact Or.inl ((mem_edges hb l v.isLt).mpr h.2)
    · exact Or.inr ((mem_edges hb l u.isLt).mpr h.symm.2)

private theorem realize {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    {s : Finset (Fin n)} (hs : (toGraph n bits).IsNClique k s) (hk : k ≤ n) :
    TopologicalMinorTestingFeasible (n, edgesOfBits n bits, n, pairs k) := by
  classical
  let a : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  let b : Fin k ↪ Fin n := (s.equivFinOfCardEq hs.card_eq).symm.toEmbedding.trans
    (Function.Embedding.subtype _)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_smul_eq_embedding a b
  have mem (x : Fin k) : π (a x) ∈ s := by
    have he : π (a x) = b x := DFunLike.congr_fun hπ x
    rw [he]
    exact ((s.equivFinOfCardEq hs.card_eq).symm x).property
  let E := pairs k
  have bounds (j : Fin E.length) : (E.get j).1 < (E.get j).2 ∧ (E.get j).2 < k :=
    mem_pairs.mp (List.get_mem E j)
  let l (j : Fin E.length) : Fin k := ⟨_, (bounds j).1.trans (bounds j).2⟩
  let r (j : Fin E.length) : Fin k := ⟨_, (bounds j).2⟩
  have adj (j : Fin E.length) :
      (edgeGraph n (edgesOfBits n bits)).Adj (π (a (l j))) (π (a (r j))) := by
    apply (graph_adj hb _ _).mpr
    exact hs.isClique (mem _) (mem _) (π.injective.ne (a.injective.ne
      (show l j ≠ r j from fun h => (bounds j).1.ne (congrArg Fin.val h))))
  refine ⟨π, fun j => ⟨_, _, (adj j).toWalk⟩, π.injective, ?_, ?_, ?_⟩
  · intro j
    exact ⟨a (l j), a (r j), rfl, rfl, rfl, rfl, (adj j).isPath_toWalk⟩
  · intro j w hw _ _
    change w ∈ [π (a (l j)), π (a (r j))] at hw
    simpa using hw
  · intro _ _ _ w _ _
    exact π.surjective w

private theorem recover {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) (h : TopologicalMinorTestingFeasible (n, edgesOfBits n bits, n, pairs k)) :
    ∃ s, (toGraph n bits).IsNClique k s := by
  obtain ⟨φ, p, inj, ends, interior, -⟩ := h
  change Fin n → Fin n at φ
  have onto := Finite.surjective_of_injective inj
  let f (x : Fin k) := φ (Fin.castLE hk x)
  have fi : Function.Injective f := inj.comp (Fin.castLE_injective hk)
  have edge (x y : Fin k) (hlt : x < y) : (toGraph n bits).Adj (f x) (f y) := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (mem_pairs.mpr ⟨hlt, y.isLt⟩ :
      (x.val, y.val) ∈ pairs k)
    obtain ⟨u, v, hu, hv, h₁, h₂, -⟩ := ends j
    have eu : u = Fin.castLE hk x := Fin.ext (hu.trans (congrArg Prod.fst hj))
    have ev : v = Fin.castLE hk y := Fin.ext (hv.trans (congrArg Prod.snd hj))
    have e₁ : (p j).1 = f x := h₁.trans (congrArg φ eu)
    have e₂ : (p j).2.1 = f y := h₂.trans (congrArg φ ev)
    apply (graph_adj hb _ _).mp
    rw [← e₁, ← e₂]
    apply direct (p j).2.2
    · exact fun e => fi.ne hlt.ne (e₁.symm.trans (e.trans e₂))
    · intro w hw
      obtain ⟨c, hc⟩ := onto w
      exact interior j w hw c hc
  refine ⟨Finset.univ.image f, (SimpleGraph.isNClique_iff _).mpr ⟨?_, ?_⟩⟩
  · intro u hu v hv huv
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hv
    rcases lt_or_gt_of_ne (show x ≠ y from fun e => huv (congrArg f e)) with l | l
    · exact edge x y l
    · exact (edge y x l).symm
  · simp [Finset.card_image_of_injective _ fi]

private abbrev Bits := List Bool

-- Keep the leading ones and discard everything from the first zero onward.
private def leading := scan (fun q b => (q && b, if q && b then [true] else []))
  (fun _ => []) true

private theorem leading_eq (k : ℕ) (w : Bits) :
    leading (List.replicate k true ++ false :: w) = List.replicate k true := by
  unfold leading
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    induction w <;> simp_all [scan]
  | succ k ih => exact congrArg (true :: ·) ih

-- After the two unary headers, replace every adjacency bit by one.
private def mark (q : Fin 3) (b : Bool) : Fin 3 × Bits :=
  (if q = 0 ∨ b then q else q - 1, if q = 0 then [true] else [])

private def ones := scan mark (fun _ => []) 2

private theorem ones_eq (k n : ℕ) (w : Bits) :
    ones (encodeKG k n w) = List.replicate w.length true := by
  have tail : scan mark (fun _ => []) 0 w = List.replicate w.length true := by
    induction w with
    | nil => rfl
    | cons b w ih => exact congrArg (true :: ·) ih
  have mid : scan mark (fun _ => []) 1 (List.replicate n true ++ false :: w) =
      List.replicate w.length true := by
    induction n with
    | zero => exact tail
    | succ n ih => exact ih
  induction k with
  | zero => exact mid
  | succ k ih => exact ih

private def repeatBits (chunk stop : Bits) := scan (fun (_ : Unit) _ => ((), chunk))
  (fun _ => stop) ()

private theorem repeat_eq (chunk stop : Bits) (k : ℕ) :
    repeatBits chunk stop (List.replicate k true) = (List.replicate k chunk).flatten ++ stop := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, ← ih]
    rfl

-- A clause with k literals gives a matrix with exactly one entry per pair.
private def matrix (w : Bits) :=
  ones (reduceClique (repeatBits [] [true, false] w ++
    (w ++ (false :: repeatBits (encodeLit (0, true)) [] w))))

private theorem matrix_eq (k : ℕ) :
    matrix (List.replicate k true) = List.replicate (pairs k).length true := by
  let φ := [List.replicate k (0, true)]
  have len : (occs φ).length = k := by
    simpa [φ] using congrArg List.length (EmitClique.occs_snd φ)
  rw [matrix, repeat_eq, repeat_eq]
  have input : (List.replicate k ([] : Bits)).flatten ++ [true, false] ++
      (List.replicate k true ++ false :: ((List.replicate k (encodeLit (0, true))).flatten ++ [])) =
      encodeCNF φ := by simp [φ, encodeCNF, encodeClause, List.flatMap_replicate]
  rw [input, reduceClique, decodeCNF_encodeCNF]
  change ones (toClique φ) = _
  rw [toClique, ones_eq, cliqueBits, List.length_map, len]

private theorem all_edges (k : ℕ) :
    edgesOfBits k (List.replicate (pairs k).length true) = pairs k := by
  unfold edgesOfBits
  generalize pairs k = es
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (e :: ·) ih

-- The vertex-cover conversion produces n - k when k fits, and one otherwise.
private def size (k n : ℕ) := k + if k ≤ n then n - k else 1

private def pattern (x : Bits) :=
  let w := leading x
  (w ++ leading (isToVc x)) ++ ([false] ++ (w ++ ([false] ++ matrix w)))

private theorem pattern_eq (k n : ℕ) (b : Bits) :
    pattern (encodeKG k n b) =
      encodeKG (size k n) k (List.replicate (pairs k).length true) := by
  have lead (a m : ℕ) (r : Bits) : leading (encodeKG a m r) = List.replicate a true :=
    leading_eq a _
  simp only [pattern, isToVc, decodeKG_encodeKG, lead, matrix_eq, size]
  split <;> simp only [noKG, encodeKG, leading_eq, List.replicate_add] <;> rfl

private theorem polyPattern : IsPolyTime pattern := by
  have hid : IsPolyTime (fun x : Bits => x) := by
    have e : (fun x : Bits => x) = scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () := by
      funext x
      induction x with
      | nil => rfl
      | cons b x ih => exact congrArg (b :: ·) ih
    rw [e]
    exact polyScan _ _ _
  have hl : IsPolyTime leading := polyScan _ _ _
  have hr (c d : Bits) : IsPolyTime (repeatBits c d) := polyScan _ _ _
  have sep : IsPolyTime (fun x : Bits => [false] ++ x) := by
    have h : (fun x : Bits => [false] ++ x) = fun x => repeatBits [] [false] x ++ x := by
      funext x
      have eq : repeatBits [] [false] x = [false] := by
        induction x <;> simp_all [repeatBits, scan]
      rw [eq]
    rw [h]
    exact polyAppend (hr _ _) hid
  have hm : IsPolyTime matrix :=
    ((polyAppend (hr [] [true, false]) (polyAppend hid
      ((hr (encodeLit (0, true)) []).comp sep))).comp isPolyTime_reduceClique).comp
        (polyScan mark (fun _ => []) 2)
  exact polyAppend (polyAppend hl (isPolyTime_isToVc.comp hl))
    ((polyAppend hl ((hl.comp hm).comp sep)).comp sep)

private def assemble (x y : Bits) :=
  let host := cliqueToDensest x
  let rest := field false true (cliqueToDensest y)
  (field true false host |> delimit) ++
    (delimit (field true false (field false true host)) ++
      (delimit (field true false (field false true rest)) ++ field true false rest))

private theorem polyAssemble : IsPolyTime (fun x => assemble x (pattern x)) := by
  have h := isPolyTime_cliqueToDensest
  have r := (polyPattern.comp h).comp (polyField false true)
  have left := polyField true false
  have right := polyField false true
  exact polyAppend ((h.comp left).comp polyDelimit)
    (polyAppend (((h.comp right).comp left).comp polyDelimit)
      (polyAppend (((r.comp right).comp left).comp polyDelimit) (r.comp left)))

private theorem assemble_eq (k n : ℕ) (b : Bits) (hb : b.length = (pairs n).length) :
    assemble (encodeKG k n b) (pattern (encodeKG k n b)) =
      bitEncode (n, edgesOfBits n b, size k n, pairs k) := by
  have fields (a m : ℕ) (w : Bits) (hw : w.length = (pairs m).length) :
      cliqueToDensest (encodeKG a m w) =
        delimit (bitEncode m) ++ (delimit (bitEncode (edgesOfBits m w)) ++
          (delimit (bitEncode a) ++ bitEncode (a.choose 2))) := by
    rw [cliqueToDensest, decodeKG_encodeKG]
    simp only [hw, ↓reduceIte]
    rfl
  rw [pattern_eq, assemble, fields k n b hb, fields _ _ _ (List.length_replicate ..), all_edges]
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  rfl

private theorem correct (k n : ℕ) (b : Bits) (hb : b.length = (pairs n).length) :
    cliqueDec (encodeKG k n b) =
      topologicalMinorTestingDec (assemble (encodeKG k n b) (pattern (encodeKG k n b))) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, assemble_eq k n b hb]
  simp only [topologicalMinorTestingDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs⟩
    have hk : k ≤ n := by simpa [hs.card_eq] using s.card_le_univ
    simp only [size, hk, ↓reduceIte, Nat.add_sub_of_le hk]
    refine ⟨⟨wellFormed_edges n k b, pairs_nodup k, ?_⟩, realize hb hs hk⟩
    rintro ⟨u, v⟩ he
    obtain ⟨lt, bound⟩ := mem_pairs.mp he
    exact ⟨lt.trans (bound.trans_le hk), bound.trans_le hk, lt.ne,
      fun rev => lt.not_gt (mem_pairs.mp rev).1⟩
  · rintro ⟨-, hf⟩
    have hk : k ≤ n := by
      obtain ⟨φ, _, hinj, -⟩ := hf
      have h : size k n ≤ n := by
        simpa using Fintype.card_le_of_injective φ hinj
      unfold size at h
      omega
    simp only [size, hk, ↓reduceIte, Nat.add_sub_of_le hk] at hf
    exact recover hb hk hf

private theorem reduction : Cslib.Complexity.PolyManyOneRed satDec topologicalMinorTestingDec := by
  refine ⟨(fun x => assemble x (pattern x)) ∘ reduceClique,
    isPolyTime_reduceClique.comp polyAssemble, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases decodeCNF x with
  | none => exact correct 1 0 [] rfl
  | some φ => exact correct φ.length (occs φ).length (cliqueBits φ) (List.length_map ..)

end Helpers

/-- **SAT reduces to TOPOLOGICAL MINOR TESTING.** The reduction is polynomial-time and preserves
the decision on every bit string.

Grohe, Kawarabayashi, Marx and Wollan (2011), §1, first paragraph, for the variable-pattern decision
problem and its Hamiltonian-cycle special case; Karp (1972) for Hamiltonian circuit. -/
public theorem satDec_polyManyOneRed_topologicalMinorTesting :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec topologicalMinorTestingDec
    := reduction

end MetaMathlibExt.Complexity.NPComplete.TopologicalMinorTesting
