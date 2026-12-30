/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelaysDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness

/-!
# SAT reduces to unit open shop with symmetric transportation delays

The reduction is `satDec_polyManyOneRed_unitOpenShopSymmetricTransportationDelays`.

## Source

V. J. Rayward-Smith and D. Rebaine, "Open shop scheduling with delays", RAIRO Informatique
théorique et Applications 26 (1992), 439-447, doi:10.1051/ita/1992260504391, Section 2,
problem OmDU, Theorem 2. In the Brucker–Knust classification the problem is in class `o_tra`,
`O|p_ij=1;t_kl=t_lk|C_max`.

## Proof sketch

First SAT reduces to undirected HAMILTONIAN PATH by
`satDec_polyManyOneRed_hamiltonianPathUndirected`. A graph on `n` vertices then becomes a shop
with one machine per vertex and a single job that has one unit task on each machine. The makespan
bound is `n`. The delay between two machines is `0` when they are equal or adjacent and `1`
otherwise. Within makespan `n` the unit start times form a permutation of the machines with no
idle time, so consecutive machines must have delay `0` and hence be adjacent. Such a schedule is
exactly a Hamiltonian path.

A graph with a Hamiltonian path has at most `2·|edges|+1` vertices. So the reduction maps each
vertex count above `2·|x|+1`, where `x` is the input bit string, to a no-instance. This keeps the
delay matrix polynomial in the input size.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays

open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
  (IsOpenShopSchedule taskLength)

section Helpers

open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance
  HamiltonianPathUndirectedFeasible Graph hamiltonianPathUndirectedDec)
open Cslib.Complexity (IsPolyTime PolyManyOneRed)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Computability (decodeNat encodeNat decode_encodeNat)

private abbrev GraphInstance := HamiltonianPathUndirectedInstance
private abbrev Shop := UnitOpenShopSymmetricTransportationDelaysInstance
private abbrev Edge := ℕ × ℕ
private abbrev Bits := List Bool

/-- Adjacent machines and diagonal entries have zero delay. Each other pair has delay one. -/
private def cost (edges : List Edge) (a b : ℕ) : ℕ :=
  if a = b ∨ (a, b) ∈ edges ∨ (b, a) ∈ edges then 0 else 1

/-- Use a single job and one unit of time per machine. -/
private abbrev shop (g : GraphInstance) : Shop :=
  ((g.1, [List.replicate g.1 1], g.1),
    (List.range g.1).map fun a => (List.range g.1).map (cost g.2 a))

private theorem unit_task (g : GraphInstance) (p : Fin g.1)
    (j : Fin (shop g).1.2.1.length) : taskLength (shop g).1 p j = 1 := by
  change Fin 1 at j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp [shop, taskLength, List.getD_eq_getElem?_getD]

private theorem delay_shop (g : GraphInstance) (a b : Fin g.1) :
    delay (shop g) a b = cost g.2 a b := by
  simp [delay, shop, List.getD_eq_getElem?_getD]

private theorem shop_wellFormed (g : GraphInstance) (hn : 0 < g.1) : WellFormed (shop g) := by
  refine ⟨⟨hn, ?_, hn⟩, ?_, by simp, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro a b
    rw [delay_shop, delay_shop]
    have h : ((a : ℕ) = b ∨ (a.val, b.val) ∈ g.2 ∨ (b.val, a.val) ∈ g.2) ↔
        ((b : ℕ) = a ∨ (b.val, a.val) ∈ g.2 ∨ (a.val, b.val) ∈ g.2) := by
      rw [@eq_comm ℕ (a : ℕ) b]
      tauto
    simp only [cost, h]
  · intro a
    simp [delay_shop, cost]

private theorem adj_iff (g : GraphInstance) (a b : Fin g.1) :
    (Graph g).Adj a b ↔ a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ g.2 ∨ ((b : ℕ), (a : ℕ)) ∈ g.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A path is a permutation in which neighbors in the order are adjacent. -/
private theorem path_iff_order (g : GraphInstance) :
    HamiltonianPathUndirectedFeasible g ↔
      ∃ e : Fin g.1 ≃ Fin g.1, ∀ (k : ℕ) (hk : k + 1 < g.1),
        (Graph g).Adj (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩) := by
  constructor
  · rintro ⟨path, hd, hl, _, ha⟩
    let f (k : Fin g.1) := path[k.val]'(hl.symm ▸ k.isLt)
    have hf : Function.Injective f := by
      intro a b hab
      have h := List.nodup_iff_injective_get.mp hd hab
      have hval := congrArg Fin.val h
      exact Fin.ext hval
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun k hk =>
      ha k (hl.symm ▸ hk)⟩
  · rintro ⟨e, he⟩
    refine ⟨List.ofFn e, List.nodup_ofFn.mpr e.injective, List.length_ofFn, ?_, ?_⟩
    · intro v
      exact List.mem_ofFn.mpr ⟨e.symm v, e.apply_symm_apply v⟩
    · intro k hk
      simpa only [List.getElem_ofFn] using he k (by simpa using hk)

/-- Unit tasks fill the makespan bound, so their start times form a permutation. -/
private theorem shop_feasible (g : GraphInstance) :
    UnitOpenShopSymmetricTransportationDelaysFeasible (shop g) ↔
      HamiltonianPathUndirectedFeasible g := by
  rw [path_iff_order]
  constructor
  · rintro ⟨σ, hs, ht⟩
    let f (p : Fin g.1) : Fin g.1 :=
      ⟨σ p 0, by have h := hs.2.2.2 p 0; rw [unit_task] at h; exact h⟩
    have hinj : Function.Injective f := by
      intro p q he
      by_contra hpq
      have hval : σ p 0 = σ q 0 := congrArg Fin.val he
      have h := ht 0 p q hpq hval.le
      rw [unit_task] at h
      omega
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨e.symm, fun k hk => ?_⟩
    let a : Fin g.1 := ⟨k, by omega⟩
    let b : Fin g.1 := ⟨k + 1, hk⟩
    have hab : e.symm a ≠ e.symm b := fun h =>
      (show a ≠ b from fun he => by have := congrArg Fin.val he; simp [a, b] at this)
        (e.symm.injective h)
    have hσ (i : Fin g.1) : σ (e.symm i) 0 = i.val :=
      congrArg Fin.val (e.apply_symm_apply i)
    have ht' := ht 0 (e.symm a) (e.symm b) hab (by rw [hσ, hσ]; exact Nat.le_succ k)
    rw [unit_task, delay_shop, hσ, hσ] at ht'
    refine (adj_iff g _ _).mpr ⟨hab, ?_⟩
    have hv : (e.symm a : ℕ) ≠ (e.symm b : ℕ) := fun h => hab (Fin.ext h)
    by_contra h
    simp [cost, hv, h, a, b] at ht'
  · rintro ⟨e, he⟩
    refine ⟨fun p _ => (e.symm p).val, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p
      change Function.Injective (fun _ : Fin 1 => (e.symm p).val)
      exact fun _ _ _ => Subsingleton.elim _ _
    · intro p j k h
      exact (Nat.lt_irrefl _ h).elim
    · intro j p q hpq
      rw [unit_task, unit_task, Set.disjoint_left]
      intro t h₁ h₂
      have hne : (e.symm p : ℕ) ≠ (e.symm q : ℕ) := fun h =>
        hpq (e.symm.injective (Fin.ext h))
      simp only [Set.mem_Ico] at h₁ h₂
      omega
    · intro p j
      rw [unit_task]
      exact (e.symm p).isLt
    · intro j p q hpq hp
      rw [unit_task, delay_shop]
      change (e.symm p).val ≤ (e.symm q).val at hp
      change (e.symm p).val + 1 + cost g.2 p q ≤ (e.symm q).val
      have hpq' : (e.symm p : ℕ) ≠ (e.symm q : ℕ) := fun h =>
        hpq (e.symm.injective (Fin.ext h))
      by_cases h : (e.symm p : ℕ) + 1 = (e.symm q : ℕ)
      · have hk : (e.symm p : ℕ) + 1 < g.1 := h ▸ (e.symm q).isLt
        have hl : (⟨(e.symm p : ℕ) + 1, hk⟩ : Fin g.1) = e.symm q := Fin.ext h
        have hAdj := he (e.symm p) hk
        rw [hl, show (⟨(e.symm p : ℕ), by omega⟩ : Fin g.1) = e.symm p from rfl,
          e.apply_symm_apply, e.apply_symm_apply] at hAdj
        have hm := ((adj_iff g _ _).mp hAdj).2
        simp [cost, hm, h]
      · have hc : cost g.2 p q ≤ 1 := by unfold cost; split <;> omega
        omega

/-- Every vertex of a path with at least two vertices occurs in some input edge. -/
private theorem path_size (g : GraphInstance) (hp : HamiltonianPathUndirectedFeasible g) :
    g.1 ≤ 2 * g.2.length + 1 := by
  by_cases hn : g.1 ≤ 1
  · omega
  obtain ⟨e, he⟩ := (path_iff_order g).mp hp
  let endpoints := g.2.flatMap fun (u, v) => [u, v]
  have hm (u v : Fin g.1) (h : (Graph g).Adj u v) :
      (u : ℕ) ∈ endpoints ∧ (v : ℕ) ∈ endpoints := by
    rcases ((adj_iff g u v).mp h).2 with h | h
    · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩,
        List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
    · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩,
        List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
  have hsub : List.range g.1 ⊆ endpoints := by
    intro v hv
    let w : Fin g.1 := ⟨v, List.mem_range.mp hv⟩
    let k := e.symm w
    by_cases hk : (k : ℕ) + 1 < g.1
    · simpa [k, w] using (hm _ _ (he k hk)).1
    · have hpos : 0 < (k : ℕ) := by omega
      have hidx : (k : ℕ) - 1 + 1 < g.1 := by have := k.isLt; omega
      have heq : (⟨(k : ℕ) - 1 + 1, hidx⟩ : Fin g.1) = k :=
        Fin.ext (show (k : ℕ) - 1 + 1 = k.val by omega)
      have hmem := (hm _ _ (he ((k : ℕ) - 1) hidx)).2
      rw [heq] at hmem
      simpa [k, w] using hmem
  have hl := (List.nodup_range.subperm hsub).length_le
  simp [endpoints, List.length_flatMap, List.map_const'] at hl
  omega

open BanksWinner (arcEqRaw nodupRaw nodupRaw_pair polyNodupRaw)

/-- Look up an oriented edge by its two binary endpoint values. -/
private def hasArc (es a b : Bits) : Bool :=
  anyF arcEqRaw (delimit a ++ b) es

private theorem hasArc_correct {es : Bits} {edges : List Edge}
    (hd : bitDecode es = some edges) (a b : Bits) :
    hasArc es a b = decide ((decodeNat a, decodeNat b) ∈ edges) := by
  rw [hasArc, anyF_decode hd (Q := fun e => decide (e = (decodeNat a, decodeNat b)))]
  · rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, hm, he⟩
      rwa [decide_eq_true_eq.mp he] at hm
    · intro hm
      exact ⟨_, hm, decide_eq_true rfl⟩
  · intro w e hw
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (show bitDecode w = some (e.1, e.2) from hw)
    have hv₁ : decodeNat (firstFrame w) = e.1 := Option.some.inj h₁
    have hv₂ : decodeNat (afterFrame w) = e.2 := Option.some.inj h₂
    simp [arcEqRaw, hv₁, hv₂, firstFrame_delimit, afterFrame_delimit, Prod.ext_iff]

private theorem polyHasArc {es a b : Bits → Bits}
    (hes : IsPolyTime es) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => hasArc (es x) (a x) (b x) := by
  have h₁ := polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyFirstFrame)
  have h₂ := polyNatEq (polyAfterFrame.comp polyAfterFrame)
    (polyFirstFrame.comp polyAfterFrame)
  exact polyAnyF (combine Bool.and h₁ h₂) (polyPack ha hb) hes

/-- Check the two endpoints and absence of the reverse arc. -/
private def validArc (x e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame x)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame x)) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
    !hasArc (afterFrame x) (afterFrame e) (firstFrame e)

private theorem polyValidArc : IsPolyTime fun s => validArc (firstFrame s) (afterFrame s) := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (polyNatLt ha hn) (polyNatLt hb hn))
      (polyNotB (polyNatEq ha hb)))
    (polyNotB (polyHasArc (polyFirstFrame.comp polyAfterFrame) hb ha))

private def validGraph (x : Bits) : Bool :=
  (! (firstFrame x).isEmpty) && nodupRaw false (afterFrame x) &&
    allF validArc x (afterFrame x)

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime _⟩

private theorem polyValidGraph : IsPolyTime validGraph :=
  combine Bool.and
    (combine Bool.and (polyNotB (polyFirstFrame.comp polyIsEmpty))
      (polyNodupRaw false polyAfterFrame))
    (polyAllF polyValidArc polyId polyAfterFrame)

private theorem validGraph_correct {x : Bits} {g : GraphInstance} (hd : bitDecode x = some g) :
    validGraph x = true ↔ HamiltonianPathUndirected.WellFormed g := by
  obtain ⟨hn, he⟩ := decode_pair_fields (show bitDecode x = some (g.1, g.2) from hd)
  have hv : decodeNat (firstFrame x) = g.1 := Option.some.inj hn
  have hn' : (firstFrame x).isEmpty = false ↔ 0 < g.1 := by
    rw [← hv, Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    cases firstFrame x <;> simp
  rw [validGraph, nodupRaw_pair he, allF_decode he (Q := fun e =>
    decide (e.1 < g.1 ∧ e.2 < g.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ g.2))]
  · simp [Bool.and_eq_true, hn', List.all_eq_true, HamiltonianPathUndirected.WellFormed,
      and_assoc]
  · intro w e hw
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (show bitDecode w = some (e.1, e.2) from hw)
    have hv₁ : decodeNat (firstFrame w) = e.1 := Option.some.inj h₁
    have hv₂ : decodeNat (afterFrame w) = e.2 := Option.some.inj h₂
    simp [validArc, hasArc_correct he, hv, hv₁, hv₂, Bool.and_assoc]

private theorem polyBinaryLength {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => encodeNat (f x).length := by
  have h := ((hf.comp CardinalitySubsetSum.polyFramedLength).comp
    polyFirstFrame)
  have hframe (x : Bits) : firstFrame (delimit x) = x :=
    List.append_nil (delimit x) ▸ firstFrame_delimit x []
  simpa only [Function.comp_def, hframe] using h

/-- Count out the vertices up to a bound linear in the input length. -/
private def vertexWord (x : Bits) : Bits :=
  (List.range (2 * x.length + 1)).flatMap fun k =>
    if k < decodeNat (firstFrame x) then [false] else []

private theorem polyVertexWord : IsPolyTime vertexWord := by
  apply polyFlatMapRange
  · convert polySize (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) using 2 with x
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C]
  · have h := polyNatLt (polyBinaryLength polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame)
    simpa only [Function.comp_apply, decode_encodeNat, decide_eq_true_eq] using
      (polyIte h (polyConst [false]) (polyConst []))

private theorem vertexWord_length (x : Bits) :
    (vertexWord x).length = min (2 * x.length + 1) (decodeNat (firstFrame x)) := by
  unfold vertexWord
  generalize 2 * x.length + 1 = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split <;> simp only [List.length_nil, List.length_cons] <;> omega

/-- Write one delay entry from the two indices and the edge list. -/
private def cell (es : Bits) (a b : ℕ) : Bits :=
  if decide (a = b) || hasArc es (encodeNat a) (encodeNat b) ||
    hasArc es (encodeNat b) (encodeNat a) then delimit (encodeNat 0) else delimit (encodeNat 1)

/-- The context starts with the unary machine count and ends with the graph's edge list. -/
private def row (s : Bits) (a : ℕ) : Bits :=
  (List.range (firstFrame s).length).flatMap fun b => cell (afterFrame s) a b

private theorem polyRow : IsPolyTime fun s => row (afterFrame s) (firstFrame s).length := by
  apply polyFlatMapRange (n := fun s => (firstFrame (afterFrame s)).length)
    (f := fun s b => cell (afterFrame (afterFrame s)) (firstFrame s).length b)
  · simpa [Function.comp_def] using
      ((polyAfterFrame.comp polyFirstFrame).comp (polySize Polynomial.X))
  · have hA := polyBinaryLength (polyAfterFrame.comp polyFirstFrame)
    have hB := polyBinaryLength polyFirstFrame
    have he := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
    have h := combine Bool.or
      (combine Bool.or (polyNatEq hA hB) (polyHasArc he hA hB)) (polyHasArc he hB hA)
    simpa only [cell, Function.comp_apply, decode_encodeNat] using
      (polyIte h (polyConst (delimit (encodeNat 0))) (polyConst (delimit (encodeNat 1))))

private def body (s : Bits) : Bits :=
  let n := (firstFrame s).length
  let job := (List.range n).flatMap fun _ => delimit (encodeNat 1)
  let matrix := (List.range n).flatMap fun a => delimit (row s a)
  delimit (delimit (encodeNat n) ++ (delimit (delimit job) ++ encodeNat n)) ++ matrix

private theorem polyBody : IsPolyTime body := by
  have hn := polyBinaryLength polyFirstFrame
  have hu : IsPolyTime fun s => List.replicate (firstFrame s).length false := by
    simpa only [Function.comp_def, Polynomial.eval_X] using
      polyFirstFrame.comp (polySize Polynomial.X)
  have hj := polyFlatMapRange (n := fun s => (firstFrame s).length)
    (f := fun _ _ => delimit (encodeNat 1)) hu (polyConst _)
  have hm := polyFlatMapRange (f := fun s a => delimit (row s a)) hu (polyRow.comp polyDelimit)
  exact polyPack (polyPack hn (polyPack (hj.comp polyDelimit) hn)) hm

private theorem body_correct {s : Bits} {edges : List Edge}
    (he : bitDecode (afterFrame s) = some edges) :
    body s = bitEncode (shop ((firstFrame s).length, edges)) := by
  have hj (n : ℕ) : (List.range n).flatMap (fun _ => delimit (encodeNat 1)) =
      bitEncode (List.replicate n (1 : ℕ)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']
      simp only [bitEncode_eq_flatMap, List.flatMap_append]
      rfl
  have hr (a : ℕ) : row s a =
      bitEncode ((List.range (firstFrame s).length).map (cost edges a)) := by
    rw [row, bitEncode_eq_flatMap, List.flatMap_map]
    congr 1
    funext b
    simp only [cell, hasArc_correct he, decode_encodeNat, Bool.or_eq_true,
      decide_eq_true_eq, or_assoc, cost]
    split <;> rfl
  let n := (firstFrame s).length
  let job := List.replicate n (1 : ℕ)
  let matrix := (List.range n).map fun a => (List.range n).map (cost edges a)
  have hmatrix : (List.range n).flatMap (fun a => delimit (row s a)) = bitEncode matrix := by
    simp only [matrix, n, bitEncode_eq_flatMap, List.flatMap_map, hr]
  change delimit (delimit (encodeNat n) ++ (delimit (delimit _) ++ encodeNat n)) ++ _ =
    delimit (delimit (encodeNat n) ++ (delimit (delimit (bitEncode job) ++ []) ++ encodeNat n)) ++
      bitEncode matrix
  rw [hj, hmatrix, List.append_nil]

/-- Reject malformed graphs and counts exceeding the enumeration bound. -/
private def convert (x : Bits) : Bits :=
  if (bitDecode (α := GraphInstance) x).isSome && validGraph x &&
      decide ((vertexWord x).length = decodeNat (firstFrame x)) then
    body (delimit (vertexWord x) ++ afterFrame x)
  else []

private theorem polyConvert : IsPolyTime convert := by
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := polyNatEq (polyBinaryLength polyVertexWord) polyFirstFrame
  have hc := combine Bool.and (combine Bool.and (hd id polyId) polyValidGraph) h
  unfold convert
  simpa only [Function.comp_def, id_eq, decode_encodeNat] using
    (polyIte hc ((polyPack polyVertexWord polyAfterFrame).comp polyBody) (polyConst []))

private theorem convert_correct (x : Bits) :
    hamiltonianPathUndirectedDec x = unitOpenShopSymmetricTransportationDelaysDec (convert x) := by
  classical
  rw [hamiltonianPathUndirectedDec]
  cases hd : bitDecode (α := GraphInstance) x with
  | none => simp [convert, hd, unitOpenShopSymmetricTransportationDelaysDec]; rfl
  | some g =>
    obtain ⟨hn, he⟩ := decode_pair_fields (show bitDecode x = some (g.1, g.2) from hd)
    have hv : decodeNat (firstFrame x) = g.1 := Option.some.inj hn
    by_cases hw : HamiltonianPathUndirected.WellFormed g
    · have hg := (validGraph_correct hd).mpr hw
      by_cases hb : g.1 ≤ 2 * x.length + 1
      · have hlen : (vertexWord x).length = g.1 := by
          rw [vertexWord_length, hv, min_eq_right hb]
        have hout := body_correct (s := delimit (vertexWord x) ++ afterFrame x)
          (by simpa only [afterFrame_delimit] using he)
        rw [firstFrame_delimit, hlen] at hout
        simp [convert, hd, hg, hlen, hv, hout, unitOpenShopSymmetricTransportationDelaysDec,
          bitDecode_bitEncode, hw, shop_wellFormed g hw.1, shop_feasible]
      · have hlen : (vertexWord x).length ≠ g.1 := by
          rw [vertexWord_length, hv, min_eq_left (by omega)]
          omega
        have hcount := sum_le_of_decode (fun _ : Edge => 1) (by
          intro b e h
          cases b with
          | nil => change none = some e at h; contradiction
          | cons => simp) he
        simp only [List.map_const', List.sum_replicate, Nat.smul_one_eq_cast, Nat.cast_id] at hcount
        have hno : ¬ HamiltonianPathUndirectedFeasible g := fun h =>
          hb ((path_size g h).trans (by have := length_afterFrame_le x; omega))
        simp [convert, hd, hg, hv, hlen, hno, unitOpenShopSymmetricTransportationDelaysDec]
        rfl
    · have hg : validGraph x = false := Bool.eq_false_iff.mpr (mt (validGraph_correct hd).mp hw)
      simp [convert, hd, hg, hw, unitOpenShopSymmetricTransportationDelaysDec]
      rfl

private theorem path_reduces :
    PolyManyOneRed hamiltonianPathUndirectedDec unitOpenShopSymmetricTransportationDelaysDec :=
  ⟨convert, polyConvert, convert_correct⟩

end Helpers

/-- **SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O|p_ij=1;t_kl=t_lk|C_max`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Rayward-Smith and Rebaine (1992), Theorem 2; Brucker and
Knust, scheduling classification, class `o_tra`. -/
public theorem satDec_polyManyOneRed_unitOpenShopSymmetricTransportationDelays :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitOpenShopSymmetricTransportationDelaysDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected path_reduces

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays
