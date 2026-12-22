/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TotalDominatingSetDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Finset.Preimage

/-!
# SAT reduces to TOTAL DOMINATING SET

Use the exact-size VERTEX-COVER reduction and the pair-bit to edge-list converter from
DENSEST k-SUBGRAPH. Leaves 2 and 3 force the adjacent vertices 0 and 1 into the solution.
Vertex 0 dominates all original vertices (shifted by four). One new vertex per edge has
just its two endpoints as neighbors, so dominating these vertices amounts to covering the edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private def spokes (i n : ℕ) : List (ℕ × ℕ) :=
  (List.range' i n).map (0, ·)

private def links : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | i, e :: es => (e.1 + 4, i) :: (e.2 + 4, i) :: links (i + 1) es

private def hubs : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 3)]

private def target (n k : ℕ) (es : List (ℕ × ℕ)) : TotalDominatingSetInstance :=
  (4 + n + es.length, hubs ++ (spokes 4 n ++ links (4 + n) es), k + 2)

private theorem mem_spokes {a b i n : ℕ} :
    (a, b) ∈ spokes i n ↔ a = 0 ∧ i ≤ b ∧ b < i + n := by
  simp only [spokes, List.mem_map, List.mem_range', one_mul, eq_comm, Prod.mk.injEq,
    exists_eq_right_right']
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, rfl⟩; omega
  · rintro ⟨rfl, h, h'⟩; exact ⟨⟨b - i, by omega, by omega⟩, rfl⟩

private theorem mem_links {a b i : ℕ} {es : List (ℕ × ℕ)} :
    (a, b) ∈ links i es ↔ ∃ j, ∃ h : j < es.length, b = i + j ∧
      (a = es[j].1 + 4 ∨ a = es[j].2 + 4) := by
  induction es generalizing i with
  | nil => simp [links]
  | cons e es ih =>
    simp only [links, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, ha⟩)
      · exact ⟨0, by simp, rfl, Or.inl rfl⟩
      · exact ⟨0, by simp, rfl, Or.inr rfl⟩
      · exact ⟨j + 1, by simpa using hj, by omega, ha⟩
    · rintro ⟨_ | j, hj, rfl, ha⟩
      · exact ha.elim (fun h => Or.inl ⟨h, rfl⟩) (fun h => Or.inr (Or.inl ⟨h, rfl⟩))
      · exact Or.inr (Or.inr ⟨j, by simpa using hj, by omega, ha⟩)

private theorem links_nodup (i : ℕ) (es : List (ℕ × ℕ)) (h : ∀ e ∈ es, e.1 < e.2) :
    (links i es).Nodup := by
  induction es generalizing i with
  | nil => simp [links]
  | cons e es ih =>
    have he := h e (by simp)
    have hn (u : ℕ) : (u, i) ∉ links (i + 1) es := by
      rw [mem_links]; rintro ⟨j, _, hj, _⟩; omega
    simp [links, hn, he.ne, ih (i + 1) (fun a ha => h a (by simp [ha]))]

private theorem mem_target {n k a b : ℕ} {es : List (ℕ × ℕ)} :
    (a, b) ∈ (target n k es).2.1 ↔
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
      (a = 0 ∧ 4 ≤ b ∧ b < 4 + n) ∨ (a, b) ∈ links (4 + n) es := by
  simp [target, hubs, mem_spokes]

private theorem link_bounds {n a b : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hm : (a, b) ∈ links (4 + n) es) :
    4 ≤ a ∧ a < 4 + n ∧ 4 + n ≤ b ∧ b < 4 + n + es.length := by
  obtain ⟨j, hj, rfl, ha⟩ := mem_links.mp hm
  have := h _ (List.getElem_mem hj)
  omega

private theorem wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (k : ℕ) : WellFormed (target n k es) := by
  have bounds (a b : ℕ) (hm : (a, b) ∈ (target n k es).2.1) :
      a < b ∧ b < 4 + n + es.length := by
    rcases mem_target.mp hm with h' | h' | h' | h' | h' <;>
      first | omega | have := link_bounds h h'; omega
  constructor
  · change (hubs ++ (spokes 4 n ++ links (4 + n) es)).Nodup
    rw [List.nodup_append, List.nodup_append]
    refine ⟨by decide, ⟨?_, links_nodup _ _ (fun e he => (h e he).1), ?_⟩, ?_⟩
    · exact (List.nodup_range' (s := 4) (n := n) 1).map (fun _ _ he => (Prod.mk.inj he).2)
    · rintro ⟨a, b⟩ hab _ hm rfl
      have := link_bounds h hm
      have := mem_spokes.mp hab
      omega
    · rintro ⟨a, b⟩ hab _ hm rfl
      simp [hubs] at hab
      rcases List.mem_append.mp hm with hs | hl
      · have := mem_spokes.mp hs; omega
      · have := link_bounds h hl; omega
  · rintro ⟨a, b⟩ hm
    obtain ⟨hab, hb⟩ := bounds a b hm
    exact ⟨hab.trans hb, hb, hab.ne, fun hr => hab.not_gt (bounds b a hr).1⟩

-- Work with natural vertex labels. Preimages discard any labels outside the graph.
private theorem feasible_iff (t : TotalDominatingSetInstance) :
    TotalDominatingSetFeasible t ↔ ∃ S : Finset ℕ, S.card ≤ t.2.2 ∧
      ∀ v < t.1, ∃ u ∈ S, u < t.1 ∧ u ≠ v ∧ ((u, v) ∈ t.2.1 ∨ (v, u) ∈ t.2.1) := by
  classical
  constructor
  · rintro ⟨S, hs, hd⟩
    refine ⟨S.image Fin.val, Finset.card_image_le.trans hs, fun v hv => ?_⟩
    obtain ⟨u, hu, hadj⟩ := hd ⟨v, hv⟩
    obtain ⟨hne, hm⟩ := SimpleGraph.fromRel_adj _ _ _ |>.mp hadj
    exact ⟨u, Finset.mem_image_of_mem _ hu, u.isLt, fun h => hne (Fin.ext h), hm⟩
  · rintro ⟨S, hs, hd⟩
    refine ⟨S.preimage Fin.val Fin.val_injective.injOn, ?_, fun v => ?_⟩
    · rw [Finset.card_preimage]; exact (Finset.card_filter_le _ _).trans hs
    obtain ⟨u, hu, hlt, hne, hm⟩ := hd v v.isLt
    exact ⟨⟨u, hlt⟩, Finset.mem_preimage.mpr hu,
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hne (congrArg Fin.val h), hm⟩⟩

-- Transfer any predicate on selected pairs through the graph verifier's zipped traversal.
private theorem all_edges {n : ℕ} {bits : List Bool} (hl : bits.length = (pairs n).length)
    (P : ℕ × ℕ → Prop) :
    (∀ e ∈ edgesOfBits n bits, P e) ↔
      ∀ u v, u < v → v < n → adjBits n bits u v = true → P (u, v) := by
  classical
  have hz := KGVerify.all_zip_pairs hl (fun e b => decide (b = true → P e))
  simp only [List.all_eq_true, decide_eq_true_eq] at hz
  rw [← hz]
  constructor
  · rintro h ⟨e, b⟩ he hb
    apply h
    exact List.mem_filterMap.mpr ⟨(e, b), he, by simp [show b = true from hb]⟩
  · intro h e he
    obtain ⟨⟨p, b⟩, hp, heq⟩ := List.mem_filterMap.mp he
    cases b with
    | false => contradiction
    | true =>
      obtain rfl : p = e := Option.some.inj heq
      exact h _ hp rfl

private theorem cover_iff {n k : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover ↑s) ↔
      TotalDominatingSetFeasible (target n k (edgesOfBits n bits)) := by
  classical
  let es := edgesOfBits n bits
  have hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n :=
    (all_edges hl _).mpr fun _ _ hu hv _ => ⟨hu, hv⟩
  let shift := fun v : Fin n => v.val + 4
  have hi : Function.Injective shift := fun _ _ h => Fin.ext (Nat.add_right_cancel h)
  rw [feasible_iff]
  constructor
  · rintro ⟨s, hs, hc⟩
    let S := insert 0 (insert 1 (s.image shift))
    have h₀ : 0 ∈ S := by simp [S]
    have h₁ : 1 ∈ S := by simp [S]
    refine ⟨S, ?_, fun v hv => ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hs.le))))
    change v < 4 + n + es.length at hv
    by_cases h : v < 4 + n
    · by_cases h' : v = 0 ∨ v = 3
      · refine ⟨1, h₁, by dsimp [target]; omega, by omega, ?_⟩
        rw [mem_target, mem_target]; omega
      · refine ⟨0, h₀, by simp [target], by omega, Or.inl ?_⟩
        rw [mem_target]; omega
    let j := v - (4 + n)
    have hj : j < es.length := by dsimp [j]; omega
    have he := List.getElem_mem (l := es) hj
    obtain ⟨huv, hw⟩ := hb _ he
    have marked : ∀ e ∈ es, adjBits n bits e.1 e.2 = true :=
      (all_edges hl _).mpr fun _ _ _ _ ha => ha
    have hd : (toGraph n bits).Adj ⟨es[j].1, huv.trans hw⟩ ⟨es[j].2, hw⟩ :=
      ⟨fun e => huv.ne (congrArg Fin.val e), marked _ he⟩
    have choose (x : Fin n) (hx : x ∈ s) (hx' : x.val = es[j].1 ∨ x.val = es[j].2) :
        shift x ∈ S ∧ (shift x, v) ∈ (target n k es).2.1 := by
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hx)), mem_target.mpr (.inr (.inr (.inr (.inr ?_))))⟩
      exact mem_links.mpr ⟨j, hj, by dsimp [j]; omega, by dsimp [shift]; omega⟩
    have useVertex (x : Fin n) (hx : x ∈ s) (hx' : x.val = es[j].1 ∨ x.val = es[j].2) :
        ∃ u ∈ S, u < (target n k es).1 ∧ u ≠ v ∧
          ((u, v) ∈ (target n k es).2.1 ∨ (v, u) ∈ (target n k es).2.1) := by
      obtain ⟨hm, ha⟩ := choose x hx hx'
      exact ⟨shift x, hm, by dsimp [target, shift]; omega, by dsimp [shift]; omega, .inl ha⟩
    exact (hc hd).elim (fun hx => useVertex _ hx (.inl rfl))
      (fun hx => useVertex _ hx (.inr rfl))
  · rintro ⟨S, hs, hd⟩
    have leaf (v : ℕ) (hv : v = 2 ∨ v = 3) : v - 2 ∈ S := by
      obtain ⟨u, hu, _, _, hm⟩ := hd v (by dsimp [target]; omega)
      suffices u = v - 2 by rwa [← this]
      rw [mem_target, mem_target] at hm
      rcases hm with (h | h | h | h | h) | (h | h | h | h | h) <;>
        first | omega | have := link_bounds hb h; omega
    have h₀ : 0 ∈ S := leaf 2 (.inl rfl)
    have h₁ : 1 ∈ S.erase 0 := Finset.mem_erase.mpr ⟨by decide, leaf 3 (.inr rfl)⟩
    let s := ((S.erase 0).erase 1).preimage shift hi.injOn
    have hcard : s.card ≤ k := by
      unfold s
      rw [Finset.card_preimage]
      apply (Finset.card_filter_le _ _).trans
      rw [Finset.card_erase_of_mem h₁, Finset.card_erase_of_mem h₀]
      change S.card ≤ k + 2 at hs
      omega
    obtain ⟨t, hst, -, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
      hcard (by simpa using hk)
    refine ⟨t, ht, ?_⟩
    have hit (x y : Fin n) (hxy : x.val < y.val) (ha : adjBits n bits x y = true) :
        x ∈ t ∨ y ∈ t := by
      have he : (x.val, y.val) ∈ es :=
        (all_edges hl (· ∈ es)).mp (fun _ he => he) _ _ hxy y.isLt ha
      obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp he
      obtain ⟨u, hu, _, _, hm⟩ := hd (4 + n + j) (by change _ < 4 + n + es.length; omega)
      have hu' : u = shift x ∨ u = shift y := by
        rw [mem_target, mem_target] at hm
        rcases hm with (h | h | h | h | h) | (h | h | h | h | h) <;> try omega
        · obtain ⟨i, _, heq, ha'⟩ := mem_links.mp h
          have hij : i = j := by omega
          subst i
          change u = es[j].1 + 4 ∨ u = es[j].2 + 4 at ha'
          rwa [hj'] at ha'
        · have := link_bounds hb h; omega
      have add (a : Fin n) (heq : u = shift a) : a ∈ t := by
        apply hst
        apply Finset.mem_preimage.mpr
        rw [← heq, Finset.mem_erase, Finset.mem_erase]
        dsimp [shift] at heq
        exact ⟨by omega, by omega, hu⟩
      exact hu'.imp (add x) (add y)
    intro x y ha
    rcases lt_or_gt_of_ne (fun h => ha.1 (Fin.ext h)) with h | h
    · exact hit x y h ha.2
    · exact (hit y x h (by rw [adjBits_comm]; exact ha.2)).symm

/-! ### Emitting the edge list in polynomial time

Each frame of the input allocates one vertex. An empty payload asks for a spoke, a pair
payload for two incidence edges. The state carries the remaining frames, the binary index of
the next vertex, a reserve and the output so far. Spending one reserve bit per emitted bit
keeps the step within the additive growth bound of `IsPolyTime.iterate` on *all* states.
-/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.ClosestBinarySucc
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)
open Computability (encodeNat decodeNat)

private abbrev Word := List Bool

private theorem rawId : IsPolyTime (fun x : Word => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polySpend {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (g s).drop (f s).length) := by
  let step (s : Word) := if (firstFrame s).isEmpty then s else
    delimit (firstFrame s).tail ++ (afterFrame s).tail
  have hp : IsPolyTime step := polyIte (polyFirstFrame.comp polyIsEmpty) rawId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := IsPolyTime.iterate hp 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold step
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]; omega)
  have run (x y : Word) (t : ℕ) (ht : x.length ≤ t) :
      afterFrame (step^[t] (delimit x ++ y)) = y.drop x.length := by
    induction x generalizing t y with
    | nil =>
      have h : step (delimit [] ++ y) = delimit [] ++ y := by simp [step]
      rw [Function.iterate_fixed h]
      simp
    | cons a x ih =>
      cases t with
      | zero => simp at ht
      | succ t =>
        rw [Function.iterate_succ_apply]
        have he : step (delimit (a :: x) ++ y) = delimit x ++ y.tail := by simp [step]
        rw [he, ih y.tail t (by simpa using ht), List.drop_tail, List.length_cons]
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with s
  symm
  apply run
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

private theorem polyInc : IsPolyTime incBits := by
  let carry (c b : Bool) := (c && b, [xor c b])
  let done (c : Bool) := if c then [true] else []
  have off (p : Word) : scan carry done false p = p := by
    induction p <;> simp [scan, carry, done, *]
  have h : incBits = scan carry done true := by
    funext p
    induction p with
    | nil => rfl
    | cons b p ih => cases b <;> simp [incBits, scan, carry, off, ih]
  rw [h]; exact polyScan _ _ _

private theorem inc_size (p : Word) : (incBits p).length ≤ p.length + 1 := by
  induction p with
  | nil => exact le_rfl
  | cons b p ih => cases b <;> simp [incBits, ih]

private def offset (u : Word) := incBits (incBits (incBits (incBits u)))

private def wire (u v : Word) := delimit (delimit u ++ v)

private def chunk (p i : Word) : Word :=
  if p.isEmpty then wire [] i else
    wire (offset (firstFrame p)) i ++ wire (offset (afterFrame p)) i

private theorem chunk_size (p i : Word) : (chunk p i).length ≤ 8 * (p.length + i.length + 6) := by
  have bound (u : Word) : (offset u).length ≤ u.length + 4 := by
    unfold offset
    have := inc_size u
    have := inc_size (incBits u)
    have := inc_size (incBits (incBits u))
    have := inc_size (incBits (incBits (incBits u)))
    omega
  have := bound (firstFrame p)
  have := bound (afterFrame p)
  have := length_frames p
  unfold chunk
  split <;> simp only [wire, List.length_append, length_delimit, List.length_nil] <;> omega

private theorem polyChunk {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => chunk (f s) (g s)) := by
  have ho : IsPolyTime offset := ((polyInc.comp polyInc).comp polyInc).comp polyInc
  exact polyIte (hf.comp polyIsEmpty) ((polyPack (polyConst []) hg).comp polyDelimit)
    (polyAppend ((polyPack ((hf.comp polyFirstFrame).comp ho) hg).comp polyDelimit)
      ((polyPack ((hf.comp polyAfterFrame).comp ho) hg).comp polyDelimit))

private def state (xs i r out : Word) := delimit xs ++ (delimit i ++ (delimit r ++ out))

private def emitStep (s : Word) : Word :=
  let xs := firstFrame s
  let i := firstFrame (afterFrame s)
  let r := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  let w := chunk (firstFrame xs) i
  if xs.isEmpty then s else if decide (w.length ≤ r.length) then
    state (afterFrame xs) (incBits i) (r.drop w.length) (out ++ w)
  else s

private theorem polyEmitStep : IsPolyTime emitStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hi := hA.comp hF
  have hr := (hA.comp hA).comp hF
  have hw := polyChunk (hF.comp hF) hi
  exact polyIte (hF.comp polyIsEmpty) rawId
    (polyIte ((polyPair hr hw).comp polyLengthLe)
      (polyPack (hF.comp hA) (polyPack (hi.comp polyInc) (polyPack (polySpend hw hr)
        (polyAppend ((hA.comp hA).comp hA) hw)))) rawId)

private theorem emitStep_size (s : Word) : (emitStep s).length ≤ s.length + 5 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_afterFrame_le (firstFrame s)
  have := inc_size (firstFrame (afterFrame s))
  simp only [emitStep, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_drop]; omega
  · omega

private def finish (s : Word) :=
  delimit (firstFrame (afterFrame s)) ++ afterFrame (afterFrame (afterFrame s))

private def output : List Word → Word → Word
  | [], _ => []
  | p :: ps, i => chunk p i ++ output ps (incBits i)

private theorem run_emit (ps : List Word) (i : ℕ) (r out : Word) (t M : ℕ)
    (ht : ps.length ≤ t) (hr : ps.length * (8 * (M + 6)) ≤ r.length)
    (hM : (ps.map delimit).flatten.length + (encodeNat i).length ≤ M) :
    finish (emitStep^[t] (state (ps.map delimit).flatten (encodeNat i) r out)) =
      delimit (encodeNat (i + ps.length)) ++ (out ++ output ps (encodeNat i)) := by
  induction ps generalizing i r out t with
  | nil =>
    have h (i : Word) : emitStep (state [] i r out) = state [] i r out := by simp [emitStep, state]
    simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed (h _)]
    simp [finish, state, output]
  | cons p ps ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let w := chunk p (encodeNat i)
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit] at hM
      rw [List.length_cons, Nat.succ_mul] at hr
      have hw : w.length ≤ 8 * (M + 6) := (chunk_size _ _).trans (by omega)
      have he (xs : Word) : emitStep (state (delimit p ++ xs) (encodeNat i) r out) =
          state xs (encodeNat (i + 1)) (r.drop w.length) (out ++ w) := by
        have hn : (delimit p ++ xs).isEmpty = false := by
          apply List.isEmpty_eq_false_iff.mpr
          intro h
          have := congrArg List.length h
          simp only [List.length_append, length_delimit, List.length_nil] at this
          omega
        have hle : (chunk p (encodeNat i)).length ≤ r.length := hw.trans (by omega)
        simp only [emitStep, state, firstFrame_delimit, afterFrame_delimit, hn, Bool.false_eq_true,
          ite_false, decide_eq_true hle, ite_true, incBits_encodeNat, w]
      have hn := inc_size (encodeNat i)
      rw [incBits_encodeNat] at hn
      rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, he,
        ih _ _ _ t (by simpa using ht) (by rw [List.length_drop]; omega) (by omega)]
      rw [List.length_cons, output, incBits_encodeNat, List.append_assoc out,
        show i + 1 + ps.length = i + (ps.length + 1) by omega]

private def initial (xs : Word) :=
  state xs (encodeNat 4) (List.replicate (xs.length * (8 * (xs.length + 9))) false) []

private def emit (xs : Word) :=
  finish (emitStep^[(bitEncode (initial xs)).length + 1] (initial xs))

private theorem polyEmit : IsPolyTime emit := by
  have hr : IsPolyTime (fun xs : Word =>
      List.replicate (xs.length * (8 * (xs.length + 9))) false) := by
    convert polySize (Polynomial.X * (Polynomial.C 8 * (Polynomial.X + Polynomial.C 9)))
      using 2 with xs
    simp [Polynomial.eval_mul, Polynomial.eval_add]
  have hi : IsPolyTime initial := polyPack rawId
    (polyPack (polyConst _) (polyPack hr (polyConst [])))
  have hloop := IsPolyTime.iterate polyEmitStep 15 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := emitStep_size s
    omega)
  exact (hi.comp hloop).comp (polyPack (polyAfterFrame.comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))

private theorem emit_eq (ps : List Word) :
    emit (ps.map delimit).flatten =
      delimit (encodeNat (4 + ps.length)) ++ output ps (encodeNat 4) := by
  have hp := length_le_length_flatten_delimit ps
  unfold emit initial
  apply run_emit (M := (ps.map delimit).flatten.length + 3)
  · rw [length_bitEncode_bits]
    simp only [state, List.length_append, length_delimit]
    omega
  · rw [List.length_replicate]; exact Nat.mul_le_mul_right _ hp
  · exact le_rfl

private theorem encode_join (xs ys : List (ℕ × ℕ)) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem output_links (es : List (ℕ × ℕ)) (i : ℕ) :
    output (es.map bitEncode) (encodeNat i) = bitEncode (links i es) := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    have hw : chunk (bitEncode e) (encodeNat i) =
        wire (encodeNat (e.1 + 4)) (encodeNat i) ++ wire (encodeNat (e.2 + 4)) (encodeNat i) := by
      change chunk (delimit (encodeNat e.1) ++ encodeNat e.2) _ = _
      have hne : (delimit (encodeNat e.1) ++ encodeNat e.2).isEmpty = false := by
        cases encodeNat e.1 <;> rfl
      simp only [chunk, hne, Bool.false_eq_true, ite_false, firstFrame_delimit,
        afterFrame_delimit, offset, incBits_encodeNat]
    rw [List.map_cons, output, hw, incBits_encodeNat, ih, links, List.append_assoc]
    rfl

private theorem output_jobs (n i : ℕ) (es : List (ℕ × ℕ)) :
    output (List.replicate n [] ++ es.map bitEncode) (encodeNat i) =
      bitEncode (spokes i n ++ links (i + n) es) := by
  induction n generalizing i with
  | zero => simpa [spokes] using output_links es i
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, output, incBits_encodeNat, ih,
      show i + n.succ = i + 1 + n by omega]
    rw [show spokes i (n + 1) = (0, i) :: spokes (i + 1) n by rfl, List.cons_append]
    rfl

private theorem emit_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    emit (List.replicate n false ++ bitEncode es) =
      delimit (encodeNat (4 + n + es.length)) ++ bitEncode (spokes 4 n ++ links (4 + n) es) := by
  have markers (m : ℕ) : ((List.replicate m [] : List Word).map delimit).flatten =
      List.replicate m false := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.map_cons, List.flatten_cons, ih,
        List.replicate_succ]; rfl
  have h := emit_eq (List.replicate n [] ++ es.map bitEncode)
  rw [List.map_append, List.flatten_append, markers, output_jobs, List.length_append,
    List.length_replicate, List.length_map, ← Nat.add_assoc] at h
  exact h

/-! ### The reduction on arbitrary strings -/

-- Translate the second unary field of the graph instance to empty frames.
private def markStep : Option Bool → Bool → Option Bool × Word
  | none, _ => (none, [])
  | some false, b => (some (!b), [])
  | some true, true => (some true, [false])
  | some true, false => (none, [])

private def markers := scan markStep (fun _ => []) (some false)

private theorem markers_eq (k n : ℕ) (bits : Word) :
    markers (encodeKG k n bits) = List.replicate n false := by
  have done : scan markStep (fun _ => []) none bits = [] := by
    induction bits <;> simp [scan, markStep, *]
  have count : scan markStep (fun _ => []) (some true)
      (List.replicate n true ++ false :: bits) = List.replicate n false := by
    induction n with
    | zero => exact done
    | succ n ih => simp [List.replicate_succ, scan, markStep, ih]
  induction k with
  | zero => exact count
  | succ k ih => simpa [markers, encodeKG, List.replicate_succ, scan, markStep] using ih

private def convertGraph (x : Word) : Word :=
  let d := cliqueToDensest x
  let n := firstFrame d
  let es := firstFrame (afterFrame d)
  let k := firstFrame (afterFrame (afterFrame d))
  let g := emit (markers x ++ es)
  if d.isEmpty then [] else if decide (decodeNat n < decodeNat k) then [] else
    delimit (firstFrame g) ++ (delimit (bitEncode hubs ++ afterFrame g) ++ incBits (incBits k))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hd := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hn := hd.comp polyFirstFrame
  have he := (hd.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hd.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hm : IsPolyTime markers := polyScan _ _ _
  have hg := (polyAppend hm he).comp polyEmit
  exact polyIte (hd.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt hn hk) (polyConst [])
      (polyPack (hg.comp polyFirstFrame) (polyPack
        (polyAppend (polyConst _) (hg.comp polyAfterFrame)) ((hk.comp polyInc).comp polyInc))))

private theorem convert_valid (k n : ℕ) (bits : Word) (hl : bits.length = (pairs n).length) :
    convertGraph (encodeKG k n bits) =
      if n < k then [] else bitEncode (target n k (edgesOfBits n bits)) := by
  let es := edgesOfBits n bits
  let tailBits := delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))
  have hd : cliqueToDensest (encodeKG k n bits) = delimit (encodeNat n) ++ tailBits := by
    rw [cliqueToDensest, decodeKG_eq_some_iff.mpr rfl]
    simp only [hl, ite_true]
    rfl
  have hne : (delimit (encodeNat n) ++ tailBits).isEmpty = false := by cases encodeNat n <;> rfl
  have hdec (m : ℕ) : decodeNat (encodeNat m) = m := Option.some.inj (bitDecode_bitEncode m)
  simp only [convertGraph, hd, hne, Bool.false_eq_true, ite_false, tailBits, firstFrame_delimit,
    afterFrame_delimit, markers_eq, emit_graph, incBits_encodeNat, hdec, decide_eq_true_eq]
  rw [← encode_join]
  rfl

private theorem convert_correct (x : Word) :
    vertexCoverDec x = totalDominatingSetDec (convertGraph x) := by
  have reject (hd : cliqueToDensest x = []) : totalDominatingSetDec (convertGraph x) = false := by
    rw [convertGraph, hd]; rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by rw [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    by_cases hl : bits.length = (pairs n).length
    · rw [decodeKG_eq_some_iff] at hx
      subst x
      rw [convert_valid k n bits hl]
      apply Bool.eq_iff_iff.mpr
      rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl]
      split
      · have he : totalDominatingSetDec [] = false := rfl
        rw [he, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs, _⟩
        have h := Finset.card_le_univ s
        rw [Fintype.card_fin] at h
        omega
      · rename_i hk
        simp only [totalDominatingSetDec, bitDecode_bitEncode, decide_eq_true_eq]
        have hb : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n :=
          (all_edges hl _).mpr fun _ _ hu hv _ => ⟨hu, hv⟩
        rw [and_iff_right (wellFormed_target hb k)]
        exact cover_iff hl (le_of_not_gt hk)
    · rw [reject (by simp only [cliqueToDensest, hx, hl, ite_false])]
      rw [decodeKG_eq_some_iff] at hx
      subst x
      rw [vertexCoverDec, Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
      exact fun h => hl h.1

/-- **SAT reduces to TOTAL DOMINATING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: E. J. Cockayne, R. M. Dawes, and S. T. Hedetniemi, "Total
domination in graphs", Networks 10 (1980), 211-219; R. Laskar, J. Pfaff, S. M. Hedetniemi, and S.
T. Hedetniemi, "On the algorithmic complexity of total domination", SIAM Journal on Algebraic and
Discrete Methods 5 (1984), 420-425. -/
public theorem satDec_polyManyOneRed_totalDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalDominatingSetDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨convertGraph, polyConvertGraph, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
