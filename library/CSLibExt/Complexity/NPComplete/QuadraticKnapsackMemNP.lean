/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# QUADRATIC KNAPSACK belongs to NP

A certificate for an instance with weights `w₀, …, wₙ₋₁`, capacity `c`, profit matrix `Q` and
bound `K` is a tuple `(m, W, M, P)`: a mask `m` of `n` bits choosing the items, the total weight
`W` of the chosen items, the masks `M` of the chosen pairs, row by row (entry `l` of row `k` is
`mₖ ∧ mₗ`), and the total profit `P` of the chosen pairs. The check `check i z` asks that the
instance is well formed, that `m` has `n` bits, that the weights chosen by `m` sum to `W ≤ c`, that
`M` is the matrix of pair masks of `m`, and that the entries of `Q` chosen by `M`, read row by row,
sum to `P ≥ K`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  feasible set of items (the items that `m` chooses), and a well-formed instance with a feasible
  set `S` passes the certificate of `S`, which has at most `20 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le`).
* `checkRaw`: the check on raw bit strings. The sums are checked with the SUBSET-SUM certificate
  check `Cslib.Complexity.Karp.SSVerify.ssCheck`, given the numbers in canonical binary, the total
  as target and the mask; the comparisons `W ≤ c` and `K ≤ P` use
  `Cslib.Complexity.PolynomialEncoding.FrameLoop.polyNatLt`, and the rest uses the loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckFields`). `checkRaw_eq`
  relates it to `check`, and `verify` adds the decoding tests (`polyVerify`).
* `quadraticKnapsack_mem_NP`: QUADRATIC KNAPSACK belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (blocks blocks_frame unframeBits)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick sum_pick_cons)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: the mask `m` of the chosen items, their total weight `W`, the masks of the
chosen pairs, row by row, and the total profit `P` of the chosen pairs. -/
private abbrev Certificate := List Bool × ℕ × List (List Bool) × ℕ

/-- The masks of the chosen pairs, row by row: entry `l` of row `k` is `mₖ ∧ mₗ`. -/
private def pairMask (m : List Bool) : List (List Bool) := m.map fun b => m.map (b && ·)

/-- The check of a certificate `(m, W, M, P)` against a decoded instance `(w, c, Q, K)`. -/
private def check (i : QuadraticKnapsackInstance) (z : Certificate) : Bool :=
  i.1.all (fun a => decide (0 < a)) && decide (0 < i.2.1) &&
    decide (i.2.2.1.length = i.1.length) &&
    i.2.2.1.all (fun r => decide (r.length = i.1.length)) &&
    decide (z.1.length = i.1.length) && decide ((pick i.1 z.1).sum = z.2.1) &&
    !decide (i.2.1 < z.2.1) && decide (z.2.2.1 = pairMask z.1) &&
    decide ((pick i.2.2.1.flatten z.2.2.1.flatten).sum = z.2.2.2) &&
    !decide (z.2.2.2 < i.2.2.2)

-- The sum that a mask picks, as a sum over positions. The same private glue is in
-- `Karp/MultipleKnapsack.lean`.
private theorem sum_pick_eq_sum_range : ∀ (as : List ℕ) (m : List Bool),
    (pick as m).sum = ∑ k ∈ Finset.range as.length, if m.getD k false then as.getD k 0 else 0
  | [], _ => by simp [pick]
  | a :: as, m => by
    rw [sum_pick_cons, sum_pick_eq_sum_range as m.tail, List.length_cons, Finset.sum_range_succ']
    cases m with
    | nil => simp
    | cons b m => simp [add_comm]

-- The sum that a mask picks, as a sum over the positions it chooses.
private theorem sum_pick_eq_sum_filter (as : List ℕ) (m : List Bool) :
    (pick as m).sum = ∑ k ∈ (Finset.range as.length).filter (m.getD · false), as.getD k 0 := by
  rw [sum_pick_eq_sum_range, Finset.sum_filter]

-- The mask `b ∧ m` picks what `m` picks when `b` holds, and nothing otherwise.
private theorem sum_pick_map_and (b : Bool) : ∀ (r : List ℕ) (m : List Bool),
    (pick r (m.map (b && ·))).sum = if b then (pick r m).sum else 0
  | [], _ => by simp [pick]
  | a :: r, [] => by
    have ih := sum_pick_map_and b r []
    simp only [List.map_nil] at ih
    rw [List.map_nil, sum_pick_cons]
    cases b <;> simp_all
  | a :: r, c :: m => by
    rw [List.map_cons, sum_pick_cons, sum_pick_cons]
    simp only [List.headD_cons, List.tail_cons, sum_pick_map_and b r m]
    cases b <;> cases c <;> simp

-- A mask split after the length of the first list picks from each part separately. The same
-- private glue is in `EnvyFreeAllocation/Membership.lean`.
private theorem pick_append : ∀ (l₁ l₂ : List ℕ) (w₁ w₂ : List Bool), w₁.length = l₁.length →
    pick (l₁ ++ l₂) (w₁ ++ w₂) = pick l₁ w₁ ++ pick l₂ w₂
  | [], _, [], _, _ => rfl
  | a :: l₁, l₂, c :: w₁, w₂, h => by
    simp only [List.cons_append, pick, List.headD_cons, List.tail_cons]
    rw [pick_append l₁ l₂ w₁ w₂ (by simpa using h)]
    cases c <;> simp
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

-- The pair masks of `m`, flattened, pick from the flattened rows the row sums that `m` picks,
-- each counted when the outer mask chooses its row.
private theorem sum_pick_flatten (m : List Bool) : ∀ (Q : List (List ℕ)) (m₁ : List Bool),
    Q.length = m₁.length → (∀ r ∈ Q, r.length = m.length) →
      (pick Q.flatten (m₁.map fun b => m.map (b && ·)).flatten).sum =
        (pick (Q.map fun r => (pick r m).sum) m₁).sum
  | [], [], _, _ => by simp [pick]
  | r :: Q, b :: m₁, hl, hr => by
    simp only [List.flatten_cons, List.map_cons]
    rw [pick_append _ _ _ _ (by simp [hr r (by simp)]), List.sum_append, sum_pick_map_and,
      sum_pick_flatten m Q m₁ (by simpa using hl) (fun r' h' => hr r' (by simp [h'])),
      sum_pick_cons]
    simp
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

-- The profit that the pair masks pick is the double sum over the chosen items.
private theorem profit_eq {Q : List (List ℕ)} {m : List Bool} (hQ : Q.length = m.length)
    (hr : ∀ r ∈ Q, r.length = m.length) :
    (pick Q.flatten (pairMask m).flatten).sum =
      ∑ k ∈ (Finset.range m.length).filter (m.getD · false),
        ∑ l ∈ (Finset.range m.length).filter (m.getD · false), (Q.getD k []).getD l 0 := by
  rw [pairMask, sum_pick_flatten m Q m hQ hr, sum_pick_eq_sum_filter, List.length_map, hQ]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < Q.length := hQ ▸ Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map, sum_pick_eq_sum_filter,
    List.getD_eq_getElem _ _ hk', hr _ (List.getElem_mem hk')]

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible set of
items. -/
private theorem check_sound {i : QuadraticKnapsackInstance} {z : Certificate}
    (h : check i z = true) : WellFormed i ∧ QuadraticKnapsackFeasible i := by
  obtain ⟨ws, c, Q, K⟩ := i
  obtain ⟨m, W, pm, P⟩ := z
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hc⟩, hQ⟩, hr⟩, hm⟩, rfl⟩, hWc⟩, rfl⟩, rfl⟩, hKP⟩ := h
  refine ⟨⟨hw, hc, hQ, hr⟩, (Finset.range ws.length).filter (m.getD · false),
    fun k hk => Finset.mem_range.1 (Finset.mem_filter.1 hk).1, ?_, ?_⟩
  · rw [← sum_pick_eq_sum_filter]
    exact hWc
  · rw [← hm, ← profit_eq (hQ.trans hm.symm) (fun r h => (hr r h).trans hm.symm)]
    exact hKP

/-- The mask of a set `S` of items among `n`. The same private glue, for a predicate, is in
`Karp/MultipleKnapsack.lean`. -/
private def maskOf (n : ℕ) (S : Finset ℕ) : List Bool := (List.range n).map (· ∈ S)

private theorem length_maskOf (n : ℕ) (S : Finset ℕ) : (maskOf n S).length = n := by
  simp [maskOf]

private theorem getD_maskOf {n k : ℕ} (S : Finset ℕ) (hk : k < n) :
    (maskOf n S).getD k false = decide (k ∈ S) := by
  rw [maskOf, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getElem_range]

private theorem filter_maskOf {n : ℕ} {S : Finset ℕ} (hS : ∀ k ∈ S, k < n) :
    (Finset.range n).filter ((maskOf n S).getD · false) = S := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, h⟩
    rw [getD_maskOf S hk] at h
    simpa using h
  · intro hk
    refine ⟨hS k hk, ?_⟩
    rw [getD_maskOf S (hS k hk)]
    simpa using hk

/-- The certificate of a set `S` of items. -/
private def certificateOf (i : QuadraticKnapsackInstance) (S : Finset ℕ) : Certificate :=
  (maskOf i.1.length S, (pick i.1 (maskOf i.1.length S)).sum, pairMask (maskOf i.1.length S),
    (pick i.2.2.1.flatten (pairMask (maskOf i.1.length S)).flatten).sum)

/-- **Completeness.** A well-formed instance with a feasible set `S` of items passes the
certificate of `S`. -/
private theorem check_complete {i : QuadraticKnapsackInstance} (hw : WellFormed i)
    {S : Finset ℕ} (hS : ∀ k ∈ S, k < i.1.length) (hW : ∑ k ∈ S, i.1.getD k 0 ≤ i.2.1)
    (hP : i.2.2.2 ≤ ∑ k ∈ S, ∑ l ∈ S, (i.2.2.1.getD k []).getD l 0) :
    check i (certificateOf i S) = true := by
  obtain ⟨ws, c, Q, K⟩ := i
  obtain ⟨hpos, hc, hQ, hr⟩ := hw
  dsimp only at hS hW hP hpos hc hQ hr
  have hm := length_maskOf ws.length S
  have hf := filter_maskOf hS
  dsimp only [check, certificateOf]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    not_lt, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpos, hc⟩, hQ⟩, hr⟩, hm⟩, trivial⟩, ?_⟩, trivial⟩, trivial⟩, ?_⟩
  · rw [sum_pick_eq_sum_filter, hf]
    exact hW
  · rw [profit_eq (hQ.trans hm.symm) (fun r h => (hr r h).trans hm.symm), hm, hf]
    exact hP

/-! ### The check on raw bit strings -/

-- `normFrames` writes every framed binary payload in canonical form: it appends `true` to a
-- payload that ends with `false`. The same private glue is in
-- `EnvyFreeAllocation/Membership.lean` and `Karp/CardinalitySubsetSum.lean`.
private def normFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun l => if l = some false then [true, true, false] else [false])

/-- The pair masks `M` are those of the mask `m`, read on `M` and `m`. -/
private def pairMaskRaw (m M : List Bool) : Bool :=
  all2 (fun m r b => all2 (fun b e d => decide (e.headD false = (b.headD false && d.headD false)))
    b r m) m M m

/-- The check on the raw fields of an instance `(W, C, Q, K)` and of a certificate
`(m, T, M, P)`. -/
private def checkFields (W C Q K m T M P : List Bool) : Bool :=
  allF (fun _ a => !a.isEmpty) [] W && !C.isEmpty && all2 (fun _ _ _ => true) [] Q W &&
    allF (fun W r => all2 (fun _ _ _ => true) [] r W) W Q && all2 (fun _ _ _ => true) [] m W &&
    ssCheck (delimit (normalizeNat T) ++ normFrames W) (unframeBits m) &&
    !decide (decodeNat C < decodeNat T) && pairMaskRaw m M &&
    ssCheck (delimit (normalizeNat P) ++ normFrames (unframeBits Q))
      (unframeBits (unframeBits M)) &&
    !decide (decodeNat P < decodeNat K)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
    (afterFrame (afterFrame (afterFrame x))) (firstFrame w) (firstFrame (afterFrame w))
    (firstFrame (afterFrame (afterFrame w))) (afterFrame (afterFrame (afterFrame w)))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := QuadraticKnapsackInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- A framed scan over complete frames handles them one at a time.
private theorem blocks_frames (initial : List Bool) (bit : Bool → List Bool)
    (close : Option Bool → List Bool) (ps : List (List Bool)) (r : List Bool) :
    blocks initial bit close ((ps.map delimit).flatten ++ r) =
      (ps.map fun p => initial ++ p.flatMap bit ++ close p.getLast?).flatten ++
        blocks initial bit close r := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [blocks_frame, ih]
    simp only [List.append_assoc]

private theorem normFrames_frames (ps : List (List Bool)) :
    normFrames (ps.map delimit).flatten = (ps.map fun p => delimit (normalizeNat p)).flatten := by
  have h := blocks_frames [] (fun b => [true, b])
    (fun l => if l = some false then [true, true, false] else [false]) ps []
  rw [List.append_nil, Cslib.Complexity.PolynomialEncoding.StreamScan.blocks_nil,
    List.append_nil] at h
  rw [normFrames, h]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have hd := Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append p []
  rw [List.append_nil] at hd
  unfold normalizeNat
  split
  · simp_all [Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append]
    rfl
  · simp_all
    rfl

private theorem unframeBits_append (ps : List (List Bool)) (r : List Bool) :
    unframeBits ((ps.map delimit).flatten ++ r) = ps.flatten ++ unframeBits r := by
  unfold unframeBits
  rw [blocks_frames]
  simp

-- The same private glue is in `KAnonymityMemNP.lean`.
private theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  have h := unframeBits_append ps []
  rwa [List.append_nil, unframeBits, Cslib.Complexity.PolynomialEncoding.StreamScan.blocks_nil,
    List.append_nil] at h

-- A decoded list is a sequence of complete frames whose payloads decode. The same private glue
-- is in `PolynomialEncoding/FrameLoop.lean` and `KAnonymityMemNP.lean`.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem normFrames_of_decode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) : normFrames x = bitEncode as := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, normFrames_frames,
    Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]

private theorem unframeBits_of_decode {x m : List Bool}
    (h : bitDecode (α := List Bool) x = some m) : unframeBits x = m := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  clear h
  rw [unframeBits_frames]
  induction hf with
  | nil => rfl
  | cons hb _ ih => rw [List.flatten_cons, bool_eq_of_decode hb, ih]; rfl

private theorem unframeBits_unframeBits_of_decode {x : List Bool} {M : List (List Bool)}
    (h : bitDecode (α := List (List Bool)) x = some M) :
    unframeBits (unframeBits x) = M.flatten := by
  obtain ⟨rs, rfl, hf⟩ := frames_of_decode h
  clear h
  rw [unframeBits_frames]
  induction hf with
  | nil => simp [unframeBits]
  | cons hr _ ih =>
    obtain ⟨bs, rfl, -⟩ := frames_of_decode hr
    rw [List.flatten_cons, unframeBits_append, ih, ← unframeBits_frames,
      unframeBits_of_decode hr, List.flatten_cons]

-- The rows of a decoded matrix, unframed, are the frames of its entries.
private theorem rows_of_decode {x : List Bool} {Q : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) x = some Q) :
    ∃ bs : List (List Bool), unframeBits x = (bs.map delimit).flatten ∧
      Q.flatten = bs.map decodeNat ∧ ((bs.map delimit).flatten).length ≤ x.length := by
  obtain ⟨rs, rfl, hf⟩ := frames_of_decode h
  clear h
  rw [unframeBits_frames]
  induction hf with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons hr _ ih =>
    obtain ⟨bs, h₁, h₂, h₃⟩ := ih
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hr
    obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp hr
    have he := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hc
    refine ⟨cs ++ bs, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, h₁, he, List.map_append, List.flatten_append]
    · rw [List.flatten_cons, h₂, List.map_append]
    · rw [List.map_append, List.flatten_append, List.length_append, ← he]
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      omega

private theorem ssCheck_bitEncode (as : List ℕ) (t : ℕ) (w : List Bool) :
    ssCheck (delimit (encodeNat t) ++ bitEncode as) w = decide ((pick as w).sum = t) := by
  have he : delimit (encodeNat t) ++ bitEncode as = Cslib.Complexity.Karp.encodeSS as t := by
    rw [Cslib.Complexity.Karp.encodeSS]
    congr 1
    change ((as.map bitEncode).map delimit).flatten = _
    simp [List.flatMap_def, Function.comp_def]
  rw [he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, decide_eq_true_iff]

-- A lockstep check over two lists, each entry compared with a function of the other.
private theorem all_zip_eq {α β : Type} [DecidableEq α] (f : β → α) (l₁ : List α) (l₂ : List β) :
    (decide (l₁.length = l₂.length) && (l₁.zip l₂).all fun q => decide (q.1 = f q.2)) =
      decide (l₁ = l₂.map f) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff, List.forall₂_iff_zip]
  simp only [Prod.forall]

private theorem pairMaskRaw_eq {mw Mw : List Bool} {m : List Bool} {M : List (List Bool)}
    (hm : bitDecode mw = some m) (hM : bitDecode Mw = some M) :
    pairMaskRaw mw Mw = decide (M = pairMask m) := by
  rw [pairMaskRaw, pairMask, ← all_zip_eq]
  refine all2_decode (Q := fun r b => decide (r = m.map (b && ·))) hM hm fun x y r b hx hy => ?_
  rw [← all_zip_eq]
  refine all2_decode (Q := fun a c => decide (a = (b && c))) hx hm fun e d a c he hd => ?_
  rw [bool_eq_of_decode hy, bool_eq_of_decode he, bool_eq_of_decode hd]
  rfl

private theorem not_isEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  cases p with
  | nil => rfl
  | cons b p => simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]

private theorem all2_true_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs ys : List Bool} {as : List α} {bs : List β} (hx : bitDecode xs = some as)
    (hy : bitDecode ys = some bs) :
    all2 (fun _ _ _ => true) [] xs ys = decide (as.length = bs.length) := by
  rw [all2_decode (Q := fun _ _ => true) hx hy fun _ _ _ _ _ _ => rfl]
  simp

/-- On decoded fields, the raw check of the fields is the check. -/
private theorem checkFields_eq {W C Q K m T M P : List Bool} {ws : List ℕ} {c k t p : ℕ}
    {rows : List (List ℕ)} {mask : List Bool} {masks : List (List Bool)}
    (hW : bitDecode W = some ws) (hC : bitDecode C = some c) (hQ : bitDecode Q = some rows)
    (hK : bitDecode K = some k) (hm : bitDecode m = some mask) (hT : bitDecode T = some t)
    (hM : bitDecode M = some masks) (hP : bitDecode P = some p) :
    checkFields W C Q K m T M P = check (ws, c, rows, k) (mask, t, masks, p) := by
  have ec : decodeNat C = c := Option.some.inj hC
  have ek : decodeNat K = k := Option.some.inj hK
  have et : decodeNat T = t := Option.some.inj hT
  have ep : decodeNat P = p := Option.some.inj hP
  obtain ⟨bs, hu, hflat, -⟩ := rows_of_decode hQ
  have hQn : normFrames (unframeBits Q) = bitEncode rows.flatten := by
    rw [hu, normFrames_frames, hflat,
      Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
  simp only [checkFields, check]
  rw [allF_decode (Q := fun a => decide (0 < a)) hW fun b a hb => by
      rw [not_isEmpty_eq, Option.some.inj hb],
    not_isEmpty_eq, all2_true_eq hQ hW,
    allF_decode (Q := fun r => decide (r.length = ws.length)) hQ fun r row hr =>
      all2_true_eq hr hW,
    all2_true_eq hm hW, normFrames_of_decode hW, unframeBits_of_decode hm,
    normalizeNat_eq_encode_decode, ssCheck_bitEncode, pairMaskRaw_eq hm hM, hQn,
    unframeBits_unframeBits_of_decode hM, normalizeNat_eq_encode_decode, ssCheck_bitEncode,
    ec, ek, et, ep]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : QuadraticKnapsackInstance} {z : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some z) : checkRaw x w = check i z := by
  obtain ⟨ws, c, rows, k⟩ := i
  obtain ⟨mask, t, masks, p⟩ := z
  obtain ⟨hW, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hQ, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hm, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hT, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hM, hP⟩ := decode_pair_fields hw₂
  exact checkFields_eq hW hC hQ hK hm hT hM hP

private theorem verify_of_decode {x w : List Bool} {i : QuadraticKnapsackInstance}
    {z : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some z) :
    verify (x, w) = check i z := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := QuadraticKnapsackInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckFields {W C Q K m T M P : List Bool → List Bool} (hW : IsPolyTime W)
    (hC : IsPolyTime C) (hQ : IsPolyTime Q) (hK : IsPolyTime K) (hm : IsPolyTime m)
    (hT : IsPolyTime T) (hM : IsPolyTime M) (hP : IsPolyTime P) :
    IsPolyTime fun s => checkFields (W s) (C s) (Q s) (K s) (m s) (T s) (M s) (P s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have htrue : IsPolyTime fun _ : List Bool => true := polyHead (polyConst [true])
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hNF : IsPolyTime normFrames :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hU : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hSS := Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hpos := polyAllF (P := fun _ a => !a.isEmpty) (polyNotB (hA.comp polyIsEmpty))
    (polyConst []) hW
  have hrows := polyAll2 (P := fun _ _ _ => true) htrue (polyConst []) hQ hW
  have hcols := polyAllF (P := fun W r => all2 (fun _ _ _ => true) [] r W)
    (polyAll2 (P := fun _ _ _ => true) htrue (polyConst []) hA hF) hW hQ
  have hlen := polyAll2 (P := fun _ _ _ => true) htrue (polyConst []) hm hW
  have hsumW := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyPack (hT.comp hN) (hW.comp hNF)) (hm.comp hU)).comp hSS
  have hentry : IsPolyTime fun s => decide ((firstFrame (afterFrame s)).headD false =
      ((firstFrame s).headD false && (afterFrame (afterFrame s)).headD false)) :=
    combine (fun a b => decide (a = b)) (polyHead (hA.comp hF))
      (combine Bool.and (polyHead hF) (polyHead (hA.comp hA)))
  have hrow := polyAll2
    (P := fun b e d => decide (e.headD false = (b.headD false && d.headD false))) hentry
    (hA.comp hA) (hA.comp hF) hF
  have hpairs : IsPolyTime fun s => pairMaskRaw (m s) (M s) := polyAll2
    (P := fun m r b => all2 (fun b e d => decide (e.headD false = (b.headD false &&
      d.headD false))) b r m) hrow hm hM hm
  have hsumP := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyPack (hP.comp hN) ((hQ.comp hU).comp hNF)) ((hM.comp hU).comp hU)).comp hSS
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hpos (polyNotB (hC.comp polyIsEmpty))) hrows) hcols) hlen) hsumW)
    (polyNotB (polyNatLt hC hT))) hpairs) hsumP) (polyNotB (polyNatLt hP hK))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hinst : PolyDecodable QuadraticKnapsackInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_list
        polyDecodable_nat)) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_list
        polyDecodable_bool)) polyDecodable_nat))
  have hraw : IsPolyTime fun s => checkRaw (unframeBits (firstFrame s))
      (unframeBits (afterFrame s)) :=
    polyCheckFields (hX.comp hF) ((hX.comp hA).comp hF) (((hX.comp hA).comp hA).comp hF)
      (((hX.comp hA).comp hA).comp hA) (hW.comp hF) ((hW.comp hA).comp hF)
      (((hW.comp hA).comp hA).comp hF) (((hW.comp hA).comp hA).comp hA)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) hraw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- A sum of naturals is below two to the length of the encoding of the list. The same private
-- glue, in terms of `Nat.size`, is in `EnvyFreeAllocation/Membership.lean`.
private theorem sum_lt_two_pow (as : List ℕ) : as.sum < 2 ^ (bitEncode as).length := by
  induction as with
  | nil => simp [bitEncode]
  | cons a as ih =>
    change a + as.sum < 2 ^ (delimit (bitEncode a) ++ bitEncode as).length
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have ha := Nat.lt_size_self a
    have h₁ : 2 ^ a.size ≤ 2 ^ (2 * a.size + (bitEncode as).length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h₂ : 2 ^ (bitEncode as).length ≤ 2 ^ (2 * a.size + (bitEncode as).length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h₃ : 2 ^ (2 * a.size + 1 + (bitEncode as).length) =
        2 * 2 ^ (2 * a.size + (bitEncode as).length) := by
      rw [show 2 * a.size + 1 + (bitEncode as).length =
        (2 * a.size + (bitEncode as).length) + 1 by omega, pow_succ]
      ring
    omega

private theorem length_bitEncode_masks (L : List (List Bool)) (n : ℕ)
    (h : ∀ r ∈ L, r.length = n) : (bitEncode L).length = L.length * (6 * n + 1) := by
  induction L with
  | nil =>
    change (0 : ℕ) = 0 * _
    simp
  | cons r L ih =>
    change (delimit (bitEncode r) ++ bitEncode L).length = _
    rw [List.length_append, length_delimit, length_bitEncode_bits, h r (by simp),
      ih fun r' h' => h r' (by simp [h']), List.length_cons]
    ring

/-- **The certificate is short.** The certificate of a set of items whose total weight is at most
the capacity is at most `20 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : QuadraticKnapsackInstance}
    (hx : bitDecode x = some i) {S : Finset ℕ} (hS : ∀ k ∈ S, k < i.1.length)
    (hW : ∑ k ∈ S, i.1.getD k 0 ≤ i.2.1) :
    (bitEncode (certificateOf i S)).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨ws, c, rows, k⟩ := i
  obtain ⟨Wp, r₁, rfl, hWp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Cp, r₂, rfl, hCp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Qp, Kp, rfl, hQp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  dsimp only at hS hW
  have hn : ws.length ≤ Wp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hWp
  have ec : decodeNat Cp = c := Option.some.inj hCp
  obtain ⟨bs, -, hflat, hlen⟩ := rows_of_decode hQp
  have hm := length_maskOf ws.length S
  set mk := maskOf ws.length S
  have hwt : ((pick ws mk).sum).size ≤ Cp.length + 1 := by
    have h₁ : (pick ws mk).sum ≤ c := by
      rw [sum_pick_eq_sum_filter, filter_maskOf hS]
      exact hW
    calc ((pick ws mk).sum).size ≤ c.size := Nat.size_le_size h₁
      _ = (normalizeNat Cp).length := by
        rw [normalizeNat_eq_encode_decode, ec, BinaryNatEncoding.length_encodeNat]
      _ ≤ Cp.length + 1 := Cslib.Complexity.FramedCNF.length_normalizeNat_le Cp
  have hpt : ((pick rows.flatten (pairMask mk).flatten).sum).size ≤ 3 * Qp.length := by
    have h₁ : (pick rows.flatten (pairMask mk).flatten).sum ≤ rows.flatten.sum :=
      (Cslib.Complexity.Karp.SSVerify.pick_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
    have h₂ : (bitEncode rows.flatten).length ≤ 3 * Qp.length := by
      rw [hflat, Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
      exact (Cslib.Complexity.PolynomialEncoding.normalized_nat_blocks_length_le bs).trans
        (by omega)
    exact Nat.size_le.mpr (lt_of_le_of_lt h₁ (lt_of_lt_of_le (sum_lt_two_pow _)
      (Nat.pow_le_pow_right (by norm_num) h₂)))
  have hpm : (bitEncode (pairMask mk)).length = ws.length * (6 * ws.length + 1) := by
    rw [length_bitEncode_masks (pairMask mk) ws.length fun r hr => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr
        rw [List.length_map, hm],
      pairMask, List.length_map, hm]
  change (delimit (bitEncode mk) ++ (delimit (bitEncode (pick ws mk).sum) ++
    (delimit (bitEncode (pairMask mk)) ++
      bitEncode (pick rows.flatten (pairMask mk).flatten).sum))).length ≤ _
  simp only [List.length_append, length_delimit, length_bitEncode_bits, hm, hpm,
    BinaryNatEncoding.length_bitEncode]
  have hn2 := Nat.mul_le_mul hn hn
  have hX2 : Wp.length * Wp.length ≤ (2 * Wp.length + 1 + (2 * Cp.length + 1 +
      (2 * Qp.length + 1 + Kp.length))) * (2 * Wp.length + 1 + (2 * Cp.length + 1 +
      (2 * Qp.length + 1 + Kp.length))) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **QUADRATIC KNAPSACK belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem quadraticKnapsack_mem_NP :
    quadraticKnapsackDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := QuadraticKnapsackInstance) x with
  | none =>
    simp [quadraticKnapsackDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [quadraticKnapsackDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, hW, hP⟩
      refine ⟨bitEncode (certificateOf i S), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hS hW
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hS hW hP
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some z =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack
