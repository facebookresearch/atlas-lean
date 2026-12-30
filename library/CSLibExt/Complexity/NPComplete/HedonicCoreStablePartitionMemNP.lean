/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HedonicCoreStablePartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# CORE STABLE PARTITION EXISTENCE in hedonic games belongs to NP

For an instance with players `0, …, n - 1`, a certificate `(B, R, G, V)` gives a bound `B`, the
list `R = [0, 1, …, B - 1]`, a label `G[p]` for each player `p`, and for each player `p` a position
`V[p]` in the listing of `p`. The labels give the partition `Π` of the players in which `Π(p)` is
the set of players `r` with `G[r] = G[p]`. The check `check i w` asks that:

* there are `n` listings, `R` has `B` entries, `R ++ [B]` increases, `n ≤ B` and no listing has
  more than `B` entries, so that `R` lists every player and every position of every listing;
* the instance is well formed (`WellFormed`): every coalition that a player `p` lists contains `p`
  and consists of players; the entries at two distinct positions of a listing list different sets
  of players, compared by mutual inclusion, so that lists that order or repeat members
  differently count as one coalition; and some entry of the listing of `p` lists `{p}`, with no
  entry of that listing ranked larger;
* the entry at position `V[p]` of the listing of `p` lists exactly the set `Π(p)`;
* every coalition `S` listed by some player has a member `q` that ranks every entry of its own
  listing that lists `S` no better than the entry at position `V[q]`.

A coalition that blocks `Π` is listed by each of its members, so the last item rules out every
blocking coalition. Conversely, in a core stable partition of a well-formed game every player `p`
lists its own part, since otherwise `{p}` blocks the partition.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with the
  core stable partition `Π`, and a well-formed instance with a core stable partition passes the
  certificate that labels each player by the least member of its part, with `B` the length of the
  encoding `x`; that certificate has at most `11 (|x| + 1)²` bits (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `hedonicCoreStablePartition_mem_NP`: CORE STABLE PARTITION EXISTENCE belongs to NP.

`verify`, `verify_of_decode`, `verify_of_decode_none_left`, `verify_of_decode_none_right`,
`polyVerify` and the final assembly of `hedonicCoreStablePartition_mem_NP` are adapted from
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, whose layout (a check on decoded
instances, its raw counterpart, and their polynomial-time proofs) this module follows. The generic
lemmas about decoded frames and lists (`frames_of_decode`, `frameAt_eq_nil`, `decode_frameAt`,
`decode_entry`, `decode_append_delimit`, `decode_afterFrame`, `getD_mem`, `zip_iff_isChain`,
`eq_range_of_isChain`, `getD_ofFn`) are private glue; sibling membership proofs may carry the same
glue.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HedonicCoreStablePartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

-- The certificate `(B, R, G, V)`: a bound `B`, the list `R = [0, 1, …, B - 1]` that the check
-- walks for positions, for each player `p` the label `G[p]` of its part, and for each player `p`
-- the position `V[p]`, in its listing, of its own part.
private abbrev Certificate := ℕ × List ℕ × List ℕ × List ℕ

-- A coalition `S` listed by player `j` contains `j` and consists of players below `n`.
private def entryOk (n j : ℕ) (S : List ℕ) : Bool := decide (j ∈ S) && S.all fun q => decide (q < n)

-- The entries at two distinct positions `k` and `k'` of a listing `ℓ` list different coalitions.
private def pairOk (ℓ : List (List ℕ × ℕ)) (k k' : ℕ) : Bool :=
  !decide (k < ℓ.length) || !decide (k' < ℓ.length) || decide (k' = k) ||
    !decide ((ℓ.getD k ([], 0)).1.toFinset = (ℓ.getD k' ([], 0)).1.toFinset)

-- The entry `c` of the listing `ℓ` of player `j` lists `{j}`, and no entry of `ℓ` has a larger
-- rank.
private def singleTop (j : ℕ) (ℓ : List (List ℕ × ℕ)) (c : List ℕ × ℕ) : Bool :=
  decide (c.1.toFinset = {j}) && ℓ.all fun c' => decide (c'.2 ≤ c.2)

-- A player `r` below `n` with the label `g` belongs to `S`.
private def coverOk (n : ℕ) (G : List ℕ) (g : ℕ) (S : List ℕ) (r : ℕ) : Bool :=
  !decide (r < n) || !decide (G.getD r 0 = g) || decide (r ∈ S)

-- Player `j`, if `j < n`, has a well-formed listing, and the entry at position `V[j]` of it lists
-- exactly the players `r < n` with the label `G[r] = G[j]`.
private def playerOk (n : ℕ) (L : List (List (List ℕ × ℕ))) (R G V : List ℕ) (j : ℕ) : Bool :=
  !decide (j < n) ||
    ((L.getD j []).all (fun c => entryOk n j c.1) &&
      (R.all fun k => R.all (pairOk (L.getD j []) k)) &&
      (L.getD j []).any (singleTop j (L.getD j [])) &&
      decide (V.getD j 0 < (L.getD j []).length) &&
      (((L.getD j []).getD (V.getD j 0) ([], 0)).1.all fun a =>
        decide (G.getD a 0 = G.getD j 0)) &&
      R.all (coverOk n G (G.getD j 0) ((L.getD j []).getD (V.getD j 0) ([], 0)).1))

-- The rank that player `q` gives the entry at position `V[q]` of its listing.
private def ownRank (L : List (List (List ℕ × ℕ))) (V : List ℕ) (q : ℕ) : ℕ :=
  ((L.getD q []).getD (V.getD q 0) ([], 0)).2

-- Player `q` ranks no entry listing the members of `S` better than its own part.
private def memberOk (L : List (List (List ℕ × ℕ))) (V : List ℕ) (S : List ℕ) (q : ℕ) : Bool :=
  (L.getD q []).all fun d => !decide (d.1.toFinset = S.toFinset) || decide (ownRank L V q ≤ d.2)

-- Some member of the coalition `c.1` ranks no entry listing it better than its own part.
private def unblocked (L : List (List (List ℕ × ℕ))) (V : List ℕ) (c : List ℕ × ℕ) : Bool :=
  c.1.any (memberOk L V c.1)

-- The check of a certificate against a decoded instance. The comparison of the lengths of `R` and
-- `(R ++ [B]).tail`, always true, is the one that the raw loop over pairs of entries makes.
private def check (i : HedonicCoreStablePartitionInstance) (w : Certificate) : Bool :=
  decide (i.2.length = i.1) && decide (w.2.1.length = w.1) &&
    (decide (w.2.1.length = (w.2.1 ++ [w.1]).tail.length) &&
      (w.2.1.zip (w.2.1 ++ [w.1]).tail).all fun q => decide (q.1 < q.2)) &&
    !decide (w.1 < i.1) && (i.2.all fun ℓ => !decide (w.1 < ℓ.length)) &&
    w.2.1.all (playerOk i.1 i.2 w.2.1 w.2.2.1 w.2.2.2) &&
    i.2.all fun ℓ => ℓ.all (unblocked i.2 w.2.2.2)

/-! ### The check on raw bit strings -/

-- `q = c` for binary naturals, read on `delimit c ++ q`.
private def eqRaw (c q : List Bool) : Bool := decide (decodeNat q = decodeNat c)

-- `q < c` for binary naturals, read on `delimit c ++ q`.
private def ltRaw (c q : List Bool) : Bool := decide (decodeNat q < decodeNat c)

-- The lists `u` and `v` have the same members.
private def seteqRaw (u v : List Bool) : Bool :=
  allF (fun v a => anyF eqRaw a v) v u && allF (fun u a => anyF eqRaw a u) u v

-- A coalition `S` listed by player `j` contains `j` and consists of players below `n`.
private def entryAux (j n S : List Bool) : Bool := anyF eqRaw j S && allF ltRaw n S

-- The positions `k` and `k'` of a listing `ℓ`.
private def pairAux (ℓ k k' : List Bool) : Bool :=
  !frameLt k ℓ || !frameLt k' ℓ || eqRaw k k' ||
    !seteqRaw (firstFrame (frameAt k ℓ)) (firstFrame (frameAt k' ℓ))

-- The position `k` against every position in `R` of a listing `ℓ`.
private def rowAux (ℓ R k : List Bool) : Bool :=
  allF (fun ctx k' => pairAux (afterFrame ctx) (firstFrame ctx) k') (delimit k ++ ℓ) R

-- The entry `c` of the listing `ℓ` of player `j` lists `{j}`, and no entry of `ℓ` has a larger
-- rank.
private def singleAux (j ℓ c : List Bool) : Bool :=
  (allF eqRaw j (firstFrame c) && anyF eqRaw j (firstFrame c)) &&
    allF (fun r c' => !ltRaw (afterFrame c') r) (afterFrame c) ℓ

-- A player `r` below `n` with the label `g` in the labels `G` belongs to `S`.
private def coverAux (n G g S r : List Bool) : Bool :=
  !ltRaw n r || !eqRaw g (frameAt r G) || anyF eqRaw r S

-- Player `j`, for `n` players with listings `L`, positions `R`, labels `G` and own positions `V`.
private def playerAux (n L R G V j : List Bool) : Bool :=
  !ltRaw n j ||
    (allF (fun ctx c => entryAux (firstFrame ctx) (afterFrame ctx) (firstFrame c))
        (delimit j ++ n) (frameAt j L) &&
      allF (fun ctx k => rowAux (firstFrame ctx) (afterFrame ctx) k)
        (delimit (frameAt j L) ++ R) R &&
      anyF (fun ctx c => singleAux (firstFrame ctx) (afterFrame ctx) c) (delimit j ++ frameAt j L)
        (frameAt j L) &&
      frameLt (frameAt j V) (frameAt j L) &&
      allF (fun ctx a => eqRaw (afterFrame ctx) (frameAt a (firstFrame ctx)))
        (delimit G ++ frameAt j G) (firstFrame (frameAt (frameAt j V) (frameAt j L))) &&
      allF (fun ctx r => coverAux (firstFrame ctx) (firstFrame (afterFrame ctx))
          (firstFrame (afterFrame (afterFrame ctx))) (afterFrame (afterFrame (afterFrame ctx))) r)
        (delimit n ++ (delimit G ++ (delimit (frameAt j G) ++
          firstFrame (frameAt (frameAt j V) (frameAt j L))))) R)

-- Player `q`, with listings `L` and own positions `V`, ranks no entry listing the members of `S`
-- better than its own part.
private def memberAux (L V S q : List Bool) : Bool :=
  allF (fun ctx d => !seteqRaw (firstFrame d) (afterFrame ctx) ||
      !ltRaw (firstFrame ctx) (afterFrame d))
    (delimit (afterFrame (frameAt (frameAt q V) (frameAt q L))) ++ S) (frameAt q L)

-- Some member of the coalition of the entry `c` ranks no entry listing it better than its own part.
private def unblockedAux (L V c : List Bool) : Bool :=
  anyF (fun ctx q => memberAux (firstFrame ctx) (firstFrame (afterFrame ctx))
      (afterFrame (afterFrame ctx)) q)
    (delimit L ++ (delimit V ++ firstFrame c)) (firstFrame c)

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (firstFrame x) (afterFrame x) &&
    frameCountEq (firstFrame w) (firstFrame (afterFrame w)) &&
    all2 (fun _ a b => ltRaw b a) [] (firstFrame (afterFrame w))
      (afterFrame (firstFrame (afterFrame w) ++ delimit (firstFrame w))) &&
    !ltRaw (firstFrame x) (firstFrame w) &&
    allF (fun B ℓ => !frameLt B ℓ) (firstFrame w) (afterFrame x) &&
    allF (fun ctx j => playerAux (firstFrame ctx) (firstFrame (afterFrame ctx))
        (firstFrame (afterFrame (afterFrame ctx)))
        (firstFrame (afterFrame (afterFrame (afterFrame ctx))))
        (afterFrame (afterFrame (afterFrame (afterFrame ctx)))) j)
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++
        (delimit (firstFrame (afterFrame w)) ++ (delimit (firstFrame (afterFrame (afterFrame w))) ++
          afterFrame (afterFrame (afterFrame w))))))
      (firstFrame (afterFrame w)) &&
    allF (fun ctx ℓ => allF (fun ctx c => unblockedAux (firstFrame ctx) (afterFrame ctx) c) ctx ℓ)
      (delimit (afterFrame x) ++ afterFrame (afterFrame (afterFrame w))) (afterFrame x)

/-! ### The raw check reads the decoded instance -/

-- A decoded list is the concatenation of the frames of payloads that decode to its elements.
-- Adapted from the private `blocks_of_decode` of `PolynomialEncoding/FrameLoop.lean`, with the
-- frame decomposition added.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), undelimitBlocks x = some bs ∧ x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Out of range, `frameAt` gives the empty payload.
private theorem frameAt_eq_nil {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  obtain ⟨bs, hb, -, hf⟩ := frames_of_decode h
  simp only [frameAt, hb]
  exact List.getD_eq_default _ _ (hf.length_eq ▸ hj)

-- `frameAt` reads the element at a binary index, and the value of the empty payload out of range.
private theorem decode_frameAt {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {d : α} (hd : bitDecode (α := α) [] = some d)
    (j : List Bool) : bitDecode (α := α) (frameAt j x) = some (as.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  · rw [frameAt_eq_nil h (not_lt.mp hj), List.getD_eq_default _ _ (not_lt.mp hj)]
    exact hd

-- The coalition and the rank of the entry at a binary index of a decoded listing.
private theorem decode_entry {ℓr : List Bool} {ℓ : List (List ℕ × ℕ)}
    (h : bitDecode ℓr = some ℓ) (k : List Bool) :
    bitDecode (α := List ℕ) (firstFrame (frameAt k ℓr)) =
        some (ℓ.getD (decodeNat k) ([], 0)).1 ∧
      decodeNat (afterFrame (frameAt k ℓr)) = (ℓ.getD (decodeNat k) ([], 0)).2 := by
  by_cases hk : decodeNat k < ℓ.length
  · rw [List.getD_eq_getElem _ _ hk]
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (frameAt_decode h hk)
    exact ⟨h₁, Option.some.inj h₂⟩
  · rw [frameAt_eq_nil h (not_lt.mp hk), List.getD_eq_default _ _ (not_lt.mp hk)]
    exact ⟨rfl, rfl⟩

-- Appending a frame to a decoded list of naturals appends its value.
private theorem decode_append_delimit {u : List Bool} {us : List ℕ}
    (h : bitDecode (α := List ℕ) u = some us) (p : List Bool) :
    bitDecode (α := List ℕ) (u ++ delimit p) = some (us ++ [decodeNat p]) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have he : (bs.map delimit).flatten ++ delimit p = ((bs ++ [p]).map delimit).flatten := by simp
  rw [he, undelimitBlocks_flatten_delimit]
  simp

-- Dropping the first frame of a decoded list drops its first element.
private theorem decode_afterFrame {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    bitDecode (α := List α) (afterFrame x) = some as.tail := by
  obtain ⟨bs, -, rfl, hf⟩ := frames_of_decode h
  cases hf with
  | nil => rfl
  | @cons b a bs' as' _ hf' =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr hf'

private theorem memRaw_eq (a : List Bool) {v : List Bool} {vs : List ℕ}
    (hv : bitDecode v = some vs) : anyF eqRaw a v = decide (decodeNat a ∈ vs) := by
  rw [anyF_decode (Q := fun y => decide (y = decodeNat a)) hv fun q y hq => by
    rw [eqRaw, Option.some.inj hq], Bool.eq_iff_iff]
  simp

private theorem seteqRaw_eq {u v : List Bool} {us vs : List ℕ} (hu : bitDecode u = some us)
    (hv : bitDecode v = some vs) : seteqRaw u v = decide (us.toFinset = vs.toFinset) := by
  rw [seteqRaw, allF_decode (Q := fun a => decide (a ∈ vs)) hu fun a y ha => by
      rw [memRaw_eq a hv, Option.some.inj ha],
    allF_decode (Q := fun a => decide (a ∈ us)) hv fun a y ha => by
      rw [memRaw_eq a hu, Option.some.inj ha], Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Finset.ext_iff,
    List.mem_toFinset]
  exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩

private theorem entryAux_eq (j n : List Bool) {S : List Bool} {Ss : List ℕ}
    (hS : bitDecode S = some Ss) : entryAux j n S = entryOk (decodeNat n) (decodeNat j) Ss := by
  rw [entryAux, entryOk, memRaw_eq j hS,
    allF_decode (Q := fun q => decide (q < decodeNat n)) hS fun q y hq => by
      rw [ltRaw, Option.some.inj hq]]

private theorem pairAux_eq {ℓr : List Bool} {ℓ : List (List ℕ × ℕ)} (h : bitDecode ℓr = some ℓ)
    (k k' : List Bool) : pairAux ℓr k k' = pairOk ℓ (decodeNat k) (decodeNat k') := by
  rw [pairAux, pairOk, frameLt_decode h, frameLt_decode h, eqRaw,
    seteqRaw_eq (decode_entry h k).1 (decode_entry h k').1]

private theorem rowAux_eq {ℓr Rr : List Bool} {ℓ : List (List ℕ × ℕ)} {R : List ℕ}
    (h : bitDecode ℓr = some ℓ) (hR : bitDecode Rr = some R) (k : List Bool) :
    rowAux ℓr Rr k = R.all (pairOk ℓ (decodeNat k)) :=
  allF_decode hR fun k' y hk' => by
    rw [afterFrame_delimit, firstFrame_delimit, pairAux_eq h, Option.some.inj hk']

private theorem singleAux_eq (j : List Bool) {ℓr c : List Bool} {ℓ : List (List ℕ × ℕ)}
    {cs : List ℕ × ℕ} (h : bitDecode ℓr = some ℓ) (hc : bitDecode c = some cs) :
    singleAux j ℓr c = singleTop (decodeNat j) ℓ cs := by
  obtain ⟨S, r⟩ := cs
  obtain ⟨hS, hr⟩ := decode_pair_fields hc
  rw [singleAux, singleTop, memRaw_eq j hS,
    allF_decode (Q := fun q => decide (q = decodeNat j)) hS fun q y hq => by
      rw [eqRaw, Option.some.inj hq],
    allF_decode (Q := fun c' => decide (c'.2 ≤ r)) h fun c' y hc' => by
      obtain ⟨S', r'⟩ := y
      rw [ltRaw, Option.some.inj hr, Option.some.inj (decode_pair_fields hc').2,
        Bool.eq_iff_iff]
      simp]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Finset.ext_iff,
    List.mem_toFinset, Finset.mem_singleton]
  exact ⟨fun h q => ⟨h.1 q, fun hq => hq ▸ h.2⟩, fun h => ⟨fun q hq => (h q).1 hq, (h _).2 rfl⟩⟩

private theorem coverAux_eq (n g r : List Bool) {Gr S : List Bool} {G Ss : List ℕ}
    (hG : bitDecode Gr = some G) (hS : bitDecode S = some Ss) :
    coverAux n Gr g S r = coverOk (decodeNat n) G (decodeNat g) Ss (decodeNat r) := by
  rw [coverAux, coverOk, ltRaw, eqRaw, memRaw_eq r hS,
    Option.some.inj (decode_frameAt hG (d := 0) rfl r)]

private theorem playerAux_eq (n j : List Bool) {Lr Rr Gr Vr : List Bool}
    {L : List (List (List ℕ × ℕ))} {R G V : List ℕ} (hL : bitDecode Lr = some L)
    (hR : bitDecode Rr = some R) (hG : bitDecode Gr = some G) (hV : bitDecode Vr = some V) :
    playerAux n Lr Rr Gr Vr j = playerOk (decodeNat n) L R G V (decodeNat j) := by
  have hℓ := decode_frameAt hL (d := []) rfl j
  have ht := Option.some.inj (decode_frameAt hV (d := 0) rfl j)
  have hg := Option.some.inj (decode_frameAt hG (d := 0) rfl j)
  obtain ⟨hd₁, -⟩ := decode_entry hℓ (frameAt j Vr)
  rw [ht] at hd₁
  rw [playerAux, playerOk, ltRaw,
    allF_decode (Q := fun c => entryOk (decodeNat n) (decodeNat j) c.1) hℓ fun c cs hc => by
      obtain ⟨S, r⟩ := cs
      rw [firstFrame_delimit, afterFrame_delimit, entryAux_eq j n (decode_pair_fields hc).1],
    allF_decode (c := delimit (frameAt j Lr) ++ Rr)
      (Q := fun k => R.all (pairOk (L.getD (decodeNat j) []) k)) hR fun k y hk => by
        rw [firstFrame_delimit, afterFrame_delimit, rowAux_eq hℓ hR, Option.some.inj hk],
    anyF_decode (Q := singleTop (decodeNat j) (L.getD (decodeNat j) [])) hℓ fun c cs hc => by
      rw [firstFrame_delimit, afterFrame_delimit, singleAux_eq j hℓ hc],
    frameLt_decode hℓ, ht,
    allF_decode (Q := fun a => decide (G.getD a 0 = G.getD (decodeNat j) 0)) hd₁ fun a y ha => by
      rw [firstFrame_delimit, afterFrame_delimit, eqRaw, hg,
        Option.some.inj (decode_frameAt hG (d := 0) rfl a), Option.some.inj ha],
    allF_decode (Q := coverOk (decodeNat n) G (G.getD (decodeNat j) 0)
        ((L.getD (decodeNat j) []).getD (V.getD (decodeNat j) 0) ([], 0)).1) hR fun r y hr => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      rw [coverAux_eq n _ r hG hd₁, hg, Option.some.inj hr]]

private theorem memberAux_eq (q : List Bool) {Lr Vr S : List Bool} {L : List (List (List ℕ × ℕ))}
    {V Ss : List ℕ} (hL : bitDecode Lr = some L) (hV : bitDecode Vr = some V)
    (hS : bitDecode S = some Ss) :
    memberAux Lr Vr S q = memberOk L V Ss (decodeNat q) := by
  have hℓ := decode_frameAt hL (d := []) rfl q
  have ht := Option.some.inj (decode_frameAt hV (d := 0) rfl q)
  obtain ⟨-, ho⟩ := decode_entry hℓ (frameAt q Vr)
  rw [ht] at ho
  rw [memberAux, memberOk]
  exact allF_decode hℓ fun d ds hd => by
    obtain ⟨D, r⟩ := ds
    obtain ⟨hD, hr⟩ := decode_pair_fields hd
    rw [firstFrame_delimit, afterFrame_delimit, seteqRaw_eq hD hS, ltRaw, ho,
      Option.some.inj hr, Bool.eq_iff_iff]
    simp [ownRank]

private theorem unblockedAux_eq {Lr Vr c : List Bool} {L : List (List (List ℕ × ℕ))}
    {V : List ℕ} {cs : List ℕ × ℕ} (hL : bitDecode Lr = some L) (hV : bitDecode Vr = some V)
    (hc : bitDecode c = some cs) : unblockedAux Lr Vr c = unblocked L V cs := by
  obtain ⟨S, r⟩ := cs
  have hS := (decode_pair_fields hc).1
  rw [unblockedAux, unblocked]
  exact anyF_decode hS fun q y hq => by
    simp only [firstFrame_delimit, afterFrame_delimit]
    rw [memberAux_eq q hL hV hS, Option.some.inj hq]

-- On a decoded instance and certificate, the raw check is the check.
private theorem checkRaw_eq {x w : List Bool} {i : HedonicCoreStablePartitionInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, L⟩ := i
  obtain ⟨B, R, G, V⟩ := c
  obtain ⟨hN, hL⟩ := decode_pair_fields hx
  obtain ⟨hB, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hR, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hG, hV⟩ := decode_pair_fields hw₂
  have en := Option.some.inj hN
  have eB := Option.some.inj hB
  simp only [check]
  rw [checkRaw, frameCountEq_decode hL, frameCountEq_decode hR,
    all2_decode (Q := fun a b => decide (a < b)) hR
      (decode_afterFrame (decode_append_delimit hR _)) fun a b y z ha hb => by
        rw [ltRaw, Option.some.inj ha, Option.some.inj hb],
    ltRaw,
    allF_decode (Q := fun ℓ => !decide (B < ℓ.length)) hL fun ℓ ℓs hℓ => by
      rw [frameLt_decode hℓ, eB],
    allF_decode (Q := playerOk n L R G V) hR fun j y hj => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      rw [playerAux_eq _ j hL hR hG hV, en, Option.some.inj hj],
    allF_decode (Q := fun ℓ => ℓ.all (unblocked L V)) hL fun ℓ ℓs hℓ => by
      exact allF_decode hℓ fun c cs hc => by
        simp only [firstFrame_delimit, afterFrame_delimit]
        exact unblockedAux_eq hL hV hc,
    en, eB]

-- The verifier: the instance and the certificate decode, and the check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HedonicCoreStablePartitionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem verify_of_decode {x w : List Bool} {i : HedonicCoreStablePartitionInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := HedonicCoreStablePartitionInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyEqStep : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) :=
  polyNatEq polyAfterFrame polyFirstFrame

private theorem polySeteqRaw {u v : List Bool → List Bool} (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => seteqRaw (u s) (v s) := by
  have hM : IsPolyTime fun s => anyF eqRaw (afterFrame s) (firstFrame s) :=
    polyAnyF polyEqStep polyAfterFrame polyFirstFrame
  exact combine Bool.and (polyAllF (P := fun v a => anyF eqRaw a v) hM hv hu)
    (polyAllF (P := fun u a => anyF eqRaw a u) hM hu hv)

private theorem polyEntryAux {j n S : List Bool → List Bool} (hj : IsPolyTime j)
    (hn : IsPolyTime n) (hS : IsPolyTime S) : IsPolyTime fun s => entryAux (j s) (n s) (S s) :=
  combine Bool.and (polyAnyF polyEqStep hj hS)
    (polyAllF (polyNatLt polyAfterFrame polyFirstFrame) hn hS)

private theorem polyPairAux {ℓ k k' : List Bool → List Bool} (hℓ : IsPolyTime ℓ)
    (hk : IsPolyTime k) (hk' : IsPolyTime k') :
    IsPolyTime fun s => pairAux (ℓ s) (k s) (k' s) :=
  combine Bool.or (combine Bool.or (combine Bool.or (polyNotB (polyFrameLt hk hℓ))
      (polyNotB (polyFrameLt hk' hℓ))) (polyNatEq hk' hk))
    (polyNotB (polySeteqRaw ((polyFrameAt hk hℓ).comp polyFirstFrame)
      ((polyFrameAt hk' hℓ).comp polyFirstFrame)))

private theorem polyRowAux {ℓ R k : List Bool → List Bool} (hℓ : IsPolyTime ℓ)
    (hR : IsPolyTime R) (hk : IsPolyTime k) : IsPolyTime fun s => rowAux (ℓ s) (R s) (k s) :=
  polyAllF (P := fun ctx k' => pairAux (afterFrame ctx) (firstFrame ctx) k')
    (polyPairAux (polyFirstFrame.comp polyAfterFrame) (polyFirstFrame.comp polyFirstFrame)
      polyAfterFrame) (polyPack hk hℓ) hR

private theorem polySingleAux {j ℓ c : List Bool → List Bool} (hj : IsPolyTime j)
    (hℓ : IsPolyTime ℓ) (hc : IsPolyTime c) : IsPolyTime fun s => singleAux (j s) (ℓ s) (c s) :=
  combine Bool.and (combine Bool.and (polyAllF polyEqStep hj (hc.comp polyFirstFrame))
      (polyAnyF polyEqStep hj (hc.comp polyFirstFrame)))
    (polyAllF (P := fun r c' => !ltRaw (afterFrame c') r)
      (polyNotB (polyNatLt polyFirstFrame (polyAfterFrame.comp polyAfterFrame)))
      (hc.comp polyAfterFrame) hℓ)

private theorem polyCoverAux {n G g S r : List Bool → List Bool} (hn : IsPolyTime n)
    (hG : IsPolyTime G) (hg : IsPolyTime g) (hS : IsPolyTime S) (hr : IsPolyTime r) :
    IsPolyTime fun s => coverAux (n s) (G s) (g s) (S s) (r s) :=
  combine Bool.or (combine Bool.or (polyNotB (polyNatLt hr hn))
      (polyNotB (polyNatEq (polyFrameAt hr hG) hg)))
    (polyAnyF polyEqStep hr hS)

private theorem polyPlayerAux {n L R G V j : List Bool → List Bool} (hn : IsPolyTime n)
    (hL : IsPolyTime L) (hR : IsPolyTime R) (hG : IsPolyTime G) (hV : IsPolyTime V)
    (hj : IsPolyTime j) : IsPolyTime fun s => playerAux (n s) (L s) (R s) (G s) (V s) (j s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hℓ := polyFrameAt hj hL
  have ht := polyFrameAt hj hV
  have hg := polyFrameAt hj hG
  have hd := (polyFrameAt ht hℓ).comp hF
  exact combine Bool.or (polyNotB (polyNatLt hj hn))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF (P := fun ctx c => entryAux (firstFrame ctx) (afterFrame ctx) (firstFrame c))
        (polyEntryAux (hF.comp hF) (hF.comp hA) (hA.comp hF)) (polyPack hj hn) hℓ)
      (polyAllF (P := fun ctx k => rowAux (firstFrame ctx) (afterFrame ctx) k)
        (polyRowAux (hF.comp hF) (hF.comp hA) hA) (polyPack hℓ hR) hR))
      (polyAnyF (P := fun ctx c => singleAux (firstFrame ctx) (afterFrame ctx) c)
        (polySingleAux (hF.comp hF) (hF.comp hA) hA) (polyPack hj hℓ) hℓ))
      (polyFrameLt ht hℓ))
      (polyAllF (P := fun ctx a => eqRaw (afterFrame ctx) (frameAt a (firstFrame ctx)))
        (polyNatEq (polyFrameAt hA (hF.comp hF)) (hF.comp hA)) (polyPack hG hg) hd))
      (polyAllF (P := fun ctx r => coverAux (firstFrame ctx) (firstFrame (afterFrame ctx))
          (firstFrame (afterFrame (afterFrame ctx))) (afterFrame (afterFrame (afterFrame ctx))) r)
        (polyCoverAux (hF.comp hF) ((hF.comp hA).comp hF) (((hF.comp hA).comp hA).comp hF)
          (((hF.comp hA).comp hA).comp hA) hA)
        (polyPack hn (polyPack hG (polyPack hg hd))) hR))

private theorem polyMemberAux {L V S q : List Bool → List Bool} (hL : IsPolyTime L)
    (hV : IsPolyTime V) (hS : IsPolyTime S) (hq : IsPolyTime q) :
    IsPolyTime fun s => memberAux (L s) (V s) (S s) (q s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hℓ := polyFrameAt hq hL
  have ho := (polyFrameAt (polyFrameAt hq hV) hℓ).comp hA
  exact polyAllF
    (P := fun ctx d => !seteqRaw (firstFrame d) (afterFrame ctx) ||
      !ltRaw (firstFrame ctx) (afterFrame d))
    (combine Bool.or (polyNotB (polySeteqRaw (hA.comp hF) (hF.comp hA)))
      (polyNotB (polyNatLt (hA.comp hA) (hF.comp hF))))
    (polyPack ho hS) hℓ

private theorem polyUnblockedAux {L V c : List Bool → List Bool} (hL : IsPolyTime L)
    (hV : IsPolyTime V) (hc : IsPolyTime c) : IsPolyTime fun s => unblockedAux (L s) (V s) (c s) :=
  polyAnyF (P := fun ctx q => memberAux (firstFrame ctx) (firstFrame (afterFrame ctx))
      (afterFrame (afterFrame ctx)) q)
    (polyMemberAux (polyFirstFrame.comp polyFirstFrame)
      ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
      ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame) polyAfterFrame)
    (polyPack hL (polyPack hV (hc.comp polyFirstFrame))) (hc.comp polyFirstFrame)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hLr := hX.comp hA
  have hB := hW.comp hF
  have hRr := (hW.comp hA).comp hF
  have hGr := ((hW.comp hA).comp hA).comp hF
  have hVr := ((hW.comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyFrameCountEq hN hLr) (polyFrameCountEq hB hRr))
      (polyAll2 (P := fun _ a b => ltRaw b a) (polyNatLt (hA.comp hF) (hA.comp hA))
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
        hRr ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hRr
          (hB.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)).comp hA)))
      (polyNotB (polyNatLt hB hN)))
      (polyAllF (P := fun B ℓ => !frameLt B ℓ) (polyNotB (polyFrameLt hF hA)) hB hLr))
      (polyAllF (P := fun ctx j => playerAux (firstFrame ctx) (firstFrame (afterFrame ctx))
          (firstFrame (afterFrame (afterFrame ctx)))
          (firstFrame (afterFrame (afterFrame (afterFrame ctx))))
          (afterFrame (afterFrame (afterFrame (afterFrame ctx)))) j)
        (polyPlayerAux (hF.comp hF) ((hF.comp hA).comp hF) (((hF.comp hA).comp hA).comp hF)
          ((((hF.comp hA).comp hA).comp hA).comp hF) ((((hF.comp hA).comp hA).comp hA).comp hA) hA)
        (polyPack hN (polyPack hLr (polyPack hRr (polyPack hGr hVr)))) hRr))
    (polyAllF (P := fun ctx ℓ => allF (fun ctx c => unblockedAux (firstFrame ctx)
        (afterFrame ctx) c) ctx ℓ)
      (polyAllF (P := fun ctx c => unblockedAux (firstFrame ctx) (afterFrame ctx) c)
        (polyUnblockedAux (hF.comp hF) (hF.comp hA) hA) hF hA)
      (polyPack hLr hVr) hLr)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable HedonicCoreStablePartitionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The check decides the problem -/

private theorem getD_mem {α : Type} {l : List α} {k : ℕ} (d : α) (hk : k < l.length) :
    l.getD k d ∈ l :=
  List.getD_eq_getElem l d hk ▸ List.getElem_mem hk

-- The pairs of the entries of `R` with the entries that follow them in `R ++ [B]` increase
-- exactly when `R ++ [B]` increases.
private theorem zip_iff_isChain {R : List ℕ} {B : ℕ} :
    ((R.zip (R ++ [B]).tail).all fun q => decide (q.1 < q.2)) = true ↔
      List.IsChain (· < ·) (R ++ [B]) := by
  rw [List.isChain_iff_forall₂, List.dropLast_concat, List.forall₂_iff_zip, List.all_eq_true]
  simp

-- A list of `B` naturals that increases, followed by `B`, is `[0, 1, …, B - 1]`.
private theorem eq_range_of_isChain {R : List ℕ} {B : ℕ} (hlen : R.length = B)
    (hc : List.IsChain (· < ·) (R ++ [B])) : R = List.range B := by
  obtain ⟨hR, -, hlt⟩ := List.pairwise_append.mp hc.pairwise
  have hnd : R.Nodup := hR.imp ne_of_lt
  have hsub : R.toFinset ⊆ Finset.range B := fun a ha =>
    Finset.mem_range.2 (hlt a (List.mem_toFinset.1 ha) B (List.mem_singleton_self B))
  have heq : R.toFinset = Finset.range B := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen])
  exact List.Perm.eq_of_pairwise (fun a _ _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl a)) hR
    List.pairwise_lt_range (List.perm_of_nodup_nodup_toFinset_eq hnd List.nodup_range
      (by rw [heq, List.toFinset_range]))

private theorem pairOk_iff {ℓ : List (List ℕ × ℕ)} {k k' : ℕ} :
    pairOk ℓ k k' = true ↔ ∀ (hk : k < ℓ.length) (hk' : k' < ℓ.length), k' ≠ k →
      ℓ[k].1.toFinset ≠ ℓ[k'].1.toFinset := by
  simp only [pairOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · rintro (((h | h) | h) | h) hk hk' hne
    · exact absurd hk h
    · exact absurd hk' h
    · exact absurd h hne
    · rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at h
  · intro h
    by_cases hk : k < ℓ.length
    · by_cases hk' : k' < ℓ.length
      · by_cases hne : k' = k
        · exact Or.inl (Or.inr hne)
        · refine Or.inr ?_
          rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
          exact h hk hk' hne
      · exact Or.inl (Or.inl (Or.inr hk'))
    · exact Or.inl (Or.inl (Or.inl hk))

-- With `R = [0, 1, …, B - 1]` and at most `B` entries, the position checks say that a listing
-- lists no coalition twice.
private theorem pairs_iff {ℓ : List (List ℕ × ℕ)} {B : ℕ} (hB : ℓ.length ≤ B) :
    ((List.range B).all fun k => (List.range B).all (pairOk ℓ k)) = true ↔
      (ℓ.map fun c => c.1.toFinset).Nodup := by
  simp only [List.all_eq_true, List.mem_range, pairOk_iff]
  constructor
  · intro h
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    exact h i (by omega) j (by omega) hi hj (by omega)
  · intro h k _ k' _ hk hk' hne heq
    have := (h.getElem_inj_iff (i := k) (j := k') (hi := by simpa using hk)
      (hj := by simpa using hk')).mp (by simpa using heq)
    exact hne this.symm

private theorem cover_iff {n B : ℕ} {G : List ℕ} {g : ℕ} {S : List ℕ} (hn : n ≤ B) :
    (List.range B).all (coverOk n G g S) = true ↔ ∀ r < n, G.getD r 0 = g → r ∈ S := by
  simp only [List.all_eq_true, List.mem_range, coverOk, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq]
  constructor
  · intro h r hr hg
    rcases h r (by omega) with (h | h) | h
    · omega
    · exact absurd hg h
    · exact h
  · intro h r _
    by_cases hr : r < n
    · by_cases hg : G.getD r 0 = g
      · exact Or.inr (h r hr hg)
      · exact Or.inl (Or.inr hg)
    · exact Or.inl (Or.inl (by omega))

-- For a player `p < n`, with `R = [0, 1, …, B - 1]`, `n ≤ B` and at most `B` entries in the
-- listing of `p`, the player check says that the listing of `p` is well formed and that the
-- entry at position `V[p]` lists exactly the players `r < n` with the label of `p`.
private theorem playerOk_iff {n B : ℕ} {L : List (List (List ℕ × ℕ))} {G V : List ℕ} {p : ℕ}
    (hp : p < n) (hn : n ≤ B) (hB : (L.getD p []).length ≤ B) :
    playerOk n L (List.range B) G V p = true ↔
      ((∀ c ∈ L.getD p [], p ∈ c.1 ∧ ∀ q ∈ c.1, q < n) ∧
        ((L.getD p []).map fun c => c.1.toFinset).Nodup ∧
        ∃ c ∈ L.getD p [], c.1.toFinset = {p} ∧ ∀ c' ∈ L.getD p [], c'.2 ≤ c.2) ∧
      V.getD p 0 < (L.getD p []).length ∧
      (∀ a ∈ ((L.getD p []).getD (V.getD p 0) ([], 0)).1, G.getD a 0 = G.getD p 0) ∧
      ∀ r < n, G.getD r 0 = G.getD p 0 → r ∈ ((L.getD p []).getD (V.getD p 0) ([], 0)).1 := by
  have h₁ : (!decide (p < n)) = false := by simp [hp]
  rw [playerOk, h₁, Bool.false_or]
  simp only [Bool.and_eq_true]
  rw [pairs_iff hB, cover_iff hn]
  simp only [List.all_eq_true, List.any_eq_true, entryOk, singleTop, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

-- A member `q` of `S` does not prefer `S` to the coalition `T` when some entry of its listing
-- that lists `T` has a rank no larger than every entry listing `S`.
private theorem not_prefers {n : ℕ} {L : List (List (List ℕ × ℕ))} {q : Fin n}
    {S T : Finset (Fin n)} {d : List ℕ × ℕ} (hd : d ∈ listing (n, L) q)
    (hdT : d.1.toFinset = T.image Fin.val)
    (hle : ∀ c ∈ listing (n, L) q, c.1.toFinset = S.image Fin.val → d.2 ≤ c.2) :
    ¬ Prefers (n, L) q S T := by
  rintro ⟨c, hc, hcS, hcT⟩
  have := hcT d hd hdT
  have := hle c hc hcS
  omega

-- Soundness: a passing certificate gives a well-formed instance with a core stable partition.
private theorem check_sound {i : HedonicCoreStablePartitionInstance} {w : Certificate}
    (h : check i w = true) : WellFormed i ∧ HedonicCoreStablePartitionFeasible i := by
  classical
  obtain ⟨n, L⟩ := i
  obtain ⟨B, R, G, V⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hRB⟩, -, hz⟩, hBn⟩, hcap⟩, hpl⟩, hbl⟩ := h
  obtain rfl := eq_range_of_isChain hRB (zip_iff_isChain.mp hz)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hBn
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hcap
  have hlen : ∀ p < n, (L.getD p []).length ≤ B := fun p hp => hcap _ (getD_mem [] (by omega))
  have hP := fun p (hp : p < n) => (playerOk_iff hp hBn (hlen p hp)).mp
    (List.all_eq_true.mp hpl p (List.mem_range.2 (by omega)))
  refine ⟨⟨hn, fun p hp => (hP p hp).1⟩, ?_⟩
  -- The partition of the players by their labels.
  let s : Setoid (Fin n) := Setoid.ker fun a => G.getD a.val 0
  refine ⟨Finpartition.ofSetoid s, ?_⟩
  -- The entry at position `V[q]` of the listing of `q` lists the part of `q`.
  have hpart : ∀ q : Fin n, ((L.getD q []).getD (V.getD q 0) ([], 0)).1.toFinset =
      ((Finpartition.ofSetoid s).part q).image Fin.val := by
    intro q
    obtain ⟨hwq, -, hin, hcov⟩ := hP q q.isLt
    ext x
    simp only [Finset.mem_image, List.mem_toFinset, Finpartition.mem_part_ofSetoid_iff_rel]
    constructor
    · intro hx
      have hxn : x < n := ((hwq.1 _ (getD_mem _ (hP q q.isLt).2.1)).2) x hx
      exact ⟨⟨x, hxn⟩, Setoid.ker_def.mpr (hin x hx).symm, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact hcov b b.isLt (Setoid.ker_def.mp hb).symm
  intro S hS
  obtain ⟨p, hpS⟩ := hS
  by_cases hlist : ∃ c ∈ listing (n, L) p, c.1.toFinset = S.image Fin.val
  · obtain ⟨c, hc, hcS⟩ := hlist
    have hcL : L.getD p [] ∈ L := getD_mem [] (by omega)
    obtain ⟨q, hq, hqd⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hbl _ hcL) c hc)
    have hqS : q ∈ S.image Fin.val := hcS ▸ List.mem_toFinset.mpr hq
    obtain ⟨q', hq'S, rfl⟩ := Finset.mem_image.mp hqS
    refine ⟨q', hq'S, not_prefers (getD_mem _ (hP q' q'.isLt).2.1) (hpart q') fun d hd hdS => ?_⟩
    have := List.all_eq_true.mp hqd d hd
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      at this
    rcases this with h | h
    · exact absurd (hdS.trans hcS.symm) h
    · exact h
  · exact ⟨p, hpS, fun ⟨c, hc, hcS, _⟩ => hlist ⟨c, hc, hcS⟩⟩

-- In a core stable partition of a well-formed game, every player lists its own part: otherwise
-- the player's singleton blocks the partition.
private theorem exists_part_entry {n : ℕ} {L : List (List (List ℕ × ℕ))}
    (hwf : WellFormed (n, L)) {P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : IsCoreStable (n, L) P) (q : Fin n) :
    ∃ c ∈ listing (n, L) q, c.1.toFinset = (P.part q).image Fin.val := by
  obtain ⟨p, hp, hnp⟩ := hP {q} (Finset.singleton_nonempty q)
  obtain rfl := Finset.mem_singleton.mp hp
  obtain ⟨c₀, hc₀, hc₀s, -⟩ := (hwf.2 p p.isLt).2.2
  by_contra hno
  exact hnp ⟨c₀, hc₀, by rw [hc₀s, Finset.image_singleton],
    fun c' hc' hc'T => absurd ⟨c', hc', hc'T⟩ hno⟩

-- The label of a player: the least member of its part.
private noncomputable def labelOf {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (a : Fin n) : ℕ :=
  ((P.part a).min' (P.part_nonempty.2 (Finset.mem_univ a))).val

private theorem labelOf_eq_iff {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {a b : Fin n} : labelOf P a = labelOf P b ↔ P.part a = P.part b := by
  have hmin : ∀ (s t : Finset (Fin n)) (hs : s.Nonempty) (ht : t.Nonempty), s = t →
      s.min' hs = t.min' ht := by
    rintro s t hs ht rfl
    rfl
  constructor
  · intro h
    have ha := Finset.min'_mem (P.part a) (P.part_nonempty.2 (Finset.mem_univ a))
    have hb := Finset.min'_mem (P.part b) (P.part_nonempty.2 (Finset.mem_univ b))
    rw [show (P.part a).min' _ = (P.part b).min' _ from Fin.ext h] at ha
    rw [← (P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ a)).mp ha,
      (P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ b)).mp hb]
  · intro h
    exact congrArg Fin.val (hmin _ _ _ _ h)

-- The position, in the listing of a player, of the first entry that lists its part.
private noncomputable def posOf {n : ℕ} (L : List (List (List ℕ × ℕ)))
    (P : Finpartition (Finset.univ : Finset (Fin n))) (a : Fin n) : ℕ :=
  (L.getD a []).findIdx fun c => decide (c.1.toFinset = (P.part a).image Fin.val)

private theorem posOf_lt {n : ℕ} {L : List (List (List ℕ × ℕ))} (hwf : WellFormed (n, L))
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : IsCoreStable (n, L) P) (q : Fin n) :
    posOf L P q < (L.getD q []).length := by
  obtain ⟨c, hc, hcq⟩ := exists_part_entry hwf hP q
  exact List.findIdx_lt_length_of_exists ⟨c, hc, by simpa using hcq⟩

private theorem own_toFinset {n : ℕ} {L : List (List (List ℕ × ℕ))} (hwf : WellFormed (n, L))
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : IsCoreStable (n, L) P) (q : Fin n) :
    ((L.getD q []).getD (posOf L P q) ([], 0)).1.toFinset = (P.part q).image Fin.val := by
  have h := posOf_lt hwf hP q
  rw [List.getD_eq_getElem _ _ h]
  exact of_decide_eq_true (List.findIdx_getElem (w := h))

private theorem getD_ofFn {n : ℕ} {α : Type} (f : Fin n → α) (d : α) {a : ℕ} (ha : a < n) :
    (List.ofFn f).getD a d = f ⟨a, ha⟩ := by
  simp [List.getD_eq_getElem?_getD, ha]

-- Completeness: a well-formed instance with a core stable partition passes the certificate of
-- that partition, for every bound `B` at least the number of players and the length of every
-- listing.
private theorem check_complete {n : ℕ} {L : List (List (List ℕ × ℕ))} (hwf : WellFormed (n, L))
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : IsCoreStable (n, L) P) {B : ℕ}
    (hn : n ≤ B) (hB : ∀ ℓ ∈ L, ℓ.length ≤ B) :
    check (n, L) (B, List.range B, List.ofFn (labelOf P), List.ofFn (posOf L P)) = true := by
  classical
  have hL : L.length = n := hwf.1
  have hpos := posOf_lt hwf hP
  have hown := own_toFinset hwf hP
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨hL, List.length_range⟩, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp
  · rw [zip_iff_isChain, ← List.range_succ]
    exact List.pairwise_lt_range.isChain
  · simpa using hn
  · simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact hB
  · rw [List.all_eq_true]
    intro j _
    by_cases hjn : j < n
    · rw [playerOk_iff hjn hn (hB _ (getD_mem [] (by omega))), getD_ofFn _ _ hjn,
        getD_ofFn _ _ hjn]
      refine ⟨hwf.2 j hjn, hpos ⟨j, hjn⟩, ?_, ?_⟩
      · intro a ha
        have hmem : a ∈ (P.part ⟨j, hjn⟩).image Fin.val := by
          rw [← hown]
          exact List.mem_toFinset.2 ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hmem
        rw [getD_ofFn _ _ b.isLt]
        exact labelOf_eq_iff.mpr
          ((P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).mp hb)
      · intro r hr hrj
        rw [getD_ofFn _ _ hr, labelOf_eq_iff] at hrj
        have hmem : r ∈ (P.part ⟨j, hjn⟩).image Fin.val :=
          Finset.mem_image.mpr ⟨⟨r, hr⟩, hrj ▸ P.mem_part (Finset.mem_univ _), rfl⟩
        rw [← hown] at hmem
        exact List.mem_toFinset.mp hmem
    · simp [playerOk, hjn]
  · rw [List.all_eq_true]
    intro ℓ hℓ
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hℓ
    rw [List.all_eq_true]
    intro c hc
    have hpn : p < n := by omega
    have hcl : c ∈ listing (n, L) p := by
      rw [listing, List.getD_eq_getElem _ _ hp]
      exact hc
    obtain ⟨hpc, hcn⟩ := (hwf.2 p hpn).1 c hcl
    -- The coalition of `c`, as a set of players.
    let S : Finset (Fin n) := Finset.univ.filter fun a => a.val ∈ c.1
    have hS : S.image Fin.val = c.1.toFinset := by
      ext x
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hx
        exact ⟨⟨x, hcn x hx⟩, hx, rfl⟩
    obtain ⟨q, hqS, hnq⟩ := hP S ⟨⟨p, hpn⟩, by simp [S, hpc]⟩
    apply List.any_eq_true.mpr
    refine ⟨q, (Finset.mem_filter.mp hqS).2, ?_⟩
    rw [memberOk, List.all_eq_true]
    intro d hd
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hdS : d.1.toFinset = c.1.toFinset
    · right
      have hex : ∃ d' ∈ listing (n, L) q, d'.1.toFinset = (P.part q).image Fin.val ∧
          d'.2 ≤ d.2 := by
        by_contra hno
        exact hnq ⟨d, hd, hdS.trans hS.symm, fun d' hd' hd'T =>
          not_le.mp fun hle => hno ⟨d', hd', hd'T, hle⟩⟩
      obtain ⟨d', hd', hd'T, hle⟩ := hex
      have hmem : (L.getD q []).getD (posOf L P q) ([], 0) ∈ listing (n, L) q :=
        getD_mem _ (hpos q)
      have heq := List.inj_on_of_nodup_map (hwf.2 q q.isLt).2.1 hmem hd'
        ((hown q).trans hd'T.symm)
      rw [ownRank, getD_ofFn _ _ q.isLt, heq]
      exact hle
    · exact Or.inl hdS

/-! ### The certificate is short -/

private theorem length_certificate_le {B : ℕ} {G V : List ℕ} (hG : G.length ≤ B)
    (hGB : ∀ g ∈ G, g < B) (hV : V.length ≤ B) (hVB : ∀ v ∈ V, v < B) :
    (bitEncode ((B, List.range B, G, V) : Certificate)).length ≤ 11 * (B + 1) ^ 2 := by
  have hb : (bitEncode B).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hR := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range B) B (by simp) fun a ha => List.mem_range.mp ha
  have hG' := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le G B hG hGB
  have hV' := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le V B hV hVB
  change (delimit (bitEncode B) ++ (delimit (bitEncode (List.range B)) ++
    (delimit (bitEncode G) ++ bitEncode V))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **CORE STABLE PARTITION EXISTENCE in hedonic games (individually rational encoding) belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hedonicCoreStablePartition_mem_NP :
    hedonicCoreStablePartitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 11 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HedonicCoreStablePartitionInstance) x with
  | none =>
    simp [hedonicCoreStablePartitionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨n, L⟩ := i
    simp only [hedonicCoreStablePartitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, P, hP⟩
      have hLn : L.length = n := hw.1
      have hn : n ≤ x.length :=
        hLn ▸ Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
      have hsum := sum_le_of_decode List.length
        (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb)
        (decode_pair_fields hx).2
      have hB : ∀ ℓ ∈ L, ℓ.length ≤ x.length := fun ℓ hℓ =>
        ((List.le_sum_of_mem (List.mem_map_of_mem hℓ)).trans hsum).trans
          (length_afterFrame_le x)
      refine ⟨bitEncode ((x.length, List.range x.length, List.ofFn (labelOf P),
        List.ofFn (posOf L P)) : Certificate), ?_, ?_⟩
      · have hlen := length_certificate_le (B := x.length) (G := List.ofFn (labelOf P))
          (V := List.ofFn (posOf L P)) (by simpa using hn)
          (fun g hg => by
            obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hg
            exact lt_of_lt_of_le ((P.part a).min' (P.part_nonempty.2 (Finset.mem_univ a))).isLt hn)
          (by simpa using hn)
          (fun v hv => by
            obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hv
            exact lt_of_lt_of_le (posOf_lt hw hP a) (hB _ (getD_mem [] (by omega))))
        simpa using hlen
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hP hn hB
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.HedonicCoreStablePartition
