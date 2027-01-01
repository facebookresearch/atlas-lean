/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Program
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The program computes the reduction

For `m ≥ 3` and a well-formed source instance, the program of `Program` with `N = m + 1` returns the
instance and the bound of `Reduction` for cutoff `.finite m`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget

open MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar

local notation "ISWF" => MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar.WellFormed

/-- The code of a node. -/
private def encN : Node → NC
  | .J v j => (0, v, j, 0)
  | .C v s t => (1, v, s, t)
  | .M e t => (2, e, t, 0)

private theorem encN_injective : Function.Injective encN := by
  intro u w h
  cases u <;> cases w <;> simp_all [encN]

/-- The code of a node of the completed network. -/
private def encC : CNode → CC
  | .real e u => (0, e, encN u)
  | .fill p j => (1, p, (j, 0, 0, 0))

private theorem encC_injective : Function.Injective encC := by
  intro u w h
  cases u <;> cases w <;> simp only [encC, Prod.mk.injEq] at h
  · rw [h.2.1, encN_injective h.2.2]
  · omega
  · omega
  · rw [h.2.1, h.2.2.1]

/-- The code of a slot. -/
private def encS (x : Node × ℕ) : NC × ℕ := (encN x.1, x.2)

private theorem encS_injective : Function.Injective encS := by
  rintro ⟨u, c⟩ ⟨w, d⟩ h
  simp only [encS, Prod.mk.injEq] at h
  rw [encN_injective h.1, h.2]

private theorem idxOf_map_injective {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β}
    (hf : Function.Injective f) (a : α) (l : List α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : b = a
    · subst h; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun e => h (hf e)), List.idxOf_cons_ne _ h, ih]

section Values

variable {N : ℕ} {z : Src}

private theorem zInc_eq (v s : ℕ) : zInc z v s = (cubicOf z).inc v s := by
  simp only [zInc, cubicOf, incList, edgeAt, zEdge]
  congr 2

private theorem zEnds_eq (e d : ℕ) : zEnds z e d = (cubicOf z).ends e d := rfl

private theorem zSide_eq (v s : ℕ) : zSide z v s = (cubicOf z).side v s := by
  simp only [zSide, Cubic.side, zInc_eq, zEnds_eq]

private theorem zSlotAt_eq (e d : ℕ) : zSlotAt z e d = (cubicOf z).slotAt e d := by
  simp only [zSlotAt, Cubic.slotAt, zInc_eq, zEnds_eq]

private theorem zStart_eq (s i : ℕ) : zStart N s i = start N s i := rfl

private theorem zSpine_eq (v s t : ℕ) : zSpine N z v s t = encN ((cubicOf z).spine N v s t) := by
  unfold zSpine Cubic.spine last
  rw [zInc_eq]
  split_ifs <;> rfl

/-- The code of an entry of the out-table, without the number `k`. -/
private def encOut : Option (Node × ℕ × ℕ) → ℕ × NC × ℕ
  | none => noOut
  | some (w, d, _) => (1, encN w, d)

private theorem encOut_ite {p : Prop} [Decidable p] (a b : Option (Node × ℕ × ℕ)) :
    encOut (if p then a else b) = if p then encOut a else encOut b := by
  split_ifs <;> rfl

private theorem zOut_eq (u : Node) (c : ℕ) :
    zOut N z (encN u) c = encOut ((cubicOf z).rOut N u c) := by
  cases u with
  | J v j =>
    change zOutJ N z v j c = _
    rcases c with _ | c
    · simp only [zOutJ, Cubic.rOut, ite_true, encOut_ite, zSpine_eq]
      split_ifs <;> first | rfl | omega
    · simp only [zOutJ, Cubic.rOut, Nat.add_one_ne_zero, ite_false, encOut_ite, zSpine_eq]
      split_ifs <;> first | rfl | omega
  | C v s t =>
    change zOutC N z v s t c = _
    rcases c with _ | c
    · simp only [zOutC, Cubic.rOut, ite_true, zSpine_eq, zSide_eq]
      rfl
    · simp only [zOutC, Cubic.rOut, Nat.add_one_ne_zero, ite_false]
      have hl : endIdx N s t = (zEnding N s t).head? := rfl
      rw [hl]
      cases h : zEnding N s t with
      | nil => rfl
      | cons a l => simp only [List.head?_cons, List.isEmpty_cons, List.headD_cons, zSpine_eq,
          zStart_eq, Bool.false_eq_true, ite_false]; rfl
  | M e t =>
    change zOutM N z e t c = _
    rcases c with _ | c
    · simp only [zOutM, Cubic.rOut, ite_true, encOut_ite, zSpine_eq, zEnds_eq, zSlotAt_eq,
        zStart_eq]
      rfl
    · simp only [zOutM, Cubic.rOut, Nat.add_one_ne_zero, ite_false, encOut_ite, zSpine_eq,
        zEnds_eq, zSlotAt_eq, zStart_eq]
      rfl

private theorem zOut_free (u : Node) (c : ℕ) :
    decide ((zOut N z (encN u) c).1 = 0) = decide ((cubicOf z).rOut N u c = none) := by
  rw [zOut_eq]
  cases (cubicOf z).rOut N u c <;> rfl

private theorem zInFree_eq (u : Node) (d : ℕ) :
    zInFree N (encN u) d = decide ((cubicOf z).rIn N u d = none) := by
  rcases d with _ | d
  · cases u with
    | J v j => simp only [zInFree, Cubic.rIn]; split_ifs <;> simp
    | C v s t => simp [zInFree, Cubic.rIn]
    | M e t => simp only [zInFree, Cubic.rIn]; split_ifs <;> simp
  · cases u with
    | J v j =>
      simp only [zInFree, Cubic.rIn, encN]
      by_cases h : j ≤ 2
      · simp [h, Nat.not_lt.mpr h]
      · simp [h, Nat.lt_of_not_le h]
    | C v s t =>
      have hl : startIdx N s t = (zStarting N s t).head? := rfl
      simp only [zInFree, Cubic.rIn, encN, hl]
      cases h : zStarting N s t <;> simp
    | M e t =>
      simp only [zInFree, Cubic.rIn, encN]
      by_cases h : t = 0 <;> simp [h]

private theorem zphi_eq (hN : 4 ≤ N) (u : Node) : ((zphi N (encN u) : ℕ) : ℤ) = phi N u := by
  cases u with
  | J v j => rfl
  | C v s t => simp [zphi, encN, phi]
  | M e t =>
    simp only [zphi, encN, phi, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false]
    omega

/-- The program lists the codes of the nodes of one copy, if the source has at least as many listed
edges as vertices. -/
private theorem zNodes1_eq (hv : z.1 ≤ z.2.1.length) :
    zNodes1 N z = ((cubicOf z).nodes1 N).map encN := by
  have hvs : zVerts z = List.range z.1 := by
    unfold zVerts
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hv
    rw [hk, List.range_add, List.filter_append, List.filter_eq_self.mpr (fun a ha => by
      simpa using ha), List.filter_eq_nil_iff.mpr (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha; simp), List.append_nil]
  unfold zNodes1 Cubic.nodes1 chainIdx
  rw [hvs]
  simp only [List.map_append, List.map_flatMap, List.map_map, List.map_cons, List.map_nil]
  rfl

private theorem zSlots_eq (hv : z.1 ≤ z.2.1.length) :
    zSlots N z = ((cubicOf z).slots1 N).map encS := by
  unfold zSlots Cubic.slots1
  rw [zNodes1_eq hv, List.flatMap_map, List.map_flatMap]
  rfl

private theorem filter_map_encS {l : List (Node × ℕ)} {p : NC × ℕ → Bool} {p' : Node × ℕ → Bool}
    (h : ∀ x, p (encS x) = p' x) : (l.map encS).filter p = (l.filter p').map encS := by
  rw [List.filter_map, show p ∘ encS = p' from funext h]

private theorem zFreeOut_eq (hv : z.1 ≤ z.2.1.length) :
    zFreeOut N z = ((cubicOf z).freeOut N).map encS := by
  rw [zFreeOut, zSlots_eq hv]; exact filter_map_encS fun x => zOut_free x.1 x.2

private theorem zFreeIn_eq (hv : z.1 ≤ z.2.1.length) :
    zFreeIn N z = ((cubicOf z).freeIn N).map encS := by
  rw [zFreeIn, zSlots_eq hv]; exact filter_map_encS fun x => zInFree_eq x.1 x.2

private theorem zpx_eq (hv : z.1 ≤ z.2.1.length) (p : ℕ) :
    zpx N z p = encS ((cubicOf z).px N p) := by
  rw [zpx, zFreeOut_eq hv]; exact List.getD_map _ (.J 0 0, 0) encS

private theorem zpy_eq (hv : z.1 ≤ z.2.1.length) (p : ℕ) :
    zpy N z p = encS ((cubicOf z).py N p) := by
  rw [zpy, zFreeIn_eq hv]; exact List.getD_map _ (.J 0 0, 0) encS

private theorem zpF_eq (hN : 4 ≤ N) (hv : z.1 ≤ z.2.1.length) (p : ℕ) :
    zpF N z p = (cubicOf z).pF N p := by
  unfold zpF Cubic.pF Cubic.pK
  rw [zpx_eq hv, zpy_eq hv]
  simp only [encS]
  rw [← zphi_eq hN ((cubicOf z).px N p).1, ← zphi_eq hN ((cubicOf z).py N p).1]
  set a := zphi N (encN ((cubicOf z).px N p).1)
  set b := zphi N (encN ((cubicOf z).py N p).1)
  have h1 : ((a : ℤ) - b).toNat = a - b := by omega
  rw [h1]
  have h2 : (N : ℤ) * (2 + ((2 + (a - b) + 2 : ℕ) : ℤ)) = ((N * (6 + (a - b)) : ℕ) : ℤ) := by
    rw [show 2 + (a - b) + 2 = 4 + (a - b) by omega]
    push_cast; ring
  rw [h2]
  omega

/-- For `N ≥ 4`, the potential that the program computes for a node of the network is at most
`6 N`. -/
private theorem zphi_le {G : Cubic} {u : Node} (hN : 4 ≤ N) (hu : G.Valid N u) :
    zphi N (encN u) ≤ 6 * N := by
  cases u with
  | J v j =>
    obtain ⟨-, hj⟩ := hu
    simp only [zphi, encN, ite_true]; omega
  | C v s t =>
    obtain ⟨-, hs, h2, ht⟩ := hu
    unfold last at ht
    simp only [zphi, encN, one_ne_zero, ite_false, ite_true]; omega
  | M e t =>
    obtain ⟨-, ht⟩ := hu
    simp only [zphi, encN, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false]
    omega

private theorem zpF_le (hN : 4 ≤ N) (hv : z.1 ≤ z.2.1.length) (hG : (cubicOf z).Ok) {p : ℕ}
    (hp : p < ((cubicOf z).freeOut N).length) : zpF N z p ≤ 6 * N * N + 12 * N := by
  unfold zpF
  have hp' : p < ((cubicOf z).freeIn N).length := by rw [← length_freeOut hN hG]; exact hp
  have h1 := zphi_le hN (mem_freeOut.mp (px_mem hp)).1
  have h2 := zphi_le hN (mem_freeIn.mp (py_mem hp')).1
  rw [zpx_eq hv, zpy_eq hv]
  simp only [encS]
  set a := zphi N (encN ((cubicOf z).px N p).1)
  set b := zphi N (encN ((cubicOf z).py N p).1)
  have h3 : N * (6 + (a - b)) ≤ N * (6 + 6 * N) := Nat.mul_le_mul_left N (by omega)
  have h4 : N * (6 + 6 * N) = 6 * N * N + 6 * N := by ring
  omega

private theorem zcnodes_eq (hN : 4 ≤ N) (hv : z.1 ≤ z.2.1.length) (hG : (cubicOf z).Ok) :
    zcnodes N z = ((cubicOf z).cnodes N).map encC := by
  unfold zcnodes Cubic.cnodes
  rw [zNodes1_eq hv, zFreeOut_eq hv]
  simp only [List.map_append, List.map_map, List.map_flatMap, List.length_map]
  congr 1
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [List.mem_range] at hp
  have hle := zpF_le hN hv hG hp
  unfold zfill
  have hr : (List.range (6 * N * N + 12 * N)).filter (fun j => decide (j + 1 < zpF N z p)) =
      List.range ((cubicOf z).pF N p - 1) := by
    rw [zpF_eq hN hv] at hle ⊢
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (cubicOf z).pF N p - 1 ≤ 6 * N * N + 12 * N by
      omega)
    rw [hk, List.range_add, List.filter_append, List.filter_eq_self.mpr (fun a ha => by
      have := List.mem_range.mp ha
      simp only [decide_eq_true_eq]; omega), List.filter_eq_nil_iff.mpr (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      simp only [decide_eq_true_eq]; omega), List.append_nil]
  rw [hr]
  rfl

private theorem zcnx_eq (hN : 4 ≤ N) (hv : z.1 ≤ z.2.1.length) (x : CNode) (c : ℕ) :
    zcnx N z (encC x) c = (encC ((cubicOf z).cnx N x c).1, ((cubicOf z).cnx N x c).2) := by
  cases x with
  | real e u =>
    simp only [zcnx, encC, ite_true, zOut_eq]
    cases h : (cubicOf z).rOut N u c with
    | none =>
      simp only [encOut, noOut, ite_true, Cubic.cnx, h, zFreeOut_eq hv]
      rw [show (encN u, c) = encS (u, c) from rfl, idxOf_map_injective encS_injective]
      rfl
    | some r =>
      obtain ⟨w, d, k⟩ := r
      simp only [encOut, one_ne_zero, ite_false, Cubic.cnx, h]
  | fill p j =>
    simp only [zcnx, encC, one_ne_zero, ite_false, Cubic.cnx, zpF_eq hN hv, zpy_eq hv]
    split_ifs <;> rfl

private theorem zport_eq (hN : 4 ≤ N) (hv : z.1 ≤ z.2.1.length) (hG : (cubicOf z).Ok) (q c : ℕ) :
    zport N z q c =
      nxL ((cubicOf z).cnodes N) (.fill 0 0) ((cubicOf z).cnx N) q c := by
  unfold zport nxL
  rw [zcnodes_eq hN hv hG, show ((1, 0, (0, 0, 0, 0)) : CC) = encC (.fill 0 0) from rfl,
    List.getD_map _ _ encC, zcnx_eq hN hv]
  simp only [idxOf_map_injective encC_injective]

private theorem sortPair_eq (a b : ℕ) : sortPair a b = (min a b, max a b) := by
  unfold sortPair
  split_ifs with h
  · rw [min_eq_right h.le, max_eq_left h.le]
  · rw [min_eq_left (Nat.not_lt.mp h), max_eq_right (Nat.not_lt.mp h)]

end Values

/-- Consistent tables have at least as many edges as vertices. -/
private theorem nv_le_ne {G : Cubic} (hG : G.Ok) : G.nv ≤ G.ne := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Finset.range G.nv ×ˢ Finset.range 3)
    (t := Finset.range G.ne ×ˢ Finset.range 2) (fun x => (G.inc x.1 x.2, G.side x.1 x.2)) ?_ ?_
  · simp only [Finset.card_product, Finset.card_range] at h
    omega
  · intro x hx
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx ⊢
    exact ⟨hG.inc_lt _ _ hx.1 hx.2, Cubic.side_lt⟩
  · intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at h
    have h1 := hG.ends_side hx.1 hx.2
    have h2 := hG.ends_side hy.1 hy.2
    have h3 := hG.slotAt_side hx.1 hx.2
    have h4 := hG.slotAt_side hy.1 hy.2
    rw [h.1, h.2] at h1 h3
    exact Prod.ext (h1.symm.trans h2) (h3.symm.trans h4)

/-- The completed network’s port map on positions. For `m ≥ 3` and a well-formed source instance it
is a permutation. -/
private def netPort (m : ℕ) (z : Src) : ℕ → ℕ → ℕ × ℕ :=
  nxL ((cubicOf z).cnodes (m + 1)) (.fill 0 0) ((cubicOf z).cnx (m + 1))

/-- For `m ≥ 3` and a well-formed source instance, the program lists as many switches as the
completed network has, and on positions it computes the port permutation of this network. -/
private theorem zport_spec {m : ℕ} (hm : 3 ≤ m) {z : Src} (hz : ISWF z) :
    (zcnodes (m + 1) z).length = ((cubicOf z).cnodes (m + 1)).length ∧
      ∀ q c, zport (m + 1) z q c = netPort m z q c := by
  have hG := cubicOf_ok hz
  have hv : z.1 ≤ z.2.1.length := nv_le_ne hG
  have hN : 4 ≤ m + 1 := by omega
  exact ⟨by rw [zcnodes_eq hN hv hG, List.length_map], zport_eq hN hv hG⟩

/-- Pairs that the program sorts are listed as in `pairList`. -/
private theorem flatMap_sortPair (n : ℕ) {p : ℕ → ℕ → ℕ × ℕ} {a b : ℕ → ℕ → ℕ}
    (h : ∀ q c, p q c = sortPair (a q c) (b q c)) :
    ((List.range n).flatMap fun q => [p q 0, p q 1]) = pairList n a b := by
  unfold pairList
  refine congrArg (fun f => (List.range n).flatMap f) (funext fun q => ?_)
  rw [h, h, sortPair_eq, sortPair_eq]
  rfl

private theorem flatMap_two {α : Type} (l : List α) :
    (l.flatMap fun _ => [true, true]) = List.replicate (2 * l.length) true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 1 + 1 by
      omega, List.replicate_succ, List.replicate_succ]
    rfl

/-- **The program computes the reduction.** For `m ≥ 3` and a well-formed source instance `z`, the
program `zRed (m + 1)` returns the instance and the bound of `red m`. -/
theorem zRed_eq {m : ℕ} (hm : 3 ≤ m) {z : Src} (hz : ISWF z) : zRed (m + 1) z = red m z := by
  obtain ⟨hlen, hp⟩ := zport_spec hm hz
  unfold zRed red portInstance loopList portList
  rw [List.map_const', flatMap_sortPair (a := oddIdx)
    (b := fun q c => evenIdx (netPort m z q c).1 (netPort m z q c).2) _
    fun q c => by rw [zpair, hp]; rfl, hlen]
  rfl

/-- **The program computes the reduction for linear genomes.** For `m ≥ 3` and a well-formed source
instance `z`, the program `zRedLin (m + 1)` returns the instance and the bound of `redLin m`. -/
theorem zRedLin_eq {m : ℕ} (hm : 3 ≤ m) {z : Src} (hz : ISWF z) :
    zRedLin (m + 1) z = redLin m z := by
  obtain ⟨hlen, hp⟩ := zport_spec hm hz
  unfold zRedLin redLin linInstance linLoopList linPortList
  rw [flatMap_two, flatMap_sortPair (a := linB)
    (b := fun q c => linA (netPort m z q c).1 (netPort m z q c).2) _
    fun q c => by rw [zpairLin, hp]; rfl, hlen]
  rfl

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget
