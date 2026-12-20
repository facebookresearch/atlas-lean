/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedPathCoverDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.Karp.HamPathEmitSpec
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Complexity.NPComplete.GraphColoring.EdgeLoop
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import Mathlib.Data.List.TakeWhile

/-!
# SAT reduces to DIRECTED PATH COVER

This module proves
`MetaMathlibExt.Complexity.NPComplete.DirectedPathCover.satDec_polyManyOneRed_directedPathCover`:
SAT has a polynomial-time many-one reduction to DIRECTED PATH COVER.

The reduction is derived here by composing the library's SAT-to-HAMPATH reduction
`Cslib.Complexity.Karp.reduceHam` with a two-stage bit-string translation:

1. A finite-state scan (`Cslib.Complexity.PolynomialEncoding.StreamScan`) strips the unary
   source and target prefixes `s` and `t` from `Cslib.Complexity.Path.encodeP s t n es`, leaving
   the unary digraph encoding `Cslib.Complexity.Karp.encodeE n es`.
2. A linear-time multi-stack Turing machine converts `encodeE n es` to the canonical binary
   `MetaMathlibExt.BitstringEncoding` of the DIRECTED PATH COVER instance `(n, es, 1)`, using
   `Cslib.Complexity.PolynomialEncoding.UnaryNat`.

For every CNF formula `φ`, the digraph `(hpT m k + 1, hamEdges φ)` built by
`Cslib.Complexity.Karp.toHam` is loopless and duplicate-free, `hpT m 0` has in-degree zero, and
`hpT m k` has out-degree zero; hence every single-path cover is a Hamiltonian path from
`hpT m 0` to `hpT m k` and conversely. Undecodable inputs map via `Cslib.Complexity.Karp.noHam`
to the well-formed no-instance `(2, [], 1)`.

The unary-to-binary edge-list transducer adapts the machine structure of
`CSLibExt.Complexity.NPComplete.GraphColoring.Hardness` and reuses its stack layout,
configurations, and unary parsing lemmas.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedPathCover

section Correctness

open Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Complexity.Karp

private theorem hamEdges_loopless {φ : CNF} {e : ℕ × ℕ} (he : e ∈ hamEdges φ) : e.1 ≠ e.2 := by
  obtain ⟨u, v⟩ := e
  obtain ⟨i, -, hc⟩ := hamEdges_cases he
  have hm := le_hpT φ.length i
  have hsucc := hpT_succ φ.length i
  simp only [hpR] at hc
  rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨l, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨j, hj, ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ <;> omega

private theorem hamEdges_snd_ne_start {φ : CNF} {u v : ℕ} (he : (u, v) ∈ hamEdges φ) :
    v ≠ hpT φ.length 0 := by
  obtain ⟨i, -, hc⟩ := hamEdges_cases he
  have hm := le_hpT φ.length i
  have h0 := hpT_zero φ.length
  have hsucc := hpT_succ φ.length i
  simp only [hpR] at hc
  rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨l, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨j, hj, ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ <;> omega

private theorem hamEdges_fst_ne_end {φ : CNF} {u v : ℕ} (he : (u, v) ∈ hamEdges φ) :
    u ≠ hpT φ.length (hamVars φ).length := by
  obtain ⟨i, hi, hc⟩ := hamEdges_cases he
  have hadd := hpT_add_le (m := φ.length) hi
  have hm := le_hpT φ.length i
  have hsucc := hpT_succ φ.length i
  simp only [hpR] at hc
  rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨l, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨j, hj, ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ <;> omega

private theorem diamondEdges_band {φ : CNF} {i x : ℕ} {e : ℕ × ℕ} (he : e ∈ diamondEdges φ i x) :
    ((hpT φ.length i < e.1 ∧ e.1 < hpT φ.length (i + 1)) ∨
      (hpT φ.length i < e.2 ∧ e.2 < hpT φ.length (i + 1))) ∧
    (e.1 < φ.length ∨ (hpT φ.length i ≤ e.1 ∧ e.1 ≤ hpT φ.length (i + 1))) ∧
    (e.2 < φ.length ∨ (hpT φ.length i ≤ e.2 ∧ e.2 ≤ hpT φ.length (i + 1))) := by
  rw [EmitHam.diamondEdges_eq] at he
  have hsucc := hpT_succ φ.length i
  have hm := le_hpT φ.length i
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, EmitHam.frameE, EmitHam.rowE,
    EmitHam.detE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl | rfl | rfl) | ⟨l, hl, rfl | rfl⟩) | ⟨j, hj, h⟩
  · simp only [hpR]; omega
  · simp only [hpR]; omega
  · simp only [hpR]; omega
  · simp only [hpR]; omega
  · simp only [hpR]; omega
  · simp only [hpR]; omega
  · rcases h with h | h <;> split_ifs at h <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl <;> simp only [hpR] <;> omega

private theorem diamondEdges_nodup {φ : CNF} (hm : 0 < φ.length) (i x : ℕ) :
    (diamondEdges φ i x).Nodup := by
  rw [EmitHam.diamondEdges_eq]
  have hsucc := hpT_succ φ.length i
  have hle := le_hpT φ.length i
  have hframe : (EmitHam.frameE φ.length i).Nodup := by
    simp only [EmitHam.frameE, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, not_or, List.nodup_nil, not_false_eq_true, and_true, hpR]
    omega
  have hrows : ((List.range (3 * φ.length)).flatMap (EmitHam.rowE φ.length i)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun l _ => ?_, ?_⟩
    · simp only [EmitHam.rowE, List.nodup_cons, List.mem_singleton, Prod.mk.injEq, List.nodup_nil,
        List.not_mem_nil, not_false_eq_true, and_true, hpR]
      rintro ⟨_, _⟩
      omega
    · refine List.nodup_range.imp fun {l₁ l₂} hne => List.disjoint_left.mpr fun e h₁ h₂ => ?_
      simp only [EmitHam.rowE, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with h₂ | h₂ <;>
        simp only [Prod.mk.injEq, hpR] at h₂ <;> omega
  have hdets : ((List.range φ.length).flatMap fun j =>
      EmitHam.detE φ.length i x j (φ.getD j [])).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun j hj => ?_, ?_⟩
    · have hj' : j < φ.length := List.mem_range.mp hj
      unfold EmitHam.detE
      split_ifs
      · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq, not_or, List.nodup_nil, not_false_eq_true,
          and_true, hpR]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> (intro h; omega)
      · simp only [List.append_nil, List.nodup_cons, List.mem_singleton, Prod.mk.injEq,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true, hpR]
        rintro ⟨_, _⟩; omega
      · simp only [List.nil_append, List.nodup_cons, List.mem_singleton, Prod.mk.injEq,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true, hpR]
        rintro ⟨_, _⟩; omega
      · simp
    · refine List.nodup_range.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hne =>
        List.disjoint_left.mpr fun e h₁ h₂ => ?_
      have hj₁' : j₁ < φ.length := List.mem_range.mp hj₁
      have hj₂' : j₂ < φ.length := List.mem_range.mp hj₂
      simp only [EmitHam.detE, List.mem_append, List.mem_ite_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at h₁ h₂
      have hmin : ∀ {j}, ((e = (hpR φ.length i (3 * j + 1), j) ∨
            e = (j, hpR φ.length i (3 * j + 2))) ∨
          (e = (hpR φ.length i (3 * j + 2), j) ∨ e = (j, hpR φ.length i (3 * j + 1)))) →
          (e.1 = j ∧ φ.length ≤ e.2) ∨ (e.2 = j ∧ φ.length ≤ e.1) := by
        intro j h
        rcases h with (rfl | rfl) | (rfl | rfl) <;> dsimp only [hpR] <;> omega
      have c₁ : (e.1 = j₁ ∧ φ.length ≤ e.2) ∨ (e.2 = j₁ ∧ φ.length ≤ e.1) := by
        rcases h₁ with ⟨_, h₁⟩ | ⟨_, h₁⟩
        · exact hmin (Or.inl h₁)
        · exact hmin (Or.inr h₁)
      have c₂ : (e.1 = j₂ ∧ φ.length ≤ e.2) ∨ (e.2 = j₂ ∧ φ.length ≤ e.1) := by
        rcases h₂ with ⟨_, h₂⟩ | ⟨_, h₂⟩
        · exact hmin (Or.inl h₂)
        · exact hmin (Or.inr h₂)
      omega
  have hfr : List.Disjoint (EmitHam.frameE φ.length i)
      ((List.range (3 * φ.length)).flatMap (EmitHam.rowE φ.length i)) := by
    refine List.disjoint_left.mpr fun e h₁ h₂ => ?_
    simp only [EmitHam.frameE, List.mem_cons, List.not_mem_nil, or_false] at h₁
    simp only [List.mem_flatMap, List.mem_range, EmitHam.rowE, List.mem_cons, List.not_mem_nil,
      or_false] at h₂
    obtain ⟨l, hl, h₂⟩ := h₂
    rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with h₂ | h₂ <;>
      simp only [Prod.mk.injEq, hpR] at h₂ <;> omega
  have hfrd : List.Disjoint
      (EmitHam.frameE φ.length i ++ (List.range (3 * φ.length)).flatMap (EmitHam.rowE φ.length i))
      ((List.range φ.length).flatMap fun j => EmitHam.detE φ.length i x j (φ.getD j [])) := by
    refine List.disjoint_left.mpr fun e h₁ h₂ => ?_
    have hge : φ.length ≤ e.1 ∧ φ.length ≤ e.2 := by
      simp only [List.mem_append, EmitHam.frameE, List.mem_flatMap, List.mem_range, EmitHam.rowE,
        List.mem_cons, List.not_mem_nil, or_false] at h₁
      rcases h₁ with (rfl | rfl | rfl | rfl) | ⟨l, hl, rfl | rfl⟩ <;> simp only [hpR] <;> omega
    simp only [List.mem_flatMap, List.mem_range, EmitHam.detE, List.mem_append,
      List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h₂
    obtain ⟨j, hj, ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩⟩ := h₂ <;> omega
  exact List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨hframe, hrows, List.disjoint_iff_ne.mp hfr⟩,
      hdets, List.disjoint_iff_ne.mp hfrd⟩

private theorem hamEdges_nodup (φ : CNF) : (hamEdges φ).Nodup := by
  cases φ with
  | nil => simp [hamEdges, hamVars, varsOf]
  | cons C φ' =>
    have hm : 0 < (C :: φ').length := Nat.succ_pos _
    unfold hamEdges
    refine List.nodup_flatMap.mpr ⟨fun i _ => diamondEdges_nodup hm i _, ?_⟩
    refine List.nodup_range.imp fun {i₁ i₂} hne => List.disjoint_left.mpr fun e h₁ h₂ => ?_
    have b₁ := diamondEdges_band h₁
    have b₂ := diamondEdges_band h₂
    have hsep := hpT_sep (m := (C :: φ').length) hne
    have hsucc₁ := hpT_succ (C :: φ').length i₁
    have hsucc₂ := hpT_succ (C :: φ').length i₂
    have hm₁ := le_hpT (C :: φ').length i₁
    have hm₂ := le_hpT (C :: φ').length i₂
    omega

private theorem wellFormed_hamInstance (φ : CNF) :
    WellFormed (hpT φ.length (hamVars φ).length + 1, hamEdges φ, 1) := by
  refine ⟨hamEdges_nodup φ, fun e he => ?_⟩
  have hb := EmitHam.hamEdges_bound φ e he
  exact ⟨by omega, by omega, hamEdges_loopless he⟩

private theorem feasible_hamInstance_iff (φ : CNF) :
    DirectedPathCoverFeasible (hpT φ.length (hamVars φ).length + 1, hamEdges φ, 1) ↔
      ∃ p, IsHamPath (hpT φ.length (hamVars φ).length + 1) (hamEdges φ)
        (hpT φ.length 0) (hpT φ.length (hamVars φ).length) p := by
  set m := φ.length
  set k := (hamVars φ).length
  set n := hpT m k + 1
  set s := hpT m 0
  set t := hpT m k
  set es := hamEdges φ
  constructor
  · rintro ⟨paths, hlen, hpaths, hcov⟩
    obtain ⟨p, hp, -, -⟩ := hcov 0 (by omega)
    have hpaths_eq : paths = [p] := by
      rcases paths with _ | ⟨q, _ | ⟨r, rest⟩⟩
      · simp at hp
      · simp only [List.mem_singleton] at hp; rw [hp]
      · simp at hlen
    subst hpaths_eq
    obtain ⟨hnd, hlt, hadj⟩ := hpaths p (List.mem_singleton.mpr rfl)
    have hall : ∀ v < n, v ∈ p := fun v hv => by
      obtain ⟨q, hq, hvq, -⟩ := hcov v hv
      simp only [List.mem_singleton] at hq
      exact hq ▸ hvq
    have hplen : p.length = n := by
      have hset : p.toFinset = Finset.range n := by
        ext v
        simp only [List.mem_toFinset, Finset.mem_range]
        exact ⟨hlt v, hall v⟩
      rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_range]
    have hstep : ∀ (j : ℕ) (hj : j + 1 < p.length), (p[j], p[j + 1]) ∈ es := by
      intro j hj
      have h := hadj j hj
      rw [List.getD_eq_getElem p 0 (by omega), List.getD_eq_getElem p 0 hj] at h
      exact List.contains_iff_mem.mp h
    have hchain : p.IsChain (Cslib.Complexity.Path.arc n es) := by
      refine List.isChain_iff_getElem.mpr fun j hj => ?_
      exact ⟨hstep j hj, hlt _ (List.getElem_mem _), hlt _ (List.getElem_mem _)⟩
    have hhd : p.head? = some s := by
      have hs_lt : s < n := by
        have := hpT_mono (m := m) (Nat.zero_le k)
        omega
      obtain ⟨i, hi, his⟩ := List.getElem_of_mem (hall s hs_lt)
      cases i with
      | zero => rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, his]
      | succ j =>
        have hmem := hstep j hi
        rw [his] at hmem
        exact absurd rfl (hamEdges_snd_ne_start hmem)
    have hlast : p.getLast? = some t := by
      obtain ⟨i, hi, hit⟩ := List.getElem_of_mem (hall t (by omega))
      by_cases hlt' : i + 1 < p.length
      · have hmem := hstep i hlt'
        rw [hit] at hmem
        exact absurd rfl (hamEdges_fst_ne_end hmem)
      · have hi_eq : p.length - 1 = i := by omega
        rw [List.getLast?_eq_getElem?, hi_eq, List.getElem?_eq_getElem hi, hit]
    exact ⟨p, hnd, hplen, hlt, hhd, hlast, hchain⟩
  · rintro ⟨p, hp⟩
    have ⟨hnd, _, hlt, _, _, hchain⟩ := hp
    refine ⟨[p], by simp, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      rw [hq]
      refine ⟨hnd, hlt, fun j hj => ?_⟩
      have harc := List.isChain_iff_getElem.mp hchain j hj
      rw [List.getD_eq_getElem p 0 (by omega), List.getD_eq_getElem p 0 hj]
      exact List.contains_iff_mem.mpr harc.1
    · intro v hv
      exact ⟨p, List.mem_singleton.mpr rfl, mem_of_isHamPath hp hv,
        fun q hq _ => List.mem_singleton.mp hq⟩

private theorem directedPathCoverDec_hamInstance (φ : CNF) :
    directedPathCoverDec
      (MetaMathlibExt.BitstringEncoding.bitEncode
        ((hpT φ.length (hamVars φ).length + 1, hamEdges φ, 1) : DirectedPathCoverInstance)) =
      hamPathDec (toHam φ) := by
  classical
  rw [Bool.eq_iff_iff, toHam, hamPathDec_encodeP]
  simp only [directedPathCoverDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed_hamInstance, true_and, feasible_hamInstance_iff]

private theorem directedPathCoverDec_noInstance :
    directedPathCoverDec
      (MetaMathlibExt.BitstringEncoding.bitEncode ((2, [], 1) : DirectedPathCoverInstance)) =
      false := by
  classical
  simp only [directedPathCoverDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_false_iff_not, not_and]
  intro _ ⟨paths, hlen, hpaths, hcov⟩
  obtain ⟨p, hp, h0, -⟩ := hcov 0 (by omega)
  obtain ⟨p', hp', h1, -⟩ := hcov 1 (by omega)
  have hpp : p' = p := by
    rcases paths with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp at hp
    · simp only [List.mem_singleton] at hp hp'; rw [hp, hp']
    · simp at hlen
  subst hpp
  obtain ⟨-, -, hadj⟩ := hpaths p' hp
  rcases p' with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at h0
  · simp at h0 h1; omega
  · have h := hadj 0 (by simp)
    simp [DAdj] at h

end Correctness

section DropPrefix

open Cslib.Complexity.PolynomialEncoding.StreamScan

private def dropStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, b => (2, [b])

private def dropTwoUnary : List Bool → List Bool :=
  scan dropStep (fun _ => []) 0

private theorem isPolyTime_dropTwoUnary : Cslib.Complexity.IsPolyTime dropTwoUnary :=
  polyScan dropStep (fun _ => []) 0

private theorem dropStep_copy (r : List Bool) : scan dropStep (fun _ => []) 2 r = r := by
  induction r with
  | nil => rfl
  | cons b r ih => simp [scan, dropStep, ih]

private theorem dropStep_skip1 (t : ℕ) (r : List Bool) :
    scan dropStep (fun _ => []) 1 (List.replicate t true ++ false :: r) = r := by
  induction t with
  | zero => simp [scan, dropStep, dropStep_copy]
  | succ t ih => simp [List.replicate_succ, scan, dropStep, ih]

private theorem dropTwoUnary_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    dropTwoUnary (Cslib.Complexity.Path.encodeP s t n es) =
      Cslib.Complexity.Karp.encodeE n es := by
  unfold dropTwoUnary Cslib.Complexity.Path.encodeP
  induction s with
  | zero => simp [scan, dropStep, dropStep_skip1]
  | succ s ih => simp [List.replicate_succ, scan, dropStep, ih]

end DropPrefix

section Transducer

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open GraphColoring.Transducer (dOne isBitBlock_ones ones length_split pairBits
  pairBits_length_le)
open GraphColoring.EdgeLoop (K Own Γ emb cfg cfg_ext_of_isEmpty cfg_ss_ne Labels IsLoop)

private inductive Site | v | u | n
  deriving DecidableEq

private instance instFintypeSite : Fintype Site where
  elems := ⟨↑[Site.v, .u, .n], by decide⟩
  complete s := by cases s <;> decide

private def Site.stack : Site → Own Empty
  | .v => .vv
  | .u => .uu
  | .n => .cnt

private def Site.val : Site → ℕ → ℕ → ℕ → ℕ
  | .v, _, _, a => a
  | .u, _, a, _ => a
  | .n, a, _, _ => a

private def Site.framed : Site → Bool
  | .v => false
  | .u => true
  | .n => true

private inductive Lab
  | rdN | popN | top | rdU | popU | rdV | popV
  | cp1 (s : Site) | cp2 (s : Site) | un (s : Site) (l : UnaryNat.Lab)
  | fr | clU | clV | f1 | f2 | f3 | f4 | done
  deriving DecidableEq

private def Site.next : Site → Lab
  | .v => .cp1 .u
  | .u => .fr
  | .n => .done

private def unLabel (s : Site) (l : UnaryNat.Lab) : Lab :=
  if l = .done then s.next else .un s l

private def prog : Lab → TM2.Stmt (Γ Empty) Lab Bool
  | .rdN => moveB (.own .inp) (.own .cnt) dOne (fun _ => true) .rdN .popN
  | .popN => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .top) (.goto fun _ => .done)
  | .top => .peek (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdU) (.goto fun _ => .f1)
  | .rdU => moveB (.own .inp) (.own .uu) dOne (fun _ => true) .rdU .popU
  | .popU => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdV) (.goto fun _ => .done)
  | .rdV => moveB (.own .inp) (.own .vv) dOne (fun _ => true) .rdV .popV
  | .popV => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .cp1 .v) (.goto fun _ => .done)
  | .cp1 s => moveB (.own s.stack) (.own .tmp) some id (.cp1 s) (.cp2 s)
  | .cp2 s => splitB (.own .tmp) (.own s.stack) (.ss .A) some id (fun _ => EmitSS.U)
      (.cp2 s) (.un s (.emit .hv))
  | .un s l => mapS emb (unLabel s) (UnaryNat.prog s.framed l)
  | .fr => emitFrame (.ss .O) (.own .acc) some id .fr .clU
  | .clU => moveB (.own .uu) (.own .gb) some id .clU .clV
  | .clV => moveB (.own .vv) (.own .gb) some id .clV .top
  | .f1 => emitR (.ss .O) (Computability.encodeNat 1) .f2
  | .f2 => moveB (.own .acc) (.own .pay) some id .f2 .f3
  | .f3 => emitFrame (.own .pay) (.own .acc) some id .f3 .f4
  | .f4 => moveB (.own .acc) (.ss .O) some id .f4 (.cp1 .n)
  | .done => .halt

private theorem embeds (s : Site) : Embeds emb (unLabel s) (UnaryNat.prog s.framed) prog := by
  intro l
  by_cases h : l = .done
  · subst h
    exact Or.inr rfl
  · left
    simp [unLabel, h, prog]

private def siteVal (s : Site) (c u v : ℕ) : ℕ := s.val c u v

private def siteOut (s : Site) (c u v : ℕ) : List Bool :=
  if s.framed then delimit (Computability.encodeNat (siteVal s c u v))
  else Computability.encodeNat (siteVal s c u v)

private theorem cfg_stack (s : Site) (x : List Bool) (c u v : ℕ) (o acc pay g : List Bool) :
    cfg x c u v o acc pay g (.own s.stack) = List.replicate (s.val c u v) true := by
  cases s <;> rfl

private theorem site_run (s : Site) (x : List Bool) (c u v : ℕ) (o acc g : List Bool) (w : Bool) :
    ∃ w', RunLe prog (720 * siteVal s c u v + 400)
      ⟨some (.cp1 s), w, cfg x c u v o acc [] g⟩
      ⟨some s.next, w', cfg x c u v (siteOut s c u v ++ o) acc [] g⟩ := by
  set n := siteVal s c u v with hn
  have hsrc : s.stack ≠ Own.tmp := by cases s <;> decide
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := prog) (self := Lab.cp1 s)
    (next := .cp2 s) (a := K.own s.stack) (b := .own .tmp) (d := some) (g := id) rfl
    (by simp [hsrc]) (List.replicate n true) (List.replicate n true) [] w
    (cfg x c u v o acc [] g) (by rw [cfg_stack]; simp [hn, siteVal]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := prog) (self := Lab.cp2 s)
    (next := .un s (.emit .hv)) (a := K.own .tmp) (b := .own s.stack) (c := .ss .A) (d := some)
    (gb := id) (gc := fun _ => EmitSS.U) rfl (by simp [Ne.symm hsrc]) (by simp) (by simp)
    id (fun _ => rfl) (List.replicate n true) [] w₁ S₁ rfl (by simpa [cfg] using h1b)
  have hA2 : S₂ (.ss .A) = cnt EmitSS.U n := by
    rw [h2c, h1f _ (by simp) (by simp)]
    simp [cfg, cnt]
  have hss2 : ∀ k, k ≠ EmitSS.K.A → S₂ (.ss k) = cfg x c u v o acc [] g (.ss k) := by
    intro k hk
    rw [h2f _ (by simp) (by simp) (by simpa using hk), h1f _ (by simp) (by simp)]
  have hown2 : ∀ q, S₂ (.own q) = cfg x c u v o acc [] g (.own q) := by
    intro q
    by_cases hq : q = Own.tmp
    · subst hq; rw [h2a]; rfl
    by_cases hq' : q = s.stack
    · subst hq'; rw [h2b, h1a, cfg_stack]; simp [hn, siteVal]
    · rw [h2f _ (by simpa using hq) (by simpa using hq') (by simp),
        h1f _ (by simpa using hq') (by simpa using hq)]
  let Si : ∀ k, List (EmitSS.Γ k) := fun k => S₂ (.ss k)
  have hag : Agree emb Si S₂ := fun k => by change S₂ (.ss k) = (S₂ (.ss k)).map id; simp
  have hstart : unLabel s (.emit .hv) = .un s (.emit .hv) := by simp [unLabel]
  have hdone : unLabel s .done = s.next := by simp [unLabel]
  have finish : ∀ (w₂ : Bool) (U : ∀ k, List (EmitSS.Γ k)) (B : ℕ),
      RunLe (UnaryNat.prog s.framed) B ⟨some (.emit .hv), false, Si⟩ ⟨some .done, w₂, U⟩ →
      U .O = siteOut s c u v ++ o → (∀ k, k ≠ EmitSS.K.O → U k = []) →
      B ≤ 710 * n + 306 →
      ∃ w', RunLe prog (720 * n + 400)
        ⟨some (.cp1 s), w, cfg x c u v o acc [] g⟩
        ⟨some s.next, w', cfg x c u v (siteOut s c u v ++ o) acc [] g⟩ := by
    intro w₂ U B hr hUO hU hB
    obtain ⟨T, hT, hTa, hTf⟩ := runLe_embed (unLabel s) (embeds s) hr hag
    rw [hstart, hdone] at hT
    have hTss : ∀ k, T (.ss k) = U k := fun k => by
      have := hTa k; change T (.ss k) = (U k).map id at this; simpa using this
    have hTeq : T = cfg x c u v (siteOut s c u v ++ o) acc [] g := by
      apply cfg_ext_of_isEmpty
      · intro k hk; rw [hTss, hU k hk]
      · rw [hTss, hUO]
      all_goals first | (rw [hTf _ (fun k => by simp [emb])]; exact hown2 _)
    subst hTeq
    refine ⟨w₂, (((r₁.trans r₂).le le_rfl).trans hT).mono ?_⟩
    simp only [List.length_replicate]
    omega
  cases hf : s.framed
  · obtain ⟨w₂, U, hr, hUO, hUA, hUH, hUT, hUX, hUf⟩ := UnaryNat.run_raw n o false Si hA2
      ((hss2 .H (by decide)).trans rfl) ((hss2 .T (by decide)).trans rfl)
      ((hss2 .O (by decide)).trans rfl) ((hss2 .X (by decide)).trans rfl)
    rw [hf] at finish
    refine finish w₂ U _ hr (by simp [hUO, siteOut, hf, hn]) (fun k hk => ?_) le_rfl
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    by_cases hkX : k = .X; · subst hkX; exact hUX
    rw [hUf k hkA hkH hkT hk hkX]
    exact (hss2 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)
  · obtain ⟨U, hr, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed n o false Si hA2
      ((hss2 .H (by decide)).trans rfl) ((hss2 .T (by decide)).trans rfl)
      ((hss2 .O (by decide)).trans rfl)
    rw [hf] at finish
    refine finish false U _ hr (by simp [hUO, siteOut, hf, hn]) (fun k hk => ?_) (by omega)
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    rw [hUf k hkA hkH hkT hk]
    exact (hss2 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)

private theorem pair_run (x : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', RunLe prog (725 * u + 725 * v + 810)
      ⟨some (.cp1 .v), w, cfg x c u v [] acc [] g⟩
      ⟨some .clU, w', cfg x c u v [] ((pairBits u v).reverse ++ acc) [] g⟩ := by
  obtain ⟨w₁, r₁⟩ := site_run .v x c u v [] acc g w
  obtain ⟨w₂, r₂⟩ := site_run .u x c u v (Computability.encodeNat v) acc g w₁
  set P := delimit (Computability.encodeNat u) ++ Computability.encodeNat v
  obtain ⟨S, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := prog) (self := Lab.fr) (next := Lab.clU)
    (a := K.ss .O) (b := .own .acc) (d := some) (g := id) rfl (by simp) id (fun _ => rfl) P []
    w₂ (cfg x c u v P acc [] g) rfl (by simp [cfg, P])
  have hS : S = cfg x c u v [] ((pairBits u v).reverse ++ acc) [] g := by
    apply cfg_ext_of_isEmpty
    · intro k hk
      rw [h3f _ (by simpa using hk) (by simp)]
      exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · exact h3a
    all_goals first
      | (rw [h3f _ (by simp) (by simp)]; rfl)
      | (rw [h3b]; simp [cfg, pairBits, P])
  subst hS
  have hr₁ : RunLe prog (720 * v + 400) ⟨some (.cp1 .v), w, cfg x c u v [] acc [] g⟩
      ⟨some (.cp1 .u), w₁, cfg x c u v (Computability.encodeNat v) acc [] g⟩ := by
    simpa [Site.next, siteOut, siteVal, Site.val, Site.framed] using r₁
  have hr₂ : RunLe prog (720 * u + 400)
      ⟨some (.cp1 .u), w₁, cfg x c u v (Computability.encodeNat v) acc [] g⟩
      ⟨some .fr, w₂, cfg x c u v P acc [] g⟩ := by
    simpa [Site.next, siteOut, siteVal, Site.val, Site.framed, P] using r₂
  refine ⟨false, ((hr₁.trans hr₂).trans (r₃.le le_rfl)).mono ?_⟩
  have hu := EmitSS.encodeNat_length_le u
  have hv := EmitSS.encodeNat_length_le v
  simp only [P, List.length_append, length_delimit]
  omega

private noncomputable instance instFintypeLab : Fintype Lab := Fintype.ofList
  ([.rdN, .popN, .top, .rdU, .popU, .rdV, .popV, .fr, .clU, .clV, .f1, .f2, .f3, .f4, .done] ++
    ([Site.v, .u, .n]).map .cp1 ++ ([Site.v, .u, .n]).map .cp2 ++
    (([Site.v, .u, .n]).flatMap fun s => (Finset.univ : Finset UnaryNat.Lab).toList.map (.un s)))
  (by intro l; cases l with | cp1 s | cp2 s | un s _ => cases s <;> simp | _ => simp)


private def labels : Labels Lab where
  rdN := .rdN
  popN := .popN
  top := .top
  rdU := .rdU
  popU := .popU
  rdV := .rdV
  popV := .popV
  gadget := .cp1 .v
  f1 := .f1
  f2 := .f2
  f3 := .f3
  f4 := .f4
  count := .cp1 .n
  done := .done

private theorem isLoop : IsLoop prog labels 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each edge `(u, v)` contributes its binary pair; the vertex count is unchanged. -/
private def step (c u v : ℕ) : ℕ × List Bool := (c, pairBits u v)

/-- The vertex count is written framed. -/
private def count (c : ℕ) : List Bool := delimit (Computability.encodeNat c)

private theorem gadget_run (r : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' g', RunLe prog (726 * u + 726 * v + 812)
      ⟨some (.cp1 .v), w, cfg r c u v [] acc [] g⟩
      ⟨some .top, w', cfg r (step c u v).1 0 0 [] ((step c u v).2.reverse ++ acc) [] g'⟩ := by
  obtain ⟨w₁, r₁⟩ := pair_run r c u v acc g w
  obtain ⟨w₂, r₂⟩ := GraphColoring.EdgeLoop.clean_run (M := prog) (clU := .clU) (clV := .clV)
    (next := .top) rfl rfl r c u v ((pairBits u v).reverse ++ acc) g w₁
  exact ⟨w₂, _, (r₁.trans (r₂.le le_rfl)).mono (by omega)⟩

private theorem count_run (c : ℕ) (o g : List Bool) (w : Bool) :
    ∃ w' T, RunLe prog (720 * c + 400) ⟨some (.cp1 .n), w, cfg [] c 0 0 o [] [] g⟩
      ⟨some .done, w', T⟩ ∧ T (.ss .O) = count c ++ o := by
  obtain ⟨w', r⟩ := site_run .n [] c 0 0 o [] g w
  refine ⟨w', cfg [] c 0 0 (siteOut .n c 0 0 ++ o) [] [] g, ?_, ?_⟩
  · simpa [Site.next, siteVal, Site.val] using r
  · simp [cfg, siteOut, siteVal, Site.val, Site.framed, count]

/-- The step bound of the edge loop. -/
private def bnd (c n A : ℕ) : ℕ := 1000 * n + 720 * c + 4 * A + 500

private theorem bnd_step (c u v n A : ℕ) : u + v + 5 + (726 * u + 726 * v + 812) +
    bnd (step c u v).1 n ((step c u v).2.length + A) ≤ bnd c (n + u + v + 2) A := by
  have hp := pairBits_length_le u v
  simp only [bnd, step]
  omega

/-- The transducer's function on all bit strings. -/
private def convF : List Bool → List Bool := GraphColoring.EdgeLoop.convF step count 1

private theorem isPolyTime_convF : ComplexityTheory.IsPolyTime convF :=
  GraphColoring.EdgeLoop.isPolyTime_convF isLoop (fun _ u v => 726 * u + 726 * v + 812)
    (fun c => 720 * c + 400) bnd gadget_run count_run (fun c n A => by simp only [bnd]; omega)
    (fun c A => by simp only [bnd]; omega) bnd_step (fun c n n' A h => by simp only [bnd]; omega)
    (Polynomial.C 2000 * (Polynomial.X + 1)) fun x => by
      have : ones x ≤ x.length := by rw [length_split x]; omega
      simp only [bnd, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      omega

private theorem allSteps_step :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), GraphColoring.EdgeLoop.allSteps step c es = (c, bitEncode es)
  | [], c => rfl
  | (u, v) :: es, c => by
    simp only [GraphColoring.EdgeLoop.allSteps, allSteps_step es, step,
      DenseSAT.Converter.bitEncode_cons]
    rfl

private theorem convF_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    convF (encodeE n es) = bitEncode ((n, es, 1) : DirectedPathCoverInstance) := by
  rw [convF, GraphColoring.EdgeLoop.convF_encodeE, allSteps_step]
  rw [show bitEncode ((n, es, 1) : DirectedPathCoverInstance) =
    delimit (bitEncode n) ++ (delimit (bitEncode es) ++ bitEncode (1 : ℕ)) from rfl]
  simp only [count, BinaryNatEncoding.bitEncode_nat, List.append_assoc]

end Transducer

/-- **SAT reduces to DIRECTED PATH COVER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), PATH COVER (the `K = 1` slice is Hamiltonian path). -/
public theorem satDec_polyManyOneRed_directedPathCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedPathCoverDec := by
  refine ⟨(convF ∘ dropTwoUnary) ∘ Cslib.Complexity.Karp.reduceHam,
    Cslib.Complexity.Karp.isPolyTime_reduceHam.comp
      (isPolyTime_dropTwoUnary.comp isPolyTime_convF), fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_hamPathDec_reduceHam, Function.comp_apply,
    Function.comp_apply]
  unfold Cslib.Complexity.Karp.reduceHam
  cases Cslib.CookLevin.decodeCNF x with
  | some φ =>
    dsimp only
    rw [← directedPathCoverDec_hamInstance φ, Cslib.Complexity.Karp.toHam,
      dropTwoUnary_encodeP, convF_encodeE]
  | none =>
    dsimp only
    rw [Cslib.Complexity.Karp.hamPathDec_noHam, Cslib.Complexity.Karp.noHam,
      dropTwoUnary_encodeP, convF_encodeE, directedPathCoverDec_noInstance]

end MetaMathlibExt.Complexity.NPComplete.DirectedPathCover
