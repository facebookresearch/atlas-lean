/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Pipeline
public import CSLibExt.Computability.Complexity.PolyTimeLib
public import CSLibExt.Computability.Complexity.PolyTimeExtra
public import CSLibExt.Complexity.Hastad.Polytime.Encoded
public import CSLibExt.Complexity.PCPTheorem.PolyTimeSteps

/-!
# Håstad's reduction runs in polynomial time

For fixed parameters, the map from a bitstring to Håstad's MAX-3SAT instance is polynomial-time
computable, and so are encoding the instance as a bitstring and counting the clauses an
assignment satisfies.

The instance is computed from Dinur's encoded constraint system (`dinurFinalCSPEnc`) through the
edge lists of `CSLibExt.Complexity.Hastad.Polytime.Edges`: for fixed parameters the labels sets of
the game are fixed finite sets, so the local equations of an edge are a lookup in a fixed finite
table (`isPolyTime_ite_mem`), whatever the body of `localTests`. The number of variables is
written in unary from the number of constraints, using that Dinur's system has at most as many
variables as constraints.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, §5-6 (the reduction has polynomial size for fixed parameters).
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
open MetaMathlibExt MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolyTimeCore
  Cslib.Complexity.PolyTimeLib Cslib.Complexity.PCPTheorem

/-! ### Polynomial time of the edge-list constructions -/

private theorem isPolyTime_tableProd :
    IsPolyTime (fun z : ℕ × List ℕ × List ℕ => tableProd z.1 z.2.1 z.2.2) := by
  have hg : IsPolyTime (fun w : (ℕ × ℕ) × ℕ => w.2 + w.1.1 * w.1.2) :=
    (isPolyTime_pair isPolyTime_snd ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
      (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_natMul)).comp isPolyTime_natAdd
  have hf : IsPolyTime (fun w : (ℕ × List ℕ) × ℕ => w.1.2.map fun b' => b' + w.1.1 * w.2) :=
    isPolyTime_of_eq ((isPolyTime_pair (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
      isPolyTime_snd) (isPolyTime_fst.comp isPolyTime_snd)).comp (isPolyTime_mapWithEnv hg))
      fun _ => rfl
  exact isPolyTime_of_eq ((isPolyTime_pair (isPolyTime_pair isPolyTime_fst
    (isPolyTime_snd.comp isPolyTime_snd)) (isPolyTime_snd.comp isPolyTime_fst)).comp
      (isPolyTime_flatMapWithEnv hf)) fun _ => rfl

private theorem isPolyTime_edgesProd :
    IsPolyTime (fun z : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ × List ℕ) =>
      edgesProd z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) := by
  have hg : IsPolyTime (fun w : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × List ℕ)) × (ℕ × ℕ × List ℕ) =>
      ((w.2.1 + w.1.1.1 * w.1.2.1, w.2.2.1 + w.1.1.2.1 * w.1.2.2.1,
        tableProd w.1.1.2.2 w.1.2.2.2 w.2.2.2) : ℕ × ℕ × List ℕ)) :=
    isPolyTime_pair
      ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst)
        ((isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst)
          ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst)).comp
            isPolyTime_natMul)).comp isPolyTime_natAdd)
      (isPolyTime_pair
        ((isPolyTime_pair ((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_fst)
          ((isPolyTime_pair (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd).comp
              isPolyTime_fst)
            (((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd).comp
              isPolyTime_fst)).comp isPolyTime_natMul)).comp isPolyTime_natAdd)
        ((isPolyTime_pair (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd).comp
            isPolyTime_snd)
          (isPolyTime_pair (((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd).comp
              isPolyTime_snd)
            ((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_snd))).comp
          isPolyTime_tableProd))
  have hf : IsPolyTime (fun w : ((ℕ × ℕ × ℕ) × List (ℕ × ℕ × List ℕ)) × (ℕ × ℕ × List ℕ) =>
      w.1.2.map fun f => ((f.1 + w.1.1.1 * w.2.1, f.2.1 + w.1.1.2.1 * w.2.2.1,
        tableProd w.1.1.2.2 w.2.2.2 f.2.2) : ℕ × ℕ × List ℕ)) :=
    isPolyTime_of_eq ((isPolyTime_pair (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
      isPolyTime_snd) (isPolyTime_fst.comp isPolyTime_snd)).comp (isPolyTime_mapWithEnv hg))
      fun _ => rfl
  exact isPolyTime_of_eq ((isPolyTime_pair (isPolyTime_pair isPolyTime_fst
    (isPolyTime_snd.comp isPolyTime_snd)) (isPolyTime_snd.comp isPolyTime_fst)).comp
      (isPolyTime_flatMapWithEnv hf)) fun _ => rfl

private theorem isPolyTime_edgesPow (LB k : ℕ) :
    IsPolyTime (fun z : (ℕ × ℕ) × List (ℕ × ℕ × List ℕ) => edgesPow z.1.1 z.1.2 LB z.2 k) := by
  induction k with
  | zero => exact isPolyTime_of_eq (isPolyTime_const [(0, 0, [0])]) fun _ => rfl
  | succ k ih =>
    exact isPolyTime_of_eq ((isPolyTime_pair
      (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp (isPolyTime_natPowConst k))
        (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_snd).comp (isPolyTime_natPowConst k))
          (isPolyTime_const (LB ^ k))))
      (isPolyTime_pair isPolyTime_snd ih)).comp isPolyTime_edgesProd) fun _ => rfl

private theorem isPolyTime_tblInfo : IsPolyTime tblInfo := by
  have h := isPolyTime_ite_mem ((List.range 257).flatMap allBitstrings) tblInfo (false, [], [])
  refine isPolyTime_of_eq (((isPolyTime_pair (isPolyTime_const 256) isPolyTime_id).comp
    isPolyTime_take).comp h) fun tbl => ?_
  have hmem : tbl.take 256 ∈ (List.range 257).flatMap allBitstrings :=
    List.mem_flatMap.2 ⟨(tbl.take 256).length,
      List.mem_range.2 (by rw [List.length_take]; omega), mem_allBitstrings.2 rfl⟩
  simp only [Function.comp_apply, id_eq, hmem, ↓reduceIte, tblInfo_take]

private theorem isPolyTime_cspEdges :
    IsPolyTime (fun C : CSP16Enc => C.2.zipIdx.flatMap cspEdgeEnc) := by
  have hT : IsPolyTime (fun ei : Edge16Enc × ℕ => tblInfo ei.1.2) :=
    (isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_tblInfo
  have he : IsPolyTime cspEdgeEnc :=
    isPolyTime_of_eq (isPolyTime_cons_of
      (isPolyTime_pair isPolyTime_snd (isPolyTime_pair
        ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst)
        (hT.comp (isPolyTime_snd.comp isPolyTime_fst))))
      (isPolyTime_cons_of
        (isPolyTime_pair isPolyTime_snd (isPolyTime_pair
          (isPolyTime_ite (hT.comp isPolyTime_fst)
            ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd)
            ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst))
          (hT.comp (isPolyTime_snd.comp isPolyTime_snd))))
        (isPolyTime_const []))) fun _ => rfl
  exact (isPolyTime_snd.comp isPolyTime_zipIdx).comp (isPolyTime_flatMap he)

private theorem isPolyTime_testsOfTable (p q LA LB : ℕ) :
    IsPolyTime (testsOfTable p q LA LB) := by
  set S : List (List ℕ) :=
    (Finset.univ : Finset (Fin LA → Fin LB)).toList.map projTable with hS
  refine isPolyTime_of_eq (isPolyTime_ite_mem S (testsOfTable p q LA LB) []) fun t => ?_
  by_cases ht : t ∈ S
  · simp only [ht, ↓reduceIte]
  · simp only [ht, ↓reduceIte]
    unfold testsOfTable
    split
    · next h =>
      exact absurd (List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _),
        h.choose_spec⟩) ht
    · rfl

private theorem isPolyTime_sysEnc {T : List ℕ → List (ℕ × ℕ × ℕ × Bool)} (hT : IsPolyTime T) :
    IsPolyTime (fun z : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × List ℕ) =>
      sysEnc T z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have hadd : ∀ {γ : Type} [BitstringEncoding γ] {f g : γ → ℕ}, IsPolyTime f → IsPolyTime g →
      IsPolyTime (fun w => f w + g w) := fun hf hg =>
    (isPolyTime_pair hf hg).comp isPolyTime_natAdd
  have hmul : ∀ {γ : Type} [BitstringEncoding γ] {f g : γ → ℕ}, IsPolyTime f → IsPolyTime g →
      IsPolyTime (fun w => f w * g w) := fun hf hg =>
    (isPolyTime_pair hf hg).comp isPolyTime_natMul
  have hg : IsPolyTime (fun w : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × List ℕ)) × (ℕ × ℕ × ℕ × Bool) =>
      ((w.1.1.1 + w.1.2.2.1 * w.1.1.2.2 + w.2.1, w.1.2.1 * w.1.1.2.1 + w.2.2.1,
        w.1.2.1 * w.1.1.2.1 + w.2.2.2.1, w.2.2.2.2) : ℕ × ℕ × ℕ × Bool)) :=
    isPolyTime_pair
      (hadd (hadd ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst)
        (hmul (((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd).comp isPolyTime_fst)
          (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_snd)))
        (isPolyTime_snd.comp isPolyTime_fst))
      (isPolyTime_pair
        (hadd (hmul ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst)
            (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_fst))
          ((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_fst))
        (isPolyTime_pair
          (hadd (hmul ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst)
              (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_fst))
            (((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_snd).comp isPolyTime_fst))
          (((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_snd).comp isPolyTime_snd)))
  have hf : IsPolyTime (fun w : (ℕ × ℕ × ℕ) × (ℕ × ℕ × List ℕ) =>
      (T w.2.2.2).map fun t => ((w.1.1 + w.2.2.1 * w.1.2.2 + t.1, w.2.1 * w.1.2.1 + t.2.1,
        w.2.1 * w.1.2.1 + t.2.2.1, t.2.2.2) : ℕ × ℕ × ℕ × Bool)) :=
    isPolyTime_of_eq ((isPolyTime_pair isPolyTime_id
      (((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_snd).comp hT)).comp
        (isPolyTime_mapWithEnv hg)) fun _ => rfl
  exact isPolyTime_of_eq (isPolyTime_flatMapWithEnv hf) fun _ => rfl

private theorem isPolyTime_gadgetEnc : IsPolyTime gadgetEnc := by
  have x1 : IsPolyTime (fun c : ℕ × ℕ × ℕ × Bool => c.1) := isPolyTime_fst
  have x2 : IsPolyTime (fun c : ℕ × ℕ × ℕ × Bool => c.2.1) := isPolyTime_snd.comp isPolyTime_fst
  have x3 : IsPolyTime (fun c : ℕ × ℕ × ℕ × Bool => c.2.2.1) :=
    (isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_fst
  have b : IsPolyTime (fun c : ℕ × ℕ × ℕ × Bool => c.2.2.2) :=
    (isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_snd
  have nb : IsPolyTime (fun c : ℕ × ℕ × ℕ × Bool => !c.2.2.2) := b.comp isPolyTime_not
  have hT : IsPolyTime (fun _ : ℕ × ℕ × ℕ × Bool => true) := isPolyTime_const true
  have hF : IsPolyTime (fun _ : ℕ × ℕ × ℕ × Bool => false) := isPolyTime_const false
  have cl : ∀ {f₁ f₂ f₃ : ℕ × ℕ × ℕ × Bool → ℕ × Bool}, IsPolyTime f₁ → IsPolyTime f₂ →
      IsPolyTime f₃ → IsPolyTime (fun c => [f₁ c, f₂ c, f₃ c]) := fun h₁ h₂ h₃ =>
    isPolyTime_cons_of h₁ (isPolyTime_cons_of h₂ (isPolyTime_cons_of h₃ (isPolyTime_const [])))
  exact isPolyTime_of_eq
    (isPolyTime_cons_of (cl (isPolyTime_pair x1 hT) (isPolyTime_pair x2 hT) (isPolyTime_pair x3 b))
      (isPolyTime_cons_of (cl (isPolyTime_pair x1 hT) (isPolyTime_pair x2 hF)
          (isPolyTime_pair x3 nb))
        (isPolyTime_cons_of (cl (isPolyTime_pair x1 hF) (isPolyTime_pair x2 hT)
            (isPolyTime_pair x3 nb))
          (isPolyTime_cons_of (cl (isPolyTime_pair x1 hF) (isPolyTime_pair x2 hF)
              (isPolyTime_pair x3 b))
            (isPolyTime_const [])))))
    fun _ => rfl

/-! ### The number of variables in unary -/

/-- **Unary powers.** `unaryPow L 0 = [true]` and `unaryPow L (k + 1)` is the concatenation of
`|L|` copies of `unaryPow L k`; it consists of `|L| ^ k` entries `true` when `L` does
(`unaryPow_replicate`). -/
def unaryPow (L : List Bool) : ℕ → List Bool
  | 0 => [true]
  | k + 1 => L.flatMap fun _ => unaryPow L k

private theorem unaryPow_replicate (n k : ℕ) :
    unaryPow (List.replicate n true) k = List.replicate (n ^ k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [unaryPow, ih, List.flatMap_replicate, List.flatten_replicate_replicate, Nat.pow_succ']

private theorem isPolyTime_unaryPow (k : ℕ) : IsPolyTime (fun L : List Bool => unaryPow L k) := by
  induction k with
  | zero => exact isPolyTime_const [true]
  | succ k ih =>
    exact isPolyTime_of_eq ((isPolyTime_pair ih isPolyTime_id).comp
      (isPolyTime_flatMapWithEnv (f := fun p : List Bool × Bool => p.1) isPolyTime_fst))
      fun _ => rfl

/-- **Number of variables in unary.** For an encoded constraint system `C = (n, es)`, the list
`unaryPow L k` repeated `bB` times entrywise, followed by `unaryPow (L.take n) k` repeated `bA`
times entrywise, where `L` has one entry `true` per constraint. When `n ≤ |es|` it consists of
`|es| ^ k * bB + n ^ k * bA` entries `true` (`unaryEnc_eq`). -/
def unaryEnc (k bB bA : ℕ) (C : CSP16Enc) : List Bool :=
  (unaryPow (C.2.map fun _ => true) k).flatMap (fun _ => List.replicate bB true) ++
    (unaryPow ((C.2.map fun _ => true).take C.1) k).flatMap (fun _ => List.replicate bA true)

private theorem unaryEnc_eq (k bB bA : ℕ) (C : CSP16Enc) (h : C.1 ≤ C.2.length) :
    unaryEnc k bB bA C = List.replicate (C.2.length ^ k * bB + C.1 ^ k * bA) true := by
  rw [unaryEnc, List.map_const', List.take_replicate, Nat.min_eq_left h, unaryPow_replicate,
    unaryPow_replicate, List.flatMap_replicate, List.flatMap_replicate,
    List.flatten_replicate_replicate, List.flatten_replicate_replicate,
    List.replicate_append_replicate]

private theorem isPolyTime_unaryEnc (k bB bA : ℕ) : IsPolyTime (unaryEnc k bB bA) := by
  have hrep : ∀ b : ℕ, IsPolyTime (fun L : List Bool => L.flatMap fun _ => List.replicate b true) :=
    fun b => isPolyTime_flatMap (isPolyTime_const _)
  have hL : IsPolyTime (fun C : CSP16Enc => C.2.map fun _ => true) :=
    isPolyTime_snd.comp (isPolyTime_map (isPolyTime_const true))
  have hL' : IsPolyTime (fun C : CSP16Enc => (C.2.map fun _ => true).take C.1) :=
    (isPolyTime_pair isPolyTime_fst hL).comp isPolyTime_take
  exact isPolyTime_of_eq ((isPolyTime_pair ((hL.comp (isPolyTime_unaryPow k)).comp (hrep bB))
    ((hL'.comp (isPolyTime_unaryPow k)).comp (hrep bA))).comp isPolyTime_append) fun _ => rfl

/-! ### Håstad's instance from an encoded constraint system -/

/-- **Håstad's instance from an encoded constraint system.** For parameters `P` and an encoded
constraint system `C = (n, es)`, with `LA = (16 * 16) ^ k * M`, `LB = 16 ^ k * 1`,
`bB = 2 ^ (LA - 1)` and `bA = 2 ^ (LB - 1)`: the pair of `unaryEnc k bB bA C` and the four-clause
gadgets of `sysEnc (testsOfTable p q LA LB) (|es| ^ k * 1 * bB) bB bA E`, where `E` is the edge list
of the `k`-th power of the constraint–variable game of `C` times the padding game. -/
noncomputable def hastadInstanceEnc (P : Params) (C : CSP16Enc) :
    List Bool × Cslib.Logic.LegacyPL.CNF :=
  (unaryEnc P.k (2 ^ ((16 * 16) ^ P.k * P.M - 1)) (2 ^ (16 ^ P.k * 1 - 1)) C,
    (sysEnc (testsOfTable P.p P.q ((16 * 16) ^ P.k * P.M) (16 ^ P.k * 1))
      (C.2.length ^ P.k * 1 * 2 ^ ((16 * 16) ^ P.k * P.M - 1))
      (2 ^ ((16 * 16) ^ P.k * P.M - 1)) (2 ^ (16 ^ P.k * 1 - 1))
      (edgesProd 1 1 1 (edgesPow C.2.length C.1 16 (C.2.zipIdx.flatMap cspEdgeEnc) P.k)
        [(0, 0, List.replicate P.M 0)])).flatMap gadgetEnc)

private theorem isPolyTime_hastadInstanceEnc (P : Params) : IsPolyTime (hastadInstanceEnc P) := by
  have hlen : IsPolyTime (fun C : CSP16Enc => C.2.length) := isPolyTime_snd.comp isPolyTime_length
  have hpow : IsPolyTime (fun C : CSP16Enc =>
      edgesPow C.2.length C.1 16 (C.2.zipIdx.flatMap cspEdgeEnc) P.k) :=
    (isPolyTime_pair (isPolyTime_pair hlen isPolyTime_fst) isPolyTime_cspEdges).comp
      (isPolyTime_edgesPow 16 P.k)
  have hprod : IsPolyTime (fun C : CSP16Enc =>
      edgesProd 1 1 1 (edgesPow C.2.length C.1 16 (C.2.zipIdx.flatMap cspEdgeEnc) P.k)
        [(0, 0, List.replicate P.M 0)]) :=
    (isPolyTime_pair (isPolyTime_const (1, 1, 1))
      (isPolyTime_pair hpow (isPolyTime_const _))).comp isPolyTime_edgesProd
  have hoff : IsPolyTime (fun C : CSP16Enc =>
      C.2.length ^ P.k * 1 * 2 ^ ((16 * 16) ^ P.k * P.M - 1)) :=
    (isPolyTime_pair ((isPolyTime_pair (hlen.comp (isPolyTime_natPowConst P.k))
      (isPolyTime_const 1)).comp isPolyTime_natMul) (isPolyTime_const _)).comp isPolyTime_natMul
  have hsys := (isPolyTime_pair (isPolyTime_pair hoff
    (isPolyTime_pair (isPolyTime_const (2 ^ ((16 * 16) ^ P.k * P.M - 1)))
      (isPolyTime_const (2 ^ (16 ^ P.k * 1 - 1))))) hprod).comp
    (isPolyTime_sysEnc (isPolyTime_testsOfTable P.p P.q ((16 * 16) ^ P.k * P.M) (16 ^ P.k * 1)))
  exact isPolyTime_of_eq (isPolyTime_pair (isPolyTime_unaryEnc _ _ _)
    (hsys.comp (isPolyTime_flatMap isPolyTime_gadgetEnc))) fun _ => rfl

/-- Dinur's final constraint system has at most as many variables as constraints. -/
private theorem dinurFinalCSP_numVars_le (t : ℕ) (x : List Bool) :
    (dinurFinalCSP t x).numVars ≤ (dinurFinalCSP t x).edges.length := by
  unfold dinurFinalCSP
  exact (dinurIter_invariants t _ (col3ToCSP x) (col3ToCSP_wellFormed x)
    (col3ToCSP_edges_pos x)).2.2.2 (by omega)

private theorem hastadInstance_eq (P : Params) (x : List Bool) :
    hastadInstance P x = hastadInstanceEnc P (dinurFinalCSPEnc P.t x) := by
  set C := dinurFinalCSPEnc P.t x with hC
  have hdec : dinurFinalCSP P.t x = decodeCSP16 C := (decodeCSP16_dinurFinalCSPEnc _ _).symm
  have hle : C.1 ≤ C.2.length := by
    have h := dinurFinalCSP_numVars_le P.t x
    rw [hdec] at h
    simpa [decodeCSP16] using h
  unfold hastadInstance hastadGame
  rw [hdec]
  set H := cspGame (decodeCSP16 C) with hH
  have hnU : H.nU = C.2.length := by simp [hH, cspGame, decodeCSP16]
  set G := (H.pow P.k).prod (IGame.padGame P.M) with hG
  have hGLA : G.LA = (16 * 16) ^ P.k * P.M := by
    change (H.pow P.k).LA * P.M = _
    rw [IGame.pow_LA]
    rfl
  have hGLB : G.LB = 16 ^ P.k * 1 := by
    change (H.pow P.k).LB * 1 = _
    rw [IGame.pow_LB]
    rfl
  have hGnU : G.nU = C.2.length ^ P.k * 1 := by
    change (H.pow P.k).nU * 1 = _
    rw [IGame.pow_nU, hnU]
  have hGnV : G.nV = C.1 ^ P.k * 1 := by
    change (H.pow P.k).nV * 1 = _
    rw [IGame.pow_nV]
    rfl
  have hedges : G.encEdges = edgesProd 1 1 1
      (edgesPow C.2.length C.1 16 (C.2.zipIdx.flatMap cspEdgeEnc) P.k)
      [(0, 0, List.replicate P.M 0)] := by
    rw [hG, IGame.encEdges_prod, IGame.encEdges_pow, IGame.encEdges_padGame, hH,
      encEdges_cspGame, ← hH, hnU]
    rfl
  rw [hastadSys_eq_map_sysEnc P.p P.q G
    (testsOfTable P.p P.q ((16 * 16) ^ P.k * P.M) (16 ^ P.k * 1))
    (fun π => testsOfTable_projTable hGLA hGLB π), xorSysCNF_map_toXor, hedges]
  simp only [hastadInstanceEnc, numVars, blkB, blkA, hGLA, hGLB, hGnU, hGnV]
  rw [unaryEnc_eq _ _ _ _ hle, Nat.mul_one, Nat.mul_one]

/-- **Håstad's instance is polynomial-time computable.** For fixed parameters `P`, the map
`x ↦ hastadInstance P x` is polynomial-time computable. -/
theorem isPolyTime_hastadInstance (P : Params) : IsPolyTime (hastadInstance P) :=
  isPolyTime_of_eq ((isPolyTime_dinurFinalCSPEnc P.t).comp (isPolyTime_hastadInstanceEnc P))
    fun x => (hastadInstance_eq P x).symm

/-- **Encoding an instance as a bitstring is polynomial-time computable.** -/
theorem isPolyTime_bitEncode_instance :
    IsPolyTime (fun I : List Bool × Cslib.Logic.LegacyPL.CNF =>
      (MetaMathlibExt.BitstringEncoding.bitEncode I : List Bool)) :=
  isPolyTime_bitEncode_prod (isPolyTime_bitEncode_list isPolyTime_bitEncode_bool)
    (isPolyTime_bitEncode_list (isPolyTime_bitEncode_list
      (isPolyTime_bitEncode_prod isPolyTime_bitEncode_nat isPolyTime_bitEncode_bool)))

private theorem not_all_not_eq_any {α : Type} (p : α → Bool) (l : List α) :
    (!(l.all fun a => !p a)) = l.any p := by
  induction l with
  | nil => rfl
  | cons a t ih => cases h : p a <;> simp [h, ← ih]

/-- **Counting satisfied clauses is polynomial-time computable.** -/
theorem isPolyTime_satisfiedCount :
    IsPolyTime (fun z : Cslib.Logic.LegacyPL.CNF × List Bool => satisfiedCount z.1 z.2) := by
  have hlit : IsPolyTime (fun w : List Bool × (ℕ × Bool) =>
      !decide (w.1.getD w.2.1 false = w.2.2)) :=
    ((isPolyTime_pair ((isPolyTime_pair isPolyTime_fst (isPolyTime_pair
      (isPolyTime_snd.comp isPolyTime_fst) (isPolyTime_const false))).comp isPolyTime_getD)
      (isPolyTime_snd.comp isPolyTime_snd)).comp isPolyTime_beq).comp isPolyTime_not
  have hclause : IsPolyTime (fun w : List Bool × List (ℕ × Bool) =>
      !(w.2.all fun l => !decide (w.1.getD l.1 false = l.2))) :=
    (isPolyTime_allWithEnv hlit).comp isPolyTime_not
  refine isPolyTime_of_eq (((isPolyTime_pair isPolyTime_snd isPolyTime_fst).comp
    (isPolyTime_filterWithEnv hclause)).comp isPolyTime_length) fun z => ?_
  simp only [Function.comp_apply, satisfiedCount, not_all_not_eq_any]

end Cslib.Complexity.Hastad
