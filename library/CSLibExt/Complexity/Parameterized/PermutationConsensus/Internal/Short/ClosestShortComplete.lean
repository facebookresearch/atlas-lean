/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortJoin
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortOuterReturn

@[expose] public section

/-! # Finite multitape short-block search -/

namespace Cslib.Complexity.ClosestShortRoot

open Function _root_.Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PermutationConsensus Cslib.Complexity.ClosestAssembly
open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

namespace Outer

open Cslib.Complexity.ClosestShortOuter
open Cslib.Complexity.Internal.TM2Callable (returnCfg)

abbrev Workspace := DepthFirst.Stack (ClosestShortOuter.K ClosestShortRadius.K)
abbrev Labels := Option (DepthFirst.Label (ClosestShortOuter.Lab ClosestShortRadius.Lab))

/- The actual bound of the clean returning outer machine, including visited-node cleanup. -/
noncomputable def actualTime (x : List ℕ) (xs : List (List ℕ)) (d : ℕ) : ℕ :=
  let W := (bitEncode x).length
  let R := (bitEncode (x::xs)).length
  concrete.haltTime (rootWord x xs d).length (payloadBound W R d) (frameBound W R d)
    (localBound W R x.length d (x::xs).length (innerBound W d)) (visitCap d)

lemma rootWord_eq (x : List ℕ) (xs : List (List ℕ)) (d : ℕ) :
    rootWord x xs d = delimit (rootPayload (x::xs) x d) := by
  simp only [rootWord,DepthFirst.frames,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    rootPayload]

/- Supply the concrete outer search under a uniform polynomial envelope. -/
noncomputable def returnContract (C k : ℕ)
    (hBound : ∀ x xs d, actualTime x xs d ≤
      C * ((bitEncode (x :: xs)).length + d + 1) ^ k * factor 20 d) :
    OuterReturn Workspace Labels where
  input := .pending
  output := .output
  entry := some .next
  exit := none
  prog := callable
  halt_exit := rfl
  coeff := C
  degree := k
  exponent := 20
  runs := by
    intro x xs d hv
    have h := concrete_root_return x xs d hv
    let a := accepts (.moves .shortBlock) .closest none (x::xs,d)
    change RunLe callable (actualTime x xs d)
      (returnCfg none (initList concrete.machine (rootWord x xs d)))
      ⟨some none,false,update (fun _ => []) .output [a]⟩ at h
    have hInit : returnCfg none (initList concrete.machine (rootWord x xs d)) =
        ⟨some (some .next),false,update (fun _ => []) .pending (delimit (rootPayload (x::xs) x
          d))⟩ := by
      erw [Host.initList_eq]
      rw [rootWord_eq]
      rfl
    rw [hInit] at h
    refine ⟨false,update (fun _ : Workspace => []) .output [a],h.mono (hBound x xs d),?_⟩
    rfl

end Outer

end Cslib.Complexity.ClosestShortRoot
