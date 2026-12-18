/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestAssembly

@[expose] public section

/-! # Reindex a finite named search workspace by `Fin` -/

namespace Cslib.Complexity.ClosestAssembly

open Function _root_.Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PermutationConsensus

/- Canonical search input over any decidable tape index, without ordering the tapes. -/
def namedInput {K : Type} [DecidableEq K] (rows threshold degree : K)
    (rs : List (List ℕ)) (d : ℕ) : K → List Bool := fun k =>
  if k=rows then bitEncode rs else if k=threshold then encodeNat d else
    if k=degree then cnt true (rs.headD []).length else []

/- A complete search machine can name its tapes by a finite datatype. -/
structure NamedSearch (m : Move) (K A : Type) [DecidableEq K] where
  rows : K
  threshold : K
  degree : K
  output : K
  rt : rows ≠ threshold
  rn : rows ≠ degree
  tn : threshold ≠ degree
  ro : rows ≠ output
  threshold_ne_output : threshold ≠ output
  no : degree ≠ output
  entry : A
  exit : A
  initial : Bool
  prog : A → TM2.Stmt (fun _ : K => Bool) A Bool
  halt_exit : prog exit = .halt
  q : Polynomial ℕ
  c : ℕ
  runs : ∀ rs d, wellFormed rs = true →
    ∃ v S, RunLe prog (q.eval (size rs d) * factor c d)
      ⟨some entry,initial,namedInput rows threshold degree rs d⟩ ⟨some exit,v,S⟩ ∧
      S output = [accepts (.moves m) .closest none (rs,d)]

section Reindex

variable {m : Move} {K A : Type} [Fintype K] [DecidableEq K]

noncomputable def tapeEmb : SEmb (fun _ : K => Bool) (fun _ : Fin (Fintype.card K) => Bool) :=
  ⟨Fintype.equivFin K, (Fintype.equivFin K).injective, fun _ => Equiv.refl Bool⟩

noncomputable def tape (k : K) : Fin (Fintype.card K) := Fintype.equivFin K k

omit [DecidableEq K] in
lemma tape_ne {x y : K} (h : x ≠ y) : tape x ≠ tape y :=
  fun hh => h ((Fintype.equivFin K).injective hh)

/- Tape numbering is chosen once, independent of both inputs and their parameter. -/
noncomputable def NamedSearch.toSearch (P : NamedSearch m K A) : Search m (Fintype.card K) A where
  rows := tape P.rows
  threshold := tape P.threshold
  degree := tape P.degree
  output := tape P.output
  rt := tape_ne P.rt
  rn := tape_ne P.rn
  tn := tape_ne P.tn
  ro := tape_ne P.ro
  threshold_ne_output := tape_ne P.threshold_ne_output
  no := tape_ne P.no
  entry := P.entry
  exit := P.exit
  initial := P.initial
  prog := fun l => mapS tapeEmb id (P.prog l)
  halt_exit := by rw [P.halt_exit]; rfl
  q := P.q
  c := P.c
  runs := by
    intro rs d hWF
    obtain ⟨v,S,hRun,hOut⟩ := P.runs rs d hWF
    let finInput := searchInput (tape P.rows) (tape P.threshold) (tape P.degree)
      (bitEncode rs) (encodeNat d) (rs.headD []).length
    have agree : Agree tapeEmb (namedInput P.rows P.threshold P.degree rs d) finInput := by
      intro k
      have he (a : K) : tape k = tape a ↔ k=a := by exact (Fintype.equivFin K).injective.eq_iff
      change finInput (tape k) = (namedInput P.rows P.threshold P.degree rs d k).map id
      simp only [List.map_id,finInput,searchInput,namedInput,he]
    have he : Embeds (tapeEmb (K := K)) id P.prog (fun l => mapS tapeEmb id (P.prog l)) :=
      fun _ => Or.inl rfl
    obtain ⟨T,ht,ha,_⟩ := runLe_embed id he hRun agree
    have hbit := ha P.output
    change T (tape P.output) = (S P.output).map id at hbit
    exact ⟨v,T,ht,by simpa only [hOut,List.map_id] using hbit⟩

end Reindex

end Cslib.Complexity.ClosestAssembly
