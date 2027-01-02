/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Matrix
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Polynomial emission of the signed rows

Each incidence flag selects one of four fixed sheets. The padding widths depend only on
positions in lists; the raw polynomial-time range operation needs a length bound even
for malformed inputs to an inner loop. Use truncated differences from the row width for
both padding widths.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic

open BitstringEncoding ComplexityTheory
open RectilinearTravelingSalesman.Emit (header poly_header)
open CubicTile (flags)
open Cslib.Complexity.PolynomialEncoding PolyRaw FrameLoop

private theorem matrixRaw : PolyRaw matrix := by
  have head (b : Bool) : PolyRaw (header b) := of_bits (poly_header b)
  have w := head true
  have m := (head false).comp (head true)
  have t := (head false).comp (head false)
  have num : PolyRaw (fun q : (Word × ℕ) × ℕ => (header true q.1.1).length) :=
    comp (comp (comp fst fst) w) PolyRaw.length
  have data : PolyRaw (fun q : (Word × ℕ) × ℕ => header false (header false q.1.1)) :=
    comp (f := fun q : (Word × ℕ) × ℕ => q.1.1) (comp fst fst) t
  have idx : PolyRaw (fun q : (Word × ℕ) × ℕ => q.1.2 * (2 * (header true q.1.1).length)) :=
    natMul (comp fst snd) (natMul (const 2) num)
  have col : PolyRaw (fun q : (Word × ℕ) × ℕ => 2 * q.2) := natMul (const 2) snd
  have hf : PolyRaw (fun q : (Word × ℕ) × ℕ =>
      flags (header true q.1.1).length (header false (header false q.1.1)) q.1.2 q.2) :=
    pair (PolyRaw.getD_comp data (natAdd idx col) false)
      (PolyRaw.getD_comp data (natAdd idx (natAdd col (const 1))) false)
  have inner : PolyRaw (fun q : Word × ℕ => (List.range (header true q.1).length).map
      (flags (header true q.1).length (header false (header false q.1)) q.2)) :=
    listMap (f := fun q j => flags (header true q.1).length
      (header false (header false q.1)) q.2 j) (comp (comp fst w) rangeLength) hf
  exact listMap (f := fun v i => (List.range (header true v).length).map
    (flags (header true v).length (header false (header false v)) i))
    (m.comp rangeLength) inner

private theorem blockRaw (T : Blocks) : PolyRaw T := by
  refine (PolyRaw.ite (fst (α := Bool) (β := Bool))
    (PolyRaw.ite snd (const (T (true, true))) (const (T (true, false))))
    (PolyRaw.ite snd (const (T (false, true))) (const (T (false, false))))).congr ?_
  rintro ⟨_ | _, _ | _⟩ <;> rfl

private theorem railsRaw {α : Type} [BitstringEncoding α] {k : α → ℕ}
    (hk : PolyRaw (fun a => List.range (k a))) : PolyRaw (fun a => rails (k a)) := by
  have h := listMap (f := fun _ (_ : ℕ) => relay (packed 7 2)) hk (const _)
  exact (h.comp PolyRaw.flatten).congr fun a => by
    simp only [List.map_const', List.length_range, rails]

private theorem stageRaw {α : Type} [BitstringEncoding α] {l r : α → ℕ} {t : α → Sheet}
    (hl : PolyRaw (fun a => List.range (l a))) (hr : PolyRaw (fun a => List.range (r a)))
    (ht : PolyRaw t) : PolyRaw (fun a => stage (l a) (r a) (t a)) :=
  listMap (f := fun a u => rails (l a) ++ u ++ rails (r a)) ht
    (append (append (comp (f := Prod.fst) fst (railsRaw (k := l) hl)) snd)
      (comp (f := Prod.fst) fst (railsRaw (k := r) hr)))

private theorem forwardRaw (T : Blocks) :
    PolyRaw (fun q : Word × List Flag => forward T q.1.length 0 q.2) := by
  let bound (z : (Word × List Flag) × (Flag × ℕ)) := z.1.2.length - (z.1.2.length - z.2.2)
  let rest (z : (Word × List Flag) × (Flag × ℕ)) := z.1.1.length - z.2.2 - 1
  have hu : PolyRaw (fun z : (Word × List Flag) × (Flag × ℕ) => z.1.2.length) :=
    comp (comp fst snd) PolyRaw.length
  have hv : PolyRaw (fun z : (Word × List Flag) × (Flag × ℕ) => z.1.1.length) :=
    comp (comp fst fst) PolyRaw.length
  have hi : PolyRaw (fun z : (Word × List Flag) × (Flag × ℕ) => z.2.2) := snd_snd
  have h₁ : PolyRaw (fun z => List.range (bound z)) := by
    apply PolyRaw.range (natSub hu (natSub hu hi)) Polynomial.X
    intro z
    have h := length_le_encode_list z.1.2
    rw [Polynomial.eval_X, encode_prod, List.length_append, length_delimit, encode_prod z.1,
      List.length_append, length_delimit]
    omega
  have h₂ : PolyRaw (fun z => List.range (rest z)) := by
    apply PolyRaw.range (natSub (natSub hv hi) (const 1)) Polynomial.X
    intro z
    have h := length_le_encode_list z.1.1
    rw [Polynomial.eval_X, encode_prod, List.length_append, length_delimit, encode_prod z.1,
      List.length_append, length_delimit]
    omega
  have hb := stageRaw h₁ h₂ (comp snd_fst (blockRaw T))
  refine (listFlatMapIdx (h := fun q : Word × List Flag => q.2)
    (f := fun q t => stage (bound (q, t)) (rest (q, t)) (T t.1)) snd hb).congr fun q => ?_
  refine List.flatMap_congr fun ⟨f, j⟩ hj => ?_
  have ht := (List.mem_zipIdx hj).2.1
  have he : bound (q, (f, j)) = j := by simp only [bound]; omega
  rw [he]

private theorem backwardRaw (T : Blocks) :
    PolyRaw (fun v : Word => backward T v.length v.length) := by
  let l (q : Word × ℕ) := q.1.length - q.2 - 1
  let r (q : Word × ℕ) := q.1.length - (q.1.length - q.2)
  have hw : PolyRaw (fun q : Word × ℕ => q.1.length) := comp fst PolyRaw.length
  have hb (q : Word × ℕ) : q.1.length ≤ Polynomial.X.eval (bitEncode q).length := by
    rw [Polynomial.eval_X, encode_prod, List.length_append, length_delimit]
    have := length_le_encode_list q.1
    omega
  have hl : PolyRaw (fun q => List.range (l q)) :=
    PolyRaw.range (natSub (natSub hw snd) (const 1)) Polynomial.X fun q =>
      le_trans (by simp only [l]; omega) (hb q)
  have hr : PolyRaw (fun q => List.range (r q)) :=
    PolyRaw.range (natSub hw (natSub hw snd)) Polynomial.X fun q =>
      le_trans (Nat.sub_le _ _) (hb q)
  have hm := stageRaw hl hr (const (T (false, false)))
  refine (listFlatMap (f := fun v i => stage (l (v, i)) (r (v, i)) (T (false, false)))
    rangeLength hm).congr fun v => ?_
  refine List.flatMap_congr fun i hi => ?_
  have ht := List.mem_range.mp hi
  have he : r (v, i) = i := by simp only [r]; omega
  rw [he]

private theorem clauseRaw (T : Blocks) :
    PolyRaw (fun q : Word × List Flag => clause T q.1.length q.2) := by
  have hw : PolyRaw (fun q : Word × List Flag => List.range q.1.length) :=
    comp (f := Prod.fst) fst rangeLength
  have hs (r : Row) : PolyRaw (fun q : Word × List Flag => stage 0 q.1.length [r]) :=
    stageRaw (l := fun _ => 0) (const _) hw (const [r])
  have back := comp (fst (α := Word) (β := List Flag)) (backwardRaw T)
  exact append (append (append (hs beginAcc) (forwardRaw T)) back) (hs endAcc)

private theorem boundaryRaw (r : Row) : PolyRaw (fun v : Word => boundary v.length r) := by
  have h : PolyRaw (fun v : Word => v.map fun _ => r) :=
    listMap (f := fun _ _ => r) PolyRaw.id (const r)
  exact (append (const (List.replicate 7 blank)) (h.comp PolyRaw.flatten)).congr fun v => by
    simp only [boundary, List.map_const']

/-- For any fixed collection of blocks, rendering an input word takes raw polynomial time. -/
public theorem renderRaw (T : Blocks) : PolyRaw (render T) := by
  have w : PolyRaw (header true) := of_bits (poly_header true)
  have rows := listFlatMap (f := fun v fs => clause T (header true v).length fs) matrixRaw
    (comp (pair (comp fst w) snd) (clauseRaw T))
  exact append (append (singleton (w.comp (boundaryRaw free))) rows)
    (singleton (w.comp (boundaryRaw consume)))

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic
