/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion.Internal.Windows

import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# The reduction from SAT to the three-machine unit open shop with chains

The instance of the three-partition reduction is computed in polynomial time, which gives a
polynomial-time reduction from SAT to `O3|p_ij=1;chains|Σw_iC_i` whose outputs are the encoded
instances of the three-partition construction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
namespace Internal

/-! ## Polynomial-time arithmetic and edge enumeration -/

namespace Windows
open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open ThreePartition (ThreePartitionInstance)
open Cslib.Complexity.PolynomialEncoding
open PolyRaw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem testEq {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => a x == b x) := by
  apply ((ha.pair hb).comp natEq).congr
  intro x
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem branch {a b : α → ℕ} {u v : α → β} (ha : PolyRaw a) (hb : PolyRaw b)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw (fun x => if a x = b x then u x else v x) :=
  (PolyRaw.ite ((ha.pair hb).comp natEq) hu hv).congr fun _ => by simp

private theorem branchLt {a b : α → ℕ} {u v : α → β} (ha : PolyRaw a) (hb : PolyRaw b)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw (fun x => if a x < b x then u x else v x) :=
  (PolyRaw.ite ((ha.pair hb).comp natLt) hu hv).congr fun _ => by simp

private theorem raw_square : PolyRaw (fun xs : List α => xs ×ˢ xs) := by
  have hm : PolyRaw (fun p : List α × α => p.1.map fun y => (p.2, y)) :=
    listMap (f := fun p y => (p.2, y)) fst ((fst.comp snd).pair snd)
  exact listFlatMap (f := fun xs x => xs.map fun y => (x, y)) PolyRaw.id hm

private abbrev PairCells := Cell × Cell

private theorem raw_follows : PolyRaw (fun p : PairCells => follows p.1 p.2) := by
  have hxi : PolyRaw (fun p : PairCells => p.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hxj : PolyRaw (fun p : PairCells => p.1.1.1.2) := fst.comp (fst.comp (fst.comp snd))
  have hxl : PolyRaw (fun p : PairCells => p.1.1.2) := fst.comp (fst.comp snd)
  have hxk : PolyRaw (fun p : PairCells => p.1.2) := fst.comp snd
  have hyi : PolyRaw (fun p : PairCells => p.2.1.1.1) := snd.comp (fst.comp (fst.comp fst))
  have hyj : PolyRaw (fun p : PairCells => p.2.1.1.2) := snd.comp (fst.comp (fst.comp snd))
  have hyk : PolyRaw (fun p : PairCells => p.2.2) := snd_snd
  exact branch (hxk.natAdd (const 1)) hxl
    (boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·) (testEq hxi (const 1))
      (testEq hyi (const 1))) (testEq (hxj.natAdd (const 1)) hyj)) (testEq hyk (const 0)))
    (boolOp (· && ·) (boolOp (· && ·) (testEq hxi hyi) (testEq hxj hyj))
      (testEq (hxk.natAdd (const 1)) hyk))

private theorem raw_edges : PolyRaw edges := by
  let T := (Cell × ℕ) × (Cell × ℕ)
  have hf : PolyRaw (fun t : T => follows t.1.1 t.2.1) :=
    ((fst.comp fst).pair snd_fst).comp raw_follows
  have hg : PolyRaw (fun t : T => (t.1.2, t.2.2)) := (fst.comp snd).pair snd_snd
  exact listMap (f := fun _ t => (t.1.2, t.2.2)) (filter_comp (p := fun _ t => follows t.1.1 t.2.1)
    (zipIdx.comp raw_square) (snd.comp hf))
    (snd.comp hg)

private theorem raw_extra : PolyRaw extra := by
  have hk : PolyRaw (fun x : Cell => x.2) := snd
  have ht : PolyRaw (fun x : Cell => x.1.1.1) := fst.comp (fst.comp fst)
  have hn : PolyRaw (fun x : Cell => x.1.2) := fst.comp snd
  have he : PolyRaw (fun x : Cell => if x.1.1.1 = 0 ∨ x.2 ≠ 0 then 1 else 0 : Cell → ℕ) := by
    apply (branch ht (const 0) (const 1) (branch hk (const 0) (const 0) (const 1))).congr
    intro x; split_ifs <;> grind
  exact he.natAdd (branch (hk.natAdd (const 1)) hn (const 1) (const 0))

private abbrev Input := ThreePartitionInstance

private theorem raw_n : PolyRaw (fun i : Input => (data i).xs.length) := fst.comp PolyRaw.length
private theorem raw_p : PolyRaw (fun i : Input => (data i).p) := raw_n.natDiv (const 3)
private theorem raw_E : PolyRaw (fun i : Input => (data i).E) :=
  (((const 5).natMul raw_p).natAdd raw_n).natAdd (const 5)
private theorem raw_L : PolyRaw (fun i : Input => (data i).L) :=
  ((raw_E.natMul raw_E).natAdd ((const 2).natMul raw_E)).natAdd (const 1)
private theorem raw_X : PolyRaw (fun i : Input => (data i).X) :=
  (((const 3).natMul (snd.natAdd (const 1))).natAdd snd).natMul raw_L
private theorem raw_H : PolyRaw (fun i : Input => (data i).H) :=
  raw_L.natAdd (raw_p.natMul (((const 2).natMul raw_X).natAdd raw_L))
private theorem raw_M : PolyRaw (fun i : Input => minimum (data i).H) :=
  let h3 := (const 3).natMul raw_H
  (h3.natMul (h3.natAdd (const 3))).natDiv (const 2)
private theorem raw_budget : PolyRaw (fun i : Input => (data i).budget) :=
  raw_M.natAdd ((const 3).natMul (((const 3).natMul raw_H).natSub
    (((const 5).natMul raw_p).natAdd raw_n)))
private theorem raw_W : PolyRaw (fun i : Input => (data i).W) := raw_budget.natAdd (const 1)

private abbrev Output := F3UnitChainsWeightedCompletion.F3UnitChainsWeightedCompletionInstance
private abbrev Choice := Input × List Cell

private theorem raw_body : PolyRaw (fun p : Choice =>
    (p.2.map fun x => (data p.1).W + extra x, edges p.2,
      (data p.1).W * minimum (data p.1).H + (data p.1).budget)) := by
  have hW : PolyRaw (fun z : Choice × Cell => (data z.1.1).W) := (fst.comp fst).comp raw_W
  have he : PolyRaw (fun z : Choice × Cell => extra z.2) := snd.comp raw_extra
  have hw := listMap (h := fun p : Choice => p.2)
    (f := fun (p : Choice) (x : Cell) => (data p.1).W + extra x) snd (hW.natAdd he)
  have hk := (raw_W.natMul raw_M).natAdd raw_budget
  exact hw.pair ((snd.comp raw_edges).pair (fst.comp hk))

private theorem raw_choose : PolyRaw (fun p : Choice => chooseShop (data p.1) p.2) := by
  have hn : PolyRaw (fun p : Choice => p.2.length) := snd.comp PolyRaw.length
  have hp : PolyRaw (fun p : Choice => (data p.1).p) := fst.comp raw_p
  have hx : PolyRaw (fun p : Choice => p.1.1.length) := fst.comp raw_n
  have hh : PolyRaw (fun p : Choice => 3 * (data p.1).H) := fst.comp ((const 3).natMul raw_H)
  have h1 := branch hn hh raw_body (const no)
  have h2 := branch hp (const 0) (const yes) h1
  have h3 := branch hx ((const 3).natMul hp) h2 (const no)
  exact h3.congr fun _ => rfl

end Windows

/-! ## Polynomial-time run enumeration -/

namespace Windows
open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open PolyRaw

private theorem raw_roots : PolyRaw (fun i : Input =>
    (List.range 3).map fun k => ((0, k), (data i).rootLen k)) := by
  have hk : PolyRaw (fun p : Input × ℕ => p.2) := snd
  have hl := (fst (β := ℕ)).comp raw_L
  have h1 := hl.natAdd (fst.comp raw_p)
  have hr := branch hk (const 0) hl (branch hk (const 1) h1 (h1.natAdd (fst.comp raw_X)))
  exact listMap (f := fun i k => ((0, k), (data i).rootLen k)) (const _)
    (((const 0).pair hk).pair hr)

private abbrev Loop := (Input × ℕ) × ℕ

private theorem raw_part : PolyRaw (fun p : Loop => (data p.1.1).partLen p.1.2 p.2) := by
  have hx : PolyRaw (fun p : Loop => (data p.1.1).X) := (fst.comp fst).comp raw_X
  have hl : PolyRaw (fun p : Loop => (data p.1.1).L) := (fst.comp fst).comp raw_L
  have he : PolyRaw (fun p : Loop => (data p.1.1).E) := (fst.comp fst).comp raw_E
  have hp : PolyRaw (fun p : Loop => (data p.1.1).p) := (fst.comp fst).comp raw_p
  have hk : PolyRaw (fun p : Loop => p.2) := snd
  have hq : PolyRaw (fun p : Loop => p.1.2) := fst.comp snd
  have hz : PolyRaw (fun p : Loop =>
      if p.2 = 4 ∧ p.1.2 + 1 = (data p.1.1).p then 0 else (data p.1.1).X) := by
    apply (branch hk (const 4) (branch (hq.natAdd (const 1)) hp (const 0) hx) hx).congr
    intro p; split_ifs <;> grind
  exact branchLt hk (const 2) (hx.natSub he)
    (branch hk (const 2) hl ((hz.natAdd hl).natAdd (he.natSub (const 1))))

private def partCode (i : Input) (q k : ℕ) : RunCode :=
  ((if k < 3 then (1, 3 * q + k) else (2, 5 * q + k)), (data i).partLen q k)

private theorem raw_parts_row :
    PolyRaw (fun p : Input × ℕ => (List.range 5).map (partCode p.1 p.2)) := by
  have hk : PolyRaw (fun p : Loop => p.2) := snd
  have hq : PolyRaw (fun p : Loop => p.1.2) := fst.comp snd
  have ht := branchLt hk (const 3)
    ((const 1).pair (((const 3).natMul hq).natAdd hk))
    ((const 2).pair (((const 5).natMul hq).natAdd hk))
  have hz :
    PolyRaw (fun z : Loop => partCode z.1.1 z.1.2 z.2) := (ht.pair raw_part).congr fun _ => rfl
  exact listMap (h := fun _ : Input × ℕ => List.range 5)
    (f := fun (p : Input × ℕ) => partCode p.1 p.2) (const (List.range 5)) hz

private theorem raw_parts : PolyRaw (fun i : Input => (List.range (data i).p).flatMap fun q =>
    (List.range 5).map (partCode i q)) := by
  have hqRange := raw_p.range Polynomial.X (fun i => by
    have hi := length_le_encode_list i.1
    simp only [data, Polynomial.eval_X, encode_prod, List.length_append, length_delimit]; omega)
  exact listFlatMap (h := fun i : Input => List.range (data i).p)
    (f := fun (i : Input) q => (List.range 5).map (partCode i q)) hqRange raw_parts_row

private theorem raw_runs : PolyRaw (fun i : Input => (data i).runs) := by
  have hv : PolyRaw (fun p : Input × (ℕ × ℕ) => p.2.1) := snd_fst
  have hb : PolyRaw (fun p : Input × (ℕ × ℕ) => p.1.2) := fst.comp snd
  have ha : PolyRaw (fun i : Input => i.1.zipIdx.map fun a =>
      ((3, a.2), 2 * (a.1 + (i.2 + 1)) * (data i).L)) :=
    listMapIdx (f := fun i a => ((3, a.2), 2 * (a.1 + (i.2 + 1)) * (data i).L)) fst
      (((const 3).pair snd_snd).pair (((const 2).natMul
        (hv.natAdd (hb.natAdd (const 1)))).natMul (fst.comp raw_L)))
  exact (raw_roots.append raw_parts).append ha

end Windows

/-! ## Polynomial bounds on the number of unit jobs -/

noncomputable section
namespace Windows
open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open PolyRaw

private abbrev Padded := List Bool × Input
private abbrev Step := Padded × RunCode

private def fuel (q : Polynomial ℕ) : Polynomial ℕ :=
  let e := 6 * Polynomial.X + 5
  let l := e * e + 2 * e + 1
  (4 * q + 4) * l + l + e

private def cap (q : Polynomial ℕ) (z : Step) := (fuel q).eval (bitEncode z).length

private theorem cap_bound (q : Polynomial ℕ) (y : Padded)
    (hxs : ∀ a ∈ y.2.1, a ≤ q.eval y.1.length) (hb : y.2.2 ≤ q.eval y.1.length)
    (r : RunCode) (hr : r ∈ (data y.2).runs) : r.2 ≤ cap q (y, r) := by
  let n := (bitEncode (y, r)).length
  let g := data y.2
  have ht : y.1.length ≤ n ∧ g.xs.length ≤ n := by
    have h1 := length_le_encode_list y.1
    have h2 := length_le_encode_list y.2.1
    simp only [n, g, data, encode_prod, List.length_append, length_delimit]
    omega
  have heval := TM2Composition.eval_mono q ht.1
  have hB : g.B ≤ q.eval n := hb.trans heval
  have hE : g.E ≤ 6 * n + 5 := by
    have hp : g.p = g.xs.length/3 := rfl
    unfold Data.E; omega
  let L := (6 * n + 5) * (6 * n + 5) + 2 * (6 * n + 5) + 1
  have hL : g.L ≤ L := by
    have := Nat.mul_le_mul hE hE
    unfold Data.L; dsimp [L]; omega
  have hX : g.X ≤ (4 * q.eval n + 4) * L := Nat.mul_le_mul (by unfold Data.D; omega) hL
  have hcap : cap q (y, r) = (4 * q.eval n + 4) * L + L + (6 * n + 5) := by
    simp [cap, fuel, L, n, Polynomial.eval_ofNat]
  rw [hcap]
  obtain ⟨e, he⟩ := g.runs_index
  obtain ⟨i, hi⟩ := List.get_of_mem (show r ∈ g.runs from hr)
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [he] at hi
  rw [← hi]
  change g.dur j ≤ _
  have := g.p_lt
  rcases j with k | ⟨a, k⟩ | j
  · simp only [Data.dur, Data.rootLen]; split_ifs <;> omega
  · simp only [Data.dur, Data.partLen]; split_ifs <;> omega
  · have ha : g.xs.get j ≤ q.eval n := (hxs _ (List.get_mem g.xs j)).trans heval
    have hx : g.width j ≤ (4 * q.eval n + 4) * L := Nat.mul_le_mul (by omega) hL
    change g.width j ≤ _; omega

private def expandSafe (q : Polynomial ℕ) (y : Padded) :=
  (data y.2).runs.flatMap fun r => (List.range (min r.2 (cap q (y, r)))).map fun k => (r, k)

private theorem safe_eq (q : Polynomial ℕ) (y : Padded)
    (hxs : ∀ a ∈ y.2.1, a ≤ q.eval y.1.length) (hb : y.2.2 ≤ q.eval y.1.length) :
    expandSafe q y = (data y.2).cells := by
  unfold expandSafe Data.cells expand
  apply List.flatMap_congr
  intro r hr
  simp only [Nat.min_eq_left (cap_bound q y hxs hb r hr)]

private theorem raw_safe (q : Polynomial ℕ) : PolyRaw (expandSafe q) := by
  have hcap : PolyRaw (cap q) :=
    ((replicateLength (α := Step) (fuel q)).comp PolyRaw.length).congr fun z => by simp [cap]
  have hd : PolyRaw (fun z : Step => z.2.2) := snd_snd
  have hm : PolyRaw (fun z : Step => min z.2.2 (cap q z)) := by
    apply (branchLt hd hcap hd hcap).congr
    intro z; split <;> omega
  have hr := hm.range (fuel q) (fun _ => min_le_right _ _)
  have hmap := listMap (f := fun (z : Step) k => (z.2, k)) hr
    ((fst.comp snd).pair snd)
  exact listFlatMap (f := fun (y : Padded) (r : RunCode) =>
    (List.range (min r.2 (cap q (y, r)))).map fun k => (r, k))
      (snd.comp raw_runs) hmap

private def send (q : Polynomial ℕ) (y : Padded) : Output := chooseShop (data y.2) (expandSafe q y)

private theorem raw_send (q : Polynomial ℕ) : PolyRaw (send q) :=
  (snd.pair (raw_safe q)).comp raw_choose

end Windows
end

/-! ## Reduction on arbitrary inputs -/

namespace Windows
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open FrameLoop

private def decode (x : List Bool) : Input := (bitDecode (α := Input) x).elim ([0], 0) id

private theorem poly_decode : IsPolyTime decode :=
  PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
    PolyRaw.id ([0], 0)

end Windows

namespace Windows
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open ThreePartition (threePartitionDec satDec_polyManyOneRed_threePartition_bounded)
open Cslib.Complexity.PolynomialEncoding

/- SAT reduces in polynomial time to the open shop, and each output encodes an instance built by
`chooseShop`. -/
public theorem reduction : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ x, Cslib.CookLevin.satDec x = o3UnitChainsWeightedCompletionDec (F x) ∧
      ∃ (g : Data) (xs : List Cell), F x = bitEncode (chooseShop g xs) := by
  obtain ⟨f, hf, hred, q, hbound⟩ := satDec_polyManyOneRed_threePartition_bounded
  have hin : PolyRaw (fun x : List Bool => (x, decode (f x))) :=
    PolyRaw.id.pair (PolyRaw.of_bits (hf.comp poly_decode))
  have hout := (hin.comp (raw_send q)).isPolyTime
  refine ⟨fun x => bitEncode (send q (x, decode (f x))),
    hout.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x =>
      ⟨?_, _, _, rfl⟩⟩
  rw [hred x, Bool.eq_iff_iff]
  have hdec : threePartitionDec (f x) = true ↔
      ThreePartition.WellFormed (decode (f x)) ∧
      ThreePartition.ThreePartitionFeasible (decode (f x)) := by
    cases h : bitDecode (α := Input) (f x) with
    | none => simp [decode, threePartitionDec, h, ThreePartition.WellFormed]
    | some i => simp [decode, threePartitionDec, h]
  have hb : (∀ a ∈ (decode (f x)).1, a ≤ q.eval x.length) ∧ (decode (f x)).2 ≤ q.eval x.length := by
    cases h : bitDecode (α := Input) (f x) with
    | none => simp [decode, h]
    | some i => simpa only [decode, h, Option.elim_some, id] using hbound x i h
  rw [hdec, ← correct]
  change _ ↔ o3UnitChainsWeightedCompletionDec (bitEncode (chooseShop (data (decode (f x)))
    (expandSafe q (x, decode (f x))))) = true
  rw [safe_eq q (x, decode (f x)) hb.1 hb.2]

end Windows

end Internal
end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
