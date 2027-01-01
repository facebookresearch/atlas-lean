/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.EqualChains
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Tactic.GCongr

/-!
# Emitting the scheduling instance

The graph conversion supplies an edge list together with binary parameters. The length
of the original word bounds both parameters on graph inputs. Clamping to this length
makes the number of jobs polynomial even on arbitrary intermediate data.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open Finset

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding BinaryNatArith

namespace Emit

/-- Original word paired with the graph converter's vertex count, edges, target
size and auxiliary count. -/
abbrev Input := List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- The graph parameters with both numbers bounded by the original word length. -/
def graph (u : Input) : Shop :=
  ⟨min u.2.1 u.1.length, min u.2.2.2.1 u.1.length, u.2.2.1⟩

/-- Emit the shop when the requested size fits. Otherwise emit an invalid environment. -/
def build (u : Input) : MultiprocessorTaskOpenShopChainsTardinessInstance :=
  if (graph u).k ≤ (graph u).n then (graph u).instanceOf else (0, [], [], [], 0)

section Arithmetic

variable {α : Type} [BitstringEncoding α] {f : α → ℕ}
variable {d : α → Shop} {v r : α → ℕ}

private theorem weight (hd : PolyRaw (fun a => (d a).edges)) (hv : PolyRaw v)
    (hr : PolyRaw r) : PolyRaw (fun a => (d a).weight (v a) (r a)) := by
  have ht := (hd.pair hr).comp PolyRaw.dropTakeOne
  let Q := α × (ℕ × ℕ)
  have hx : PolyRaw (fun p : Q => v p.1) := PolyRaw.fst.comp hv
  have h₁ : PolyRaw (fun p : Q => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have h₂ : PolyRaw (fun p : Q => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have incident := PolyRaw.boolOp (· || ·) ((hx.pair h₁).comp .natEq) ((hx.pair h₂).comp .natEq)
  have h := PolyRaw.listFlatMap (f := fun a e =>
    if v a = e.1 ∨ v a = e.2 then [true] else []) ht
    ((PolyRaw.ite incident (.const [true]) (.const [])).congr fun p => by simp)
  refine (h.comp PolyRaw.length).congr fun a => ?_
  by_cases hlt : r a < (d a).edges.length
  · simp only [Shop.weight, List.take_one_drop_eq_of_lt_length hlt, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_singleton, exists_eq_left]
    split <;> rfl
  · simp [Shop.weight, List.drop_eq_nil_of_le (Nat.le_of_not_gt hlt)]

private theorem degree (hd : PolyRaw (fun a => (d a).edges)) (hv : PolyRaw v) :
    PolyRaw (fun a => (d a).degree (v a)) := by
  have hw := weight (d := fun p : α × ℕ => d p.1) (PolyRaw.fst.comp hd)
    (PolyRaw.fst.comp hv) PolyRaw.snd
  have h := PolyRaw.listFlatMap (f := fun a r =>
    if (d a).weight (v a) r = 1 then [true] else []) (hd.comp PolyRaw.rangeLength)
      ((PolyRaw.ite ((hw.pair (.const 1)).comp .natEq) (.const [true]) (.const [])).congr
        fun p => by simp)
  refine (h.comp PolyRaw.length).congr fun a => ?_
  have eq (i : ℕ) : (if (d a).weight (v a) i = 1 then [true] else []).length =
      (d a).weight (v a) i := by
    have := (d a).weight_le (v a) i
    split <;> simp <;> omega
  simp only [List.length_flatMap, eq, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Shop.degree, Shop.m]

private theorem date (hn : PolyRaw (fun a => (d a).n)) (hk : PolyRaw (fun a => (d a).k))
    (hd : PolyRaw (fun a => (d a).edges)) (hp : PolyRaw (fun a => (d a).pad))
    (hl : PolyRaw (fun a => (d a).len)) (hv : PolyRaw v) (hj : PolyRaw f) :
    PolyRaw (fun a => (d a).date (v a) (f a)) := by
  have hr := (((hj.pair hp).comp natSub_raw).pair (.const 2)).comp natDiv_raw
  have hb := (hp.pair (((PolyRaw.const 2).pair hr).comp natMul_raw)).comp natAdd_raw
  have hm := (hb.pair (weight hd hv hr)).comp natAdd_raw
  have hlim := ((hk.pair (hb.comp .succ)).comp natMul_raw).comp .succ
  have ht := (((hk.pair hl).comp natMul_raw).pair (degree hd hv)).comp natAdd_raw
  refine (PolyRaw.ite (((hj.comp .succ).pair hl).comp .natEq) ht
    (PolyRaw.ite ((hj.pair hm).comp .natEq) hlim ((hn.pair hl).comp natMul_raw))).congr
      fun a => ?_
  simp [Shop.date, Shop.mark, Shop.limit]
  rfl

private theorem budget (hn : PolyRaw (fun a => (d a).n)) (hk : PolyRaw (fun a => (d a).k))
    (hm : PolyRaw (fun a => (d a).m)) (hp : PolyRaw (fun a => (d a).pad))
    (hl : PolyRaw (fun a => (d a).len)) : PolyRaw (fun a => (d a).budget) := by
  have triangle {g : α → ℕ} (h : PolyRaw g) : PolyRaw (fun a => g a * (g a - 1) / 2) :=
    (((h.pair ((h.pair (.const 1)).comp natSub_raw)).comp natMul_raw).pair (.const 2)).comp
      natDiv_raw
  have two : PolyRaw (fun _ : α => (2 : ℕ)) := .const 2
  have padding := (hm.pair hp).comp natMul_raw
  have offsets := (two.pair (triangle hm)).comp natMul_raw
  have remaining := (((hm.pair hm).comp natMul_raw).pair (triangle hm)).comp natSub_raw
  have correction := (((two.pair hk).comp natMul_raw).pair remaining).comp natMul_raw
  have base := (((padding.pair offsets).comp natAdd_raw).pair correction).comp natAdd_raw
  have fixed := (base.pair hl).comp natAdd_raw
  have ht := (hn.pair hk).comp natSub_raw
  have times := ((hm.comp .succ).pair (triangle ht)).comp natMul_raw
  exact (((ht.pair fixed).comp natMul_raw).pair ((times.pair hl).comp natMul_raw)).comp natAdd_raw

private theorem arcs (hl : PolyRaw (fun a => (d a).len))
    (hr : PolyRaw (fun a => List.range ((d a).n * (d a).len))) :
    PolyRaw (fun a => (d a).arcs) := by
  have hi : PolyRaw (fun p : α × ℕ => p.2) := PolyRaw.snd
  have hw : PolyRaw (fun p : α × ℕ => (d p.1).len) := PolyRaw.fst.comp hl
  have hj : PolyRaw (fun p : α × ℕ => p.2 % (d p.1).len) := (hi.pair hw).comp natMod_raw
  have hp := ((hj.comp .succ).pair hw).comp PolyRaw.natLt
  have ha := PolyRaw.singleton (hi.pair (hi.comp .succ))
  refine (PolyRaw.listFlatMap (f := fun a i =>
    if i % (d a).len + 1 < (d a).len then [(i, i + 1)] else []) hr
      ((PolyRaw.ite hp ha (.const [])).congr fun p => by simp)).congr ?_
  intro a
  unfold Shop.arcs
  induction List.range ((d a).n * (d a).len) with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i % (d a).len + 1 < (d a).len <;> simp [h, ih]

end Arithmetic

private theorem size_bound :
    ∃ p : Polynomial ℕ, ∀ u, (graph u).n * (graph u).len ≤ p.eval (bitEncode u).length := by
  let x := (Polynomial.X : Polynomial ℕ)
  let w := 2 * x + 1
  refine ⟨x * (x * ((x + 1) * (x * w)) + x * w + x + 1 + w), fun u => ?_⟩
  have hn : (graph u).n ≤ (bitEncode u).length := by
    refine (min_le_right ..).trans ((PolyRaw.length_le_encode_list u.1).trans ?_)
    rw [PolyRaw.encode_prod]
    simp
    omega
  have hm : (graph u).m ≤ (bitEncode u).length := by
    refine (PolyRaw.length_le_encode_list u.2.2.1).trans ?_
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  simp only [w, x, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  unfold Shop.len Shop.pad Shop.slack Shop.allowance Shop.span
  gcongr

/-- A polynomial-time word machine emits the encoded shop from every encoded
intermediate tuple, including tuples with parameters exceeding the word length. -/
theorem raw_build : PolyRaw build := by
  have hx : PolyRaw (fun u : Input => u.1.length) := PolyRaw.fst.comp PolyRaw.length
  have clamp {f : Input → ℕ} (hf : PolyRaw f) :
      PolyRaw (fun u => min (f u) u.1.length) := by
    have h := (hf.pair hx).comp natLe_raw
    exact (PolyRaw.ite h hf hx).congr fun u => by simp [min_def]
  have hn : PolyRaw (fun u => (graph u).n) := clamp (PolyRaw.snd.comp PolyRaw.fst)
  have hk : PolyRaw (fun u => (graph u).k) :=
    clamp (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))
  have hd : PolyRaw (fun u => (graph u).edges) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hm : PolyRaw (fun u => (graph u).m) := hd.comp PolyRaw.length
  have hw := (((PolyRaw.const 2).pair hm).comp natMul_raw).comp .succ
  have jobs := (hn.pair hw).comp natMul_raw
  have allowance := ((hm.comp .succ).pair jobs).comp natMul_raw
  have slack := (hn.pair allowance).comp natMul_raw
  have hp : PolyRaw (fun u => (graph u).pad) :=
    ((((slack.pair jobs).comp natAdd_raw).pair hm).comp natAdd_raw).comp .succ
  have hl : PolyRaw (fun u => (graph u).len) := (hp.pair hw).comp natAdd_raw
  obtain ⟨p, hsize⟩ := size_bound
  have hr := PolyRaw.range ((hn.pair hl).comp natMul_raw) p hsize
  have hi : PolyRaw (fun q : Input × ℕ => q.2) := PolyRaw.snd
  have hlen : PolyRaw (fun q : Input × ℕ => (graph q.1).len) := PolyRaw.fst.comp hl
  have hj : PolyRaw (fun q : Input × ℕ => q.2 % (graph q.1).len) := (hi.pair hlen).comp natMod_raw
  have hdate := date (d := fun q : Input × ℕ => graph q.1) (PolyRaw.fst.comp hn)
    (PolyRaw.fst.comp hk) (PolyRaw.fst.comp hd) (PolyRaw.fst.comp hp) hlen
    ((hi.pair hlen).comp natDiv_raw) hj
  have hjobs := PolyRaw.listMap (f := fun u i =>
    ([1], (graph u).date (i / (graph u).len) (i % (graph u).len))) hr
      ((PolyRaw.const [1]).pair hdate)
  have hI : PolyRaw (fun u => (graph u).instanceOf) :=
    (PolyRaw.const 2).pair ((PolyRaw.const [[0, 1]]).pair
      (hjobs.pair ((arcs hl hr).pair (budget hn hk hm hp hl))))
  have htest : PolyRaw (fun u => decide ((graph u).k ≤ (graph u).n)) :=
    (hk.pair hn).comp natLe_raw
  exact (PolyRaw.ite htest hI (.const (0, [], [], [], 0))).congr fun u => by simp [build]

end Emit

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
