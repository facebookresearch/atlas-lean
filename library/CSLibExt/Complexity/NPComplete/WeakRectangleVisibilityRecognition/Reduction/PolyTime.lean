/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Reduction.Emit
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# The emitted instance is computed in polynomial time

Every part of the emitted edge list is a list built from the clauses of the formula by maps
over lists, case distinctions and sums and products of natural numbers, so the raw
polynomial-time combinators of `PolyRaw` apply. The cycle-closing edges use the counting test
`follows`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Cslib.Logic.LegacyPL MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open MonotoneThreeSat (MonotoneThreeSatInstance)

namespace Internal.Reduction

private theorem polyRaw_countP {γ α : Type} [BitstringEncoding γ] [BitstringEncoding α]
    {xs : γ → List α} {t : γ → α → Bool} (hxs : PolyRaw xs)
    (ht : PolyRaw fun q : γ × α => t q.1 q.2) : PolyRaw fun c => (xs c).countP (t c) := by
  refine ((PolyRaw.listFlatMap (f := fun c a => if t c a then [0] else ([] : List ℕ)) hxs
    (PolyRaw.ite ht (PolyRaw.const [0]) PolyRaw.nil)).comp PolyRaw.length).congr fun c => ?_
  generalize xs c = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.countP_cons]
    cases t c a <;> simp [Nat.add_comm]

private theorem polyRaw_inside {γ : Type} [BitstringEncoding γ]
    {os : γ → List ((ℕ × Bool) × ℕ)} {x lo hi : γ → ℕ} (hos : PolyRaw os) (hx : PolyRaw x)
    (hlo : PolyRaw lo) (hhi : PolyRaw hi) :
    PolyRaw fun c => inside (os c) (x c) (lo c) (hi c) := by
  have hv : PolyRaw fun q : γ × ((ℕ × Bool) × ℕ) => q.2.1.1 :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hl : PolyRaw fun q : γ × ((ℕ × Bool) × ℕ) => q.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have e1 := (PolyRaw.pair hv (PolyRaw.fst.comp hx)).comp PolyRaw.natEq
  have e2 := (PolyRaw.pair hl (PolyRaw.fst.comp hlo)).comp PolyRaw.natLt
  have e3 := (PolyRaw.pair hl (PolyRaw.fst.comp hhi)).comp PolyRaw.natLt
  exact (polyRaw_countP (t := fun c q => decide (q.1.1 = x c) && !decide (q.2 < lo c) &&
    decide (q.2 < hi c)) hos (PolyRaw.boolOp (· && ·)
      (PolyRaw.boolOp (fun a b => a && !b) e1 e2) e3)).congr fun c => rfl

private theorem polyRaw_follows {γ : Type} [BitstringEncoding γ]
    {os : γ → List ((ℕ × Bool) × ℕ)} {p q : γ → (ℕ × Bool) × ℕ} (hos : PolyRaw os)
    (hp : PolyRaw p) (hq : PolyRaw q) : PolyRaw fun c => follows (os c) (p c) (q c) := by
  have hpx : PolyRaw fun c => (p c).1.1 := hp.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hpl : PolyRaw fun c => (p c).2 := hp.comp PolyRaw.snd
  have hql : PolyRaw fun c => (q c).2 := hq.comp PolyRaw.snd
  have hnext := PolyRaw.natAdd hpl (PolyRaw.const 1)
  have hlen : PolyRaw fun c => (os c).length := hos.comp PolyRaw.length
  have zero {f : γ → ℕ} (hf : PolyRaw f) : PolyRaw fun c => decide (f c = 0) :=
    (PolyRaw.pair hf (PolyRaw.const 0)).comp PolyRaw.natEq
  have hvar := (PolyRaw.pair (hq.comp (PolyRaw.fst.comp PolyRaw.fst)) hpx).comp PolyRaw.natEq
  have hlast := zero (polyRaw_inside hos hpx hnext hlen)
  have hfirst := zero (polyRaw_inside hos hpx (PolyRaw.const 0) hql)
  have hbetween := PolyRaw.boolOp (· && ·) ((PolyRaw.pair hpl hql).comp PolyRaw.natLt)
    (zero (polyRaw_inside hos hpx hnext hql))
  exact (PolyRaw.boolOp (· && ·) hvar (PolyRaw.ite hlast hfirst hbetween)).congr fun c => by
    simp only [follows, decide_eq_true_eq]

private theorem polyRaw_occs : PolyRaw occs :=
  PolyRaw.listFlatMapIdx (h := fun φ : CNF => φ)
    (f := fun _ cj => cj.1.zipIdx.map fun lk => (lk.1, 3 * cj.2 + lk.2)) PolyRaw.id
    (PolyRaw.listMapIdx (h := fun p : CNF × (CNFClause × ℕ) => p.2.1)
      (f := fun p lk => (lk.1, 3 * p.2.2 + lk.2)) (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3)
          (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))) (PolyRaw.snd.comp PolyRaw.snd))))

private theorem polyRaw_occList : PolyRaw occList :=
  PolyRaw.listFlatMapIdx (h := fun φ : CNF => φ)
    (f := fun (_ : CNF) (cj : CNFClause × ℕ) =>
      cj.1.zipIdx.map fun (lk : (ℕ × Bool) × ℕ) => (cj.2, lk.2, lk.1.2)) PolyRaw.id
    (PolyRaw.listMapIdx (h := fun p : CNF × (CNFClause × ℕ) => p.2.1)
      (f := fun (p : CNF × (CNFClause × ℕ)) (lk : (ℕ × Bool) × ℕ) => (p.2.2, lk.2, lk.1.2))
      (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.pair (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))
        (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd)
          (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)))))

private abbrev Arg := ℕ × ℕ × ℕ × ℕ × Bool

private theorem polyRaw_fixEdges :
    PolyRaw fun a : Arg => fixEdges a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  have hB : PolyRaw fun a : Arg => a.1 := PolyRaw.fst
  have hM : PolyRaw fun a : Arg => a.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hj : PolyRaw fun a : Arg => a.2.2.1 := PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hk : PolyRaw fun a : Arg => a.2.2.2.1 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hs : PolyRaw fun a : Arg => a.2.2.2.2 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd))
  have ho : PolyRaw fun a : Arg => 3 * a.2.2.1 + a.2.2.2.1 :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) hj) hk
  have hU : PolyRaw fun a : Arg => a.1 + 220 * a.2.1 :=
    PolyRaw.natAdd hB (PolyRaw.natMul (PolyRaw.const 220) hM)
  have sw (t : ℕ) : PolyRaw fun a : Arg => a.1 + 220 * a.2.1 + 3 * (3 * a.2.2.1 + a.2.2.2.1) + t :=
    PolyRaw.natAdd (PolyRaw.natAdd hU (PolyRaw.natMul (PolyRaw.const 3) ho)) (PolyRaw.const t)
  have cn {f : Arg → ℕ} (hf : PolyRaw f) :
      PolyRaw fun a : Arg => a.1 + 220 * a.2.1 + 3 * a.2.1 + f a :=
    PolyRaw.natAdd (PolyRaw.natAdd hU (PolyRaw.natMul (PolyRaw.const 3) hM)) hf
  have base (c : ℕ) : PolyRaw fun a : Arg => a.1 + c * a.2.1 :=
    PolyRaw.natAdd hB (PolyRaw.natMul (PolyRaw.const c) hM)
  have hpa : PolyRaw fun a : Arg => a.1 + 3 * a.2.1 + 2 * (3 * a.2.2.1 + a.2.2.2.1) :=
    PolyRaw.natAdd (base 3) (PolyRaw.natMul (PolyRaw.const 2) ho)
  have hs1 : PolyRaw fun a : Arg => a.1 + 5 * a.2.1 + 2 * (3 * a.2.2.1 + a.2.2.2.1) :=
    PolyRaw.natAdd (base 5) (PolyRaw.natMul (PolyRaw.const 2) ho)
  have hs2 : PolyRaw fun a : Arg => a.1 + 7 * a.2.1 + 2 * (3 * a.2.2.1 + a.2.2.2.1) :=
    PolyRaw.natAdd (base 7) (PolyRaw.natMul (PolyRaw.const 2) ho)
  have cp {f : Arg → ℕ} (hf : PolyRaw f) :
      PolyRaw fun a : Arg => a.1 + 124 * a.2.1 + 24 * f a + 1 :=
    PolyRaw.natAdd (PolyRaw.natAdd (base 124) (PolyRaw.natMul (PolyRaw.const 24) hf))
      (PolyRaw.const 1)
  have sw3 (t : ℕ) : PolyRaw fun a : Arg => a.1 + 3 * (3 * a.2.2.1 + a.2.2.2.1) + t :=
    PolyRaw.natAdd (PolyRaw.natAdd hB (PolyRaw.natMul (PolyRaw.const 3) ho)) (PolyRaw.const t)
  have z0 : PolyRaw fun a : Arg => 2 * (3 * a.2.2.1 + a.2.2.2.1) :=
    PolyRaw.natMul (PolyRaw.const 2) ho
  have z1 : PolyRaw fun a : Arg => 2 * (3 * a.2.2.1 + a.2.2.2.1) + 1 :=
    PolyRaw.natAdd z0 (PolyRaw.const 1)
  have z2 : PolyRaw fun a : Arg => 2 * a.2.1 + 2 * (3 * a.2.2.1 + a.2.2.2.1) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hM) z0
  have z3 : PolyRaw fun a : Arg => 2 * a.2.1 + 2 * (3 * a.2.2.1 + a.2.2.2.1) + 1 :=
    PolyRaw.natAdd z2 (PolyRaw.const 1)
  have hnx : PolyRaw fun a : Arg =>
      a.1 + 3 * (3 * a.2.2.1 + (if a.2.2.2.1 < 2 then a.2.2.2.1 + 1 else 0)) :=
    (PolyRaw.natAdd hB (PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.natAdd
      (PolyRaw.natMul (PolyRaw.const 3) hj)
      (PolyRaw.ite ((PolyRaw.pair hk (PolyRaw.const 2)).comp PolyRaw.natLt)
        (PolyRaw.natAdd hk (PolyRaw.const 1)) (PolyRaw.const 0))))).congr fun a => by
      simp only [decide_eq_true_eq]
  have e1 := PolyRaw.pair (sw3 0) (sw 0)
  have e2 := PolyRaw.pair (PolyRaw.ite hs hpa hs1) (sw 0)
  have e3 := PolyRaw.pair (sw3 1) (sw 1)
  have e4 := PolyRaw.pair (sw3 0) (sw 1)
  have e5 := PolyRaw.pair (PolyRaw.ite hs hs1 hpa) (sw 1)
  have e6 := PolyRaw.pair (sw3 2) (sw 2)
  have e7 := PolyRaw.pair (sw3 1) (sw 2)
  have e8 := PolyRaw.pair (PolyRaw.natAdd hs1 (PolyRaw.const 1)) (sw 2)
  have e9 := PolyRaw.pair hpa (cn z0)
  have e10 := PolyRaw.pair (PolyRaw.natAdd hpa (PolyRaw.const 1)) (cn z0)
  have e11 := PolyRaw.pair (cp z0) (cn z0)
  have e12 := PolyRaw.pair (PolyRaw.natAdd hpa (PolyRaw.const 1)) (cn z1)
  have e13 := PolyRaw.pair hnx (cn z1)
  have e14 := PolyRaw.pair (cp z1) (cn z1)
  have e15 := PolyRaw.pair (sw3 1) (cn z2)
  have e16 := PolyRaw.pair hs2 (cn z2)
  have e17 := PolyRaw.pair (cp z2) (cn z2)
  have e18 := PolyRaw.pair (sw3 2) (cn z3)
  have e19 := PolyRaw.pair (PolyRaw.natAdd hs2 (PolyRaw.const 1)) (cn z3)
  have e20 := PolyRaw.pair (cp z3) (cn z3)
  exact (PolyRaw.cons e1 <| PolyRaw.cons e2 <| PolyRaw.cons e3 <| PolyRaw.cons e4 <|
    PolyRaw.cons e5 <| PolyRaw.cons e6 <| PolyRaw.cons e7 <| PolyRaw.cons e8 <|
    PolyRaw.cons e9 <| PolyRaw.cons e10 <| PolyRaw.cons e11 <| PolyRaw.cons e12 <|
    PolyRaw.cons e13 <| PolyRaw.cons e14 <| PolyRaw.cons e15 <| PolyRaw.cons e16 <|
    PolyRaw.cons e17 <| PolyRaw.cons e18 <| PolyRaw.cons e19 <| PolyRaw.singleton e20).congr
    fun a => by simp only [fixEdges]

private theorem polyRaw_limPins : PolyRaw fun a : ℕ × ℕ × ℕ => limPins a.1 a.2.1 a.2.2 := by
  have hB : PolyRaw fun a : ℕ × ℕ × ℕ => a.1 := PolyRaw.fst
  have hM : PolyRaw fun a : ℕ × ℕ × ℕ => a.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have ho : PolyRaw fun a : ℕ × ℕ × ℕ => a.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have h3o := PolyRaw.natMul (PolyRaw.const 3) ho
  have hpo : PolyRaw fun a : ℕ × ℕ × ℕ => 3 * a.2.1 + 2 * a.2.2 :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) hM) (PolyRaw.natMul (PolyRaw.const 2) ho)
  have hlist : PolyRaw fun a : ℕ × ℕ × ℕ => [3 * a.2.2, 3 * a.2.2 + 1, 3 * a.2.2 + 2,
      3 * a.2.1 + 2 * a.2.2, 3 * a.2.1 + 2 * a.2.2 + 1] :=
    PolyRaw.cons h3o <| PolyRaw.cons (PolyRaw.natAdd h3o (PolyRaw.const 1)) <|
      PolyRaw.cons (PolyRaw.natAdd h3o (PolyRaw.const 2)) <| PolyRaw.cons hpo <|
        PolyRaw.singleton (PolyRaw.natAdd hpo (PolyRaw.const 1))
  have qB : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.1.1.1 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have qM : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.1.1.2.1 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
  have ql : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.1.2 :=
    PolyRaw.fst.comp PolyRaw.snd
  have qr : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have qs : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.1 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have qt : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.2 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd)
  have hent : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) =>
      (if q.2.2.1 = 0 then q.1.1.1 + q.1.2 else q.1.1.1 + 9 * q.1.1.2.1 + 23 * q.1.2 + q.2.2.2,
        q.1.1.1 + 220 * q.1.1.2.1 + 7 * q.1.1.2.1 + 23 * q.1.2 + q.2.1) :=
    (PolyRaw.pair (PolyRaw.ite ((PolyRaw.pair qs (PolyRaw.const 0)).comp PolyRaw.natEq)
      (PolyRaw.natAdd qB ql) (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd qB
        (PolyRaw.natMul (PolyRaw.const 9) qM)) (PolyRaw.natMul (PolyRaw.const 23) ql)) qt))
      (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd qB
        (PolyRaw.natMul (PolyRaw.const 220) qM)) (PolyRaw.natMul (PolyRaw.const 7) qM))
          (PolyRaw.natMul (PolyRaw.const 23) ql)) qr)).congr fun q => by
      simp only [decide_eq_true_eq]
  have hinner := PolyRaw.listMap (h := fun _ : (ℕ × ℕ × ℕ) × ℕ => pinTable)
    (f := fun p rs => (if rs.2.1 = 0 then p.1.1 + p.2 else p.1.1 + 9 * p.1.2.1 + 23 * p.2 + rs.2.2,
      p.1.1 + 220 * p.1.2.1 + 7 * p.1.2.1 + 23 * p.2 + rs.1)) (PolyRaw.const _) hent
  exact (PolyRaw.listFlatMap (f := fun a l => pinTable.map fun rs =>
      (if rs.2.1 = 0 then a.1 + l else a.1 + 9 * a.2.1 + 23 * l + rs.2.2,
        a.1 + 220 * a.2.1 + 7 * a.2.1 + 23 * l + rs.1)) hlist hinner).congr fun a => by
    simp only [limPins]

private theorem polyRaw_conPins : PolyRaw fun a : ℕ × ℕ × ℕ => conPins a.1 a.2.1 a.2.2 := by
  have hM : PolyRaw fun a : ℕ × ℕ × ℕ => a.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have ho : PolyRaw fun a : ℕ × ℕ × ℕ => a.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have z0 := PolyRaw.natMul (PolyRaw.const 2) ho
  have z2 : PolyRaw fun a : ℕ × ℕ × ℕ => 2 * a.2.1 + 2 * a.2.2 :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hM) z0
  have hlist : PolyRaw fun a : ℕ × ℕ × ℕ => [2 * a.2.2, 2 * a.2.2 + 1, 2 * a.2.1 + 2 * a.2.2,
      2 * a.2.1 + 2 * a.2.2 + 1] :=
    PolyRaw.cons z0 <| PolyRaw.cons (PolyRaw.natAdd z0 (PolyRaw.const 1)) <|
      PolyRaw.cons z2 <| PolyRaw.singleton (PolyRaw.natAdd z2 (PolyRaw.const 1))
  have qB : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.1.1.1 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have qM : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.1.1.2.1 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
  have ql : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.1.2 :=
    PolyRaw.fst.comp PolyRaw.snd
  have qr : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have qs : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.1 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hent : PolyRaw fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) =>
      (q.1.1.1 + 124 * q.1.1.2.1 + 24 * q.1.2 + q.2.2.1,
        q.1.1.1 + 220 * q.1.1.2.1 + 7 * q.1.1.2.1 + 23 * (5 * q.1.1.2.1 + q.1.2) + q.2.1) :=
    PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd qB
        (PolyRaw.natMul (PolyRaw.const 124) qM)) (PolyRaw.natMul (PolyRaw.const 24) ql)) qs)
      (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd qB
        (PolyRaw.natMul (PolyRaw.const 220) qM)) (PolyRaw.natMul (PolyRaw.const 7) qM))
          (PolyRaw.natMul (PolyRaw.const 23) (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 5) qM)
            ql))) qr)
  have hinner := PolyRaw.listMap (h := fun _ : (ℕ × ℕ × ℕ) × ℕ => pinTable)
    (f := fun p rs => (p.1.1 + 124 * p.1.2.1 + 24 * p.2 + rs.2.1,
      p.1.1 + 220 * p.1.2.1 + 7 * p.1.2.1 + 23 * (5 * p.1.2.1 + p.2) + rs.1)) (PolyRaw.const _) hent
  exact (PolyRaw.listFlatMap (f := fun a z => pinTable.map fun rs =>
      (a.1 + 124 * a.2.1 + 24 * z + rs.2.1, a.1 + 220 * a.2.1 + 7 * a.2.1 + 23 * (5 * a.2.1 + z) +
        rs.1)) hlist hinner).congr fun a => by
    simp only [conPins]

private theorem polyRaw_occEdges :
    PolyRaw fun a : Arg => occEdges a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  have hBMo : PolyRaw fun a : Arg => (a.1, a.2.1, 3 * a.2.2.1 + a.2.2.2.1) :=
    PolyRaw.pair PolyRaw.fst (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3)
        (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))
        (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))))
  exact (PolyRaw.append (PolyRaw.append polyRaw_fixEdges (hBMo.comp polyRaw_limPins))
    (hBMo.comp polyRaw_conPins)).congr fun a => rfl

private theorem polyRaw_partA : PolyRaw fun p : CNF × ℕ => (occList p.1).flatMap fun q =>
      occEdges (p.2 * (1302 * p.1.length)) (3 * p.1.length) q.1 q.2.1 q.2.2 := by
  have hφ : PolyRaw fun p : CNF × ℕ => p.1 := PolyRaw.fst
  have hc : PolyRaw fun p : CNF × ℕ => p.2 := PolyRaw.snd
  have hm : PolyRaw fun p : CNF × ℕ => p.1.length := hφ.comp PolyRaw.length
  have hN : PolyRaw fun p : CNF × ℕ => 1302 * p.1.length := PolyRaw.natMul (PolyRaw.const 1302) hm
  have hM : PolyRaw fun p : CNF × ℕ => 3 * p.1.length := PolyRaw.natMul (PolyRaw.const 3) hm
  have hB : PolyRaw fun p : CNF × ℕ => p.2 * (1302 * p.1.length) := PolyRaw.natMul hc hN
  exact
    PolyRaw.listFlatMap (h := fun p : CNF × ℕ => occList p.1)
      (f := fun p q => occEdges (p.2 * (1302 * p.1.length)) (3 * p.1.length) q.1 q.2.1 q.2.2)
      (hφ.comp polyRaw_occList)
      ((PolyRaw.pair (PolyRaw.fst.comp hB) (PolyRaw.pair (PolyRaw.fst.comp hM)
        (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.pair
          (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
          (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd)))))).comp polyRaw_occEdges)


private theorem polyRaw_partL : PolyRaw fun p : CNF × ℕ =>
    (occs p.1).flatMap fun x => (occs p.1).flatMap fun y =>
      if follows (occs p.1) x y then [(p.2 * (1302 * p.1.length) + 3 * x.2 + 2,
        p.2 * (1302 * p.1.length) + 220 * (3 * p.1.length) + 3 * y.2)] else [] := by
  have hφ : PolyRaw fun p : CNF × ℕ => p.1 := PolyRaw.fst
  have hc : PolyRaw fun p : CNF × ℕ => p.2 := PolyRaw.snd
  have hm : PolyRaw fun p : CNF × ℕ => p.1.length := hφ.comp PolyRaw.length
  have hN : PolyRaw fun p : CNF × ℕ => 1302 * p.1.length := PolyRaw.natMul (PolyRaw.const 1302) hm
  have hM : PolyRaw fun p : CNF × ℕ => 3 * p.1.length := PolyRaw.natMul (PolyRaw.const 3) hm
  have hB : PolyRaw fun p : CNF × ℕ => p.2 * (1302 * p.1.length) := PolyRaw.natMul hc hN
  have hos : PolyRaw fun p : CNF × ℕ => occs p.1 := hφ.comp polyRaw_occs
  refine PolyRaw.listFlatMap (h := fun p : CNF × ℕ => occs p.1) hos ?_
  refine PolyRaw.listFlatMap (h := fun r : (CNF × ℕ) × ((ℕ × Bool) × ℕ) => occs r.1.1)
    (PolyRaw.fst.comp hos) ?_
  have hf := polyRaw_follows
    (os := fun s : ((CNF × ℕ) × ((ℕ × Bool) × ℕ)) × ((ℕ × Bool) × ℕ) => occs s.1.1.1)
    (PolyRaw.fst.comp (PolyRaw.fst.comp hos)) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd
  have sB : PolyRaw fun s : ((CNF × ℕ) × ((ℕ × Bool) × ℕ)) × ((ℕ × Bool) × ℕ) =>
      s.1.1.2 * (1302 * s.1.1.1.length) := PolyRaw.fst.comp (PolyRaw.fst.comp hB)
  have sM : PolyRaw fun s : ((CNF × ℕ) × ((ℕ × Bool) × ℕ)) × ((ℕ × Bool) × ℕ) =>
      3 * s.1.1.1.length := PolyRaw.fst.comp (PolyRaw.fst.comp hM)
  have sx : PolyRaw fun s : ((CNF × ℕ) × ((ℕ × Bool) × ℕ)) × ((ℕ × Bool) × ℕ) => s.1.2.2 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)
  have sy : PolyRaw fun s : ((CNF × ℕ) × ((ℕ × Bool) × ℕ)) × ((ℕ × Bool) × ℕ) => s.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  exact PolyRaw.ite hf (PolyRaw.singleton (PolyRaw.pair
    (PolyRaw.natAdd (PolyRaw.natAdd sB (PolyRaw.natMul (PolyRaw.const 3) sx)) (PolyRaw.const 2))
    (PolyRaw.natAdd (PolyRaw.natAdd sB (PolyRaw.natMul (PolyRaw.const 220) sM))
      (PolyRaw.natMul (PolyRaw.const 3) sy)))) PolyRaw.nil

private theorem length_copies (φ : CNF) :
    ((List.range 660).flatMap fun _ => φ).length = 220 * (3 * φ.length) := by
  rw [List.length_flatMap]
  simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

private theorem polyRaw_rangeA : PolyRaw fun φ : CNF => List.range (220 * (3 * φ.length)) :=
  ((PolyRaw.listFlatMap (h := fun _ : CNF => List.range 660) (f := fun φ _ => φ)
    (PolyRaw.const _) PolyRaw.fst).comp PolyRaw.rangeLength).congr fun φ => by
      simp only [length_copies]

private theorem polyRaw_partG : PolyRaw fun p : CNF × ℕ =>
    (List.range (220 * (3 * p.1.length))).flatMap fun a =>
      [(53 * (1302 * p.1.length), p.2 * (1302 * p.1.length) + a),
        (53 * (1302 * p.1.length) + 1, p.2 * (1302 * p.1.length) + a),
        (53 * (1302 * p.1.length) + 2, p.2 * (1302 * p.1.length) + a),
        (53 * (1302 * p.1.length) + 3, p.2 * (1302 * p.1.length) + a)] := by
  have hm : PolyRaw fun q : (CNF × ℕ) × ℕ => q.1.1.length :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.length
  have hG : PolyRaw fun q : (CNF × ℕ) × ℕ => 53 * (1302 * q.1.1.length) :=
    PolyRaw.natMul (PolyRaw.const 53) (PolyRaw.natMul (PolyRaw.const 1302) hm)
  have hV : PolyRaw fun q : (CNF × ℕ) × ℕ => q.1.2 * (1302 * q.1.1.length) + q.2 :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.fst.comp PolyRaw.snd)
      (PolyRaw.natMul (PolyRaw.const 1302) hm)) PolyRaw.snd
  have hf : PolyRaw fun q : (CNF × ℕ) × ℕ =>
      [(53 * (1302 * q.1.1.length), q.1.2 * (1302 * q.1.1.length) + q.2),
        (53 * (1302 * q.1.1.length) + 1, q.1.2 * (1302 * q.1.1.length) + q.2),
        (53 * (1302 * q.1.1.length) + 2, q.1.2 * (1302 * q.1.1.length) + q.2),
        (53 * (1302 * q.1.1.length) + 3, q.1.2 * (1302 * q.1.1.length) + q.2)] :=
    PolyRaw.cons (PolyRaw.pair hG hV) <|
      PolyRaw.cons (PolyRaw.pair (PolyRaw.natAdd hG (PolyRaw.const 1)) hV) <|
      PolyRaw.cons (PolyRaw.pair (PolyRaw.natAdd hG (PolyRaw.const 2)) hV) <|
      PolyRaw.singleton (PolyRaw.pair (PolyRaw.natAdd hG (PolyRaw.const 3)) hV)
  exact PolyRaw.listFlatMap (h := fun p : CNF × ℕ => List.range (220 * (3 * p.1.length)))
    (f := fun p a => [(53 * (1302 * p.1.length), p.2 * (1302 * p.1.length) + a),
        (53 * (1302 * p.1.length) + 1, p.2 * (1302 * p.1.length) + a),
        (53 * (1302 * p.1.length) + 2, p.2 * (1302 * p.1.length) + a),
        (53 * (1302 * p.1.length) + 3, p.2 * (1302 * p.1.length) + a)])
    (PolyRaw.fst.comp polyRaw_rangeA) hf

private theorem polyRaw_edges : PolyRaw edges := by
  have hA := polyRaw_partA
  have hL := polyRaw_partL
  have hG := polyRaw_partG
  exact (PolyRaw.listFlatMap (h := fun _ : CNF => List.range 53)
    (f := fun φ c => ((occList φ).flatMap fun q =>
        occEdges (c * (1302 * φ.length)) (3 * φ.length) q.1 q.2.1 q.2.2) ++
      ((occs φ).flatMap fun x => (occs φ).flatMap fun y =>
        if follows (occs φ) x y then [(c * (1302 * φ.length) + 3 * x.2 + 2,
          c * (1302 * φ.length) + 220 * (3 * φ.length) + 3 * y.2)] else []) ++
      ((List.range (220 * (3 * φ.length))).flatMap fun a =>
        [(53 * (1302 * φ.length), c * (1302 * φ.length) + a),
          (53 * (1302 * φ.length) + 1, c * (1302 * φ.length) + a),
          (53 * (1302 * φ.length) + 2, c * (1302 * φ.length) + a),
          (53 * (1302 * φ.length) + 3, c * (1302 * φ.length) + a)]))
    (PolyRaw.const _) (PolyRaw.append (PolyRaw.append hA hL) hG)).congr fun φ => by
    simp only [edges]

/-- The emitted instance is computed in polynomial time. -/
theorem polyRaw_emit : PolyRaw emit := by
  have hbad : PolyRaw fun q : MonotoneThreeSatInstance × CNFClause => badClause q.1.1 q.2 := by
    have hc : PolyRaw fun q : MonotoneThreeSatInstance × CNFClause => q.2 := PolyRaw.snd
    have hvar : PolyRaw fun r : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) =>
        !decide (r.2.1 < r.1.1.1) :=
      PolyRaw.boolOp (fun a _ => !a) ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp PolyRaw.natLt)
        ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp PolyRaw.natLt)
    have hsgn : PolyRaw fun r : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => r.2.2 :=
      PolyRaw.snd.comp PolyRaw.snd
    have pos {f : MonotoneThreeSatInstance × CNFClause → ℕ} (hf : PolyRaw f) :
        PolyRaw fun q => decide (0 < f q) := (PolyRaw.pair (PolyRaw.const 0) hf).comp PolyRaw.natLt
    have c1 := pos (polyRaw_countP (t := fun q (l : ℕ × Bool) => !decide (l.1 < q.1.1)) hc hvar)
    have c2 := pos (polyRaw_countP (t := fun _ (l : ℕ × Bool) => l.2) hc hsgn)
    have c3 := pos (polyRaw_countP (t := fun _ (l : ℕ × Bool) => !l.2) hc
      (PolyRaw.boolOp (fun a _ => !a) hsgn hsgn))
    have h3 := (PolyRaw.pair (hc.comp PolyRaw.length) (PolyRaw.const 3)).comp PolyRaw.natEq
    exact (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (fun a b => !a || b) h3 c1)
      (PolyRaw.boolOp (· && ·) c2 c3)).congr fun q => rfl
  have hgood := (PolyRaw.pair (polyRaw_countP (xs := fun i : MonotoneThreeSatInstance => i.2)
    (t := fun i c => badClause i.1 c) PolyRaw.snd hbad) (PolyRaw.const 0)).comp PolyRaw.natEq
  have hφ : PolyRaw fun i : MonotoneThreeSatInstance => i.2 := PolyRaw.snd
  exact (PolyRaw.ite hgood (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 53)
    (PolyRaw.natMul (PolyRaw.const 1302) (hφ.comp PolyRaw.length))) (PolyRaw.const 4))
    (hφ.comp polyRaw_edges)) (PolyRaw.const (1, [(0, 0)]))).congr fun i => by
      simp only [emit, size, decide_eq_true_eq]

end Internal.Reduction

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
