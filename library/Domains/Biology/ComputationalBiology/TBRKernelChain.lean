/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelConv
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith

/-!
# Detecting common chains

A polynomial-time list program searches the canonical splits of two trees for four
taxa forming a chain of both trees.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

/-! ### The programs -/

/- Insert `a` into an increasing list. -/
def insL (a : ℕ) (S : List ℕ) : List ℕ :=
  (S.flatMap fun z => if decide (z < a) then [z] else []) ++
    a :: (S.flatMap fun z => if decide (a < z) then [z] else [])

/- A listed set of taxa (out of `m`) that is nonempty and proper is one of the listed splits. -/
def okL (m : ℕ) (l : List (List ℕ)) (S : List ℕ) : Bool :=
  decide (S.length = 0) || decide (S.length = m) || memL S l

/- `[a₁, a₂, a₃, a₄]` is a chain with side `L` for the splits `l` (out of `m` taxa). -/
def chainAt (m : ℕ) (l : List (List ℕ)) (L : List ℕ) (a₁ a₂ a₃ a₄ : ℕ) : Bool :=
  decide (a₁ < m) && decide (a₂ < m) && decide (a₃ < m) && decide (a₄ < m) &&
  !(decide (a₁ = a₂)) && !(decide (a₁ = a₃)) && !(decide (a₁ = a₄)) &&
  !(decide (a₂ = a₃)) && !(decide (a₂ = a₄)) && !(decide (a₃ = a₄)) &&
  !(memN a₁ L) && !(memN a₂ L) && !(memN a₃ L) && !(memN a₄ L) &&
  okL m l L && okL m l (insL a₁ L) && okL m l (insL a₂ (insL a₁ L)) &&
  okL m l (insL a₃ (insL a₂ (insL a₁ L))) && okL m l (insL a₄ (insL a₃ (insL a₂ (insL a₁ L))))

/- `[a₁, a₂, a₃, a₄]` is a chain for the splits `l`, with the empty side or a listed one. -/
def chainOK (m : ℕ) (l : List (List ℕ)) (a₁ a₂ a₃ a₄ : ℕ) : Bool :=
  chainAt m l [] a₁ a₂ a₃ a₄ ||
    decide (0 < (l.flatMap fun L => if chainAt m l L a₁ a₂ a₃ a₄ then [true] else []).length)

/- All quadruples of members of `R`. -/
def quads (R : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  R.flatMap fun a => R.flatMap fun b => R.flatMap fun c => R.map fun d => (a, b, c, d)

/- The quadruple `q` is a chain of both lists of splits. -/
def chainTest (p : (ℕ × List (List ℕ) × List (List ℕ)) × (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  chainOK p.1.1 p.1.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 &&
    chainOK p.1.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

/- The last taxa of the common four-taxon chains of `l` and `l'`, the first one only. -/
def chainXs (m : ℕ) (l l' : List (List ℕ)) : List ℕ :=
  ((quads (List.range (l.length + 1))).flatMap fun q =>
    if chainTest ((m, l, l'), q) then [q.2.2.2] else []).take 1

/- Delete the taxon listed in `xs` (if any) from a split instance. -/
def delStep (xs : List ℕ) (s : ℕ × List (List ℕ) × List (List ℕ) × ℕ) :
    Bool × (ℕ × List (List ℕ) × List (List ℕ) × ℕ) :=
  if decide (xs.length = 0) then (false, s) else
    (true, (s.1 - 1, xs.flatMap fun x => delSplits s.1 x s.2.1,
      xs.flatMap fun x => delSplits s.1 x s.2.2.1, s.2.2.2))

/- The chain step on split instances. -/
def chainStep (s : ℕ × List (List ℕ) × List (List ℕ) × ℕ) :
    Bool × (ℕ × List (List ℕ) × List (List ℕ) × ℕ) :=
  delStep (chainXs s.1 s.2.1 s.2.2.1) s

/-! ### Their running time -/

theorem polyRaw_insL : PolyRaw (fun p : ℕ × List ℕ => insL p.1 p.2) := by
  have hlt : PolyRaw (fun q : (ℕ × List ℕ) × ℕ => if decide (q.2 < q.1.1) then [q.2] else []) :=
    PolyRaw.ite (PolyRaw.comp (f := fun q : (ℕ × List ℕ) × ℕ => (q.2, q.1.1))
        (g := fun r : ℕ × ℕ => decide (r.1 < r.2))
        (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.fst)) PolyRaw.natLt)
      (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil
  have hgt : PolyRaw (fun q : (ℕ × List ℕ) × ℕ => if decide (q.1.1 < q.2) then [q.2] else []) :=
    PolyRaw.ite (PolyRaw.comp (f := fun q : (ℕ × List ℕ) × ℕ => (q.1.1, q.2))
        (g := fun r : ℕ × ℕ => decide (r.1 < r.2))
        (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd) PolyRaw.natLt)
      (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil
  exact (PolyRaw.append
    (PolyRaw.listFlatMap (h := fun p : ℕ × List ℕ => p.2)
      (f := fun p z => if decide (z < p.1) then [z] else []) PolyRaw.snd hlt)
    (PolyRaw.cons PolyRaw.fst (PolyRaw.listFlatMap (h := fun p : ℕ × List ℕ => p.2)
      (f := fun p z => if decide (p.1 < z) then [z] else []) PolyRaw.snd hgt))).congr
    fun p => rfl

theorem polyRaw_okL : PolyRaw (fun p : (ℕ × List (List ℕ)) × List ℕ => okL p.1.1 p.1.2 p.2) := by
  have hlen : PolyRaw (fun p : (ℕ × List (List ℕ)) × List ℕ => p.2.length) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.length
  exact (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·)
    (PolyRaw.comp (g := fun r : ℕ × ℕ => decide (r.1 = r.2))
      (PolyRaw.pair hlen (PolyRaw.const 0)) PolyRaw.natEq)
    (PolyRaw.comp (g := fun r : ℕ × ℕ => decide (r.1 = r.2))
      (PolyRaw.pair hlen (PolyRaw.comp PolyRaw.fst PolyRaw.fst)) PolyRaw.natEq))
    (PolyRaw.comp (f := fun p : (ℕ × List (List ℕ)) × List ℕ => (p.2, p.1.2))
      (g := fun r : List ℕ × List (List ℕ) => memL r.1 r.2)
      (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) polyRaw_memL)).congr
    fun p => rfl

/- Arguments of `chainAt`. -/
abbrev CArg := (ℕ × List (List ℕ)) × List ℕ × ℕ × ℕ × ℕ × ℕ

theorem polyRaw_chainAt :
    PolyRaw (fun p : CArg => chainAt p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2) := by
  have hm : PolyRaw (fun p : CArg => p.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hL : PolyRaw (fun p : CArg => p.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have h1 : PolyRaw (fun p : CArg => p.2.2.1) :=
    PolyRaw.comp (f := fun p : CArg => p.2.2) (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have h2 : PolyRaw (fun p : CArg => p.2.2.2.1) :=
    PolyRaw.comp (f := fun p : CArg => p.2.2.2)
      (PolyRaw.comp (f := fun p : CArg => p.2.2) (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
        PolyRaw.snd) PolyRaw.fst
  have h3 : PolyRaw (fun p : CArg => p.2.2.2.2.1) :=
    PolyRaw.comp (f := fun p : CArg => p.2.2.2.2)
      (PolyRaw.comp (f := fun p : CArg => p.2.2.2)
        (PolyRaw.comp (f := fun p : CArg => p.2.2) (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
          PolyRaw.snd) PolyRaw.snd) PolyRaw.fst
  have h4 : PolyRaw (fun p : CArg => p.2.2.2.2.2) :=
    PolyRaw.comp (f := fun p : CArg => p.2.2.2.2)
      (PolyRaw.comp (f := fun p : CArg => p.2.2.2)
        (PolyRaw.comp (f := fun p : CArg => p.2.2) (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
          PolyRaw.snd) PolyRaw.snd) PolyRaw.snd
  have lt : ∀ {a b : CArg → ℕ}, PolyRaw a → PolyRaw b → PolyRaw (fun p => decide (a p < b p)) :=
    fun ha hb => PolyRaw.comp (g := fun r : ℕ × ℕ => decide (r.1 < r.2)) (PolyRaw.pair ha hb)
      PolyRaw.natLt
  have ne : ∀ {a b : CArg → ℕ}, PolyRaw a → PolyRaw b → PolyRaw (fun p => !(decide (a p = b p))) :=
    fun ha hb => PolyRaw.boolOp (fun x _ => !x) (PolyRaw.comp
      (g := fun r : ℕ × ℕ => decide (r.1 = r.2)) (PolyRaw.pair ha hb) PolyRaw.natEq)
      (PolyRaw.const true)
  have nm : ∀ {a : CArg → ℕ}, PolyRaw a → PolyRaw (fun p => !(memN (a p) p.2.1)) :=
    fun ha => PolyRaw.boolOp (fun x _ => !x) (PolyRaw.comp
      (g := fun r : ℕ × List ℕ => memN r.1 r.2) (PolyRaw.pair ha hL) polyRaw_memN)
      (PolyRaw.const true)
  have ins : ∀ {a : CArg → ℕ} {S : CArg → List ℕ}, PolyRaw a → PolyRaw S →
      PolyRaw (fun p => insL (a p) (S p)) := fun ha hS =>
    PolyRaw.comp (g := fun r : ℕ × List ℕ => insL r.1 r.2) (PolyRaw.pair ha hS) polyRaw_insL
  have ok : ∀ {S : CArg → List ℕ}, PolyRaw S → PolyRaw (fun p => okL p.1.1 p.1.2 (S p)) :=
    fun {S} hS => PolyRaw.comp (f := fun p : CArg => (p.1, S p))
      (g := fun r : (ℕ × List (List ℕ)) × List ℕ => okL r.1.1 r.1.2 r.2)
      (PolyRaw.pair PolyRaw.fst hS) polyRaw_okL
  have hS1 := ins h1 hL
  have hS2 := ins h2 hS1
  have hS3 := ins h3 hS2
  have hS4 := ins h4 hS3
  have and : ∀ {a b : CArg → Bool}, PolyRaw a → PolyRaw b → PolyRaw (fun p => a p && b p) :=
    fun ha hb => PolyRaw.boolOp (· && ·) ha hb
  exact (and (and (and (and (and (and (and (and (and (and (and (and (and (and (and (and (and
    (and (lt h1 hm) (lt h2 hm)) (lt h3 hm)) (lt h4 hm)) (ne h1 h2)) (ne h1 h3)) (ne h1 h4))
    (ne h2 h3)) (ne h2 h4)) (ne h3 h4)) (nm h1)) (nm h2)) (nm h3)) (nm h4)) (ok hL)) (ok hS1))
    (ok hS2)) (ok hS3)) (ok hS4)).congr fun p => rfl

theorem polyRaw_chainOK : PolyRaw (fun p : (ℕ × List (List ℕ)) × ℕ × ℕ × ℕ × ℕ =>
    chainOK p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have h0 : PolyRaw (fun p : (ℕ × List (List ℕ)) × ℕ × ℕ × ℕ × ℕ =>
      chainAt p.1.1 p.1.2 [] p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
    PolyRaw.comp (f := fun p : (ℕ × List (List ℕ)) × ℕ × ℕ × ℕ × ℕ => (p.1, ([] : List ℕ), p.2))
      (g := fun p : CArg => chainAt p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2)
      (PolyRaw.pair PolyRaw.fst (PolyRaw.pair (PolyRaw.const []) PolyRaw.snd)) polyRaw_chainAt
  have hf : PolyRaw (fun q : ((ℕ × List (List ℕ)) × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      if chainAt q.1.1.1 q.1.1.2 q.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 then [true]
        else ([] : List Bool)) :=
    PolyRaw.ite (PolyRaw.comp
        (f := fun q : ((ℕ × List (List ℕ)) × ℕ × ℕ × ℕ × ℕ) × List ℕ => (q.1.1, q.2, q.1.2))
        (g := fun p : CArg => chainAt p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          p.2.2.2.2.2)
        (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
          (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd))) polyRaw_chainAt)
      (PolyRaw.singleton (PolyRaw.const true)) PolyRaw.nil
  have hany : PolyRaw (fun p : (ℕ × List (List ℕ)) × ℕ × ℕ × ℕ × ℕ =>
      decide (0 < (p.1.2.flatMap fun L => if chainAt p.1.1 p.1.2 L p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2 then [true] else ([] : List Bool)).length)) :=
    PolyRaw.comp (g := fun r : ℕ × ℕ => decide (r.1 < r.2)) (PolyRaw.pair (PolyRaw.const 0)
      (PolyRaw.comp (PolyRaw.listFlatMap
        (h := fun p : (ℕ × List (List ℕ)) × ℕ × ℕ × ℕ × ℕ => p.1.2)
        (f := fun p L => if chainAt p.1.1 p.1.2 L p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 then [true]
          else []) (PolyRaw.comp PolyRaw.fst PolyRaw.snd) hf) PolyRaw.length)) PolyRaw.natLt
  exact (PolyRaw.boolOp (· || ·) h0 hany).congr fun p => rfl

theorem polyRaw_quads : PolyRaw quads := by
  have hd : PolyRaw (fun p : ((List ℕ × ℕ) × ℕ) × ℕ =>
      p.1.1.1.map fun d => (p.1.1.2, p.1.2, p.2, d)) :=
    PolyRaw.listMap (h := fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.1.1.1)
      (f := fun p d => (p.1.1.2, p.1.2, p.2, d))
      (PolyRaw.comp (f := fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.1.1)
        (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.fst)
      (PolyRaw.pair (PolyRaw.comp (f := fun q : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1)
          (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.fst) PolyRaw.snd)
        (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd)
          (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)))
  have hc : PolyRaw (fun p : (List ℕ × ℕ) × ℕ =>
      p.1.1.flatMap fun c => p.1.1.map fun d => (p.1.2, p.2, c, d)) :=
    (PolyRaw.listFlatMap (h := fun p : (List ℕ × ℕ) × ℕ => p.1.1)
      (f := fun p c => p.1.1.map fun d => (p.1.2, p.2, c, d))
      (PolyRaw.comp PolyRaw.fst PolyRaw.fst) hd).congr fun p => rfl
  have hb : PolyRaw (fun p : List ℕ × ℕ =>
      p.1.flatMap fun b => p.1.flatMap fun c => p.1.map fun d => (p.2, b, c, d)) :=
    (PolyRaw.listFlatMap (h := fun p : List ℕ × ℕ => p.1)
      (f := fun p b => p.1.flatMap fun c => p.1.map fun d => (p.2, b, c, d))
      PolyRaw.fst hc).congr fun p => rfl
  exact (PolyRaw.listFlatMap (h := fun R : List ℕ => R)
    (f := fun R a => R.flatMap fun b => R.flatMap fun c => R.map fun d => (a, b, c, d))
    PolyRaw.id hb).congr fun R => rfl

theorem polyRaw_chainTest : PolyRaw chainTest := by
  have hok : ∀ {L : ℕ × List (List ℕ) × List (List ℕ) → List (List ℕ)}, PolyRaw L →
      PolyRaw (fun q : (ℕ × List (List ℕ) × List (List ℕ)) × (ℕ × ℕ × ℕ × ℕ) =>
        chainOK q.1.1 (L q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := fun {L} hL =>
    PolyRaw.comp
      (f := fun q : (ℕ × List (List ℕ) × List (List ℕ)) × (ℕ × ℕ × ℕ × ℕ) => ((q.1.1, L q.1), q.2))
      (g := fun p : (ℕ × List (List ℕ)) × ℕ × ℕ × ℕ × ℕ =>
        chainOK p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (PolyRaw.pair (PolyRaw.pair
        (PolyRaw.comp (f := fun q : (ℕ × List (List ℕ) × List (List ℕ)) × (ℕ × ℕ × ℕ × ℕ) => q.1)
          (g := fun r : ℕ × List (List ℕ) × List (List ℕ) => r.1) PolyRaw.fst PolyRaw.fst)
        (PolyRaw.comp (f := fun q : (ℕ × List (List ℕ) × List (List ℕ)) × (ℕ × ℕ × ℕ × ℕ) => q.1)
          (g := L) PolyRaw.fst hL)) PolyRaw.snd) polyRaw_chainOK
  have h1 : PolyRaw (fun r : ℕ × List (List ℕ) × List (List ℕ) => r.2.1) :=
    PolyRaw.comp (f := fun r : ℕ × List (List ℕ) × List (List ℕ) => r.2)
      (g := fun x : List (List ℕ) × List (List ℕ) => x.1) PolyRaw.snd PolyRaw.fst
  have h2 : PolyRaw (fun r : ℕ × List (List ℕ) × List (List ℕ) => r.2.2) :=
    PolyRaw.comp (f := fun r : ℕ × List (List ℕ) × List (List ℕ) => r.2)
      (g := fun x : List (List ℕ) × List (List ℕ) => x.2) PolyRaw.snd PolyRaw.snd
  exact (PolyRaw.boolOp (· && ·) (hok h1) (hok h2)).congr fun p => rfl

theorem polyRaw_chainXs :
    PolyRaw (fun p : ℕ × List (List ℕ) × List (List ℕ) => chainXs p.1 p.2.1 p.2.2) := by
  have hR : PolyRaw (fun p : ℕ × List (List ℕ) × List (List ℕ) => List.range (p.2.1.length + 1)) :=
    (PolyRaw.comp (f := fun p : ℕ × List (List ℕ) × List (List ℕ) => ([] : List ℕ) :: p.2.1)
      (g := fun L : List (List ℕ) => List.range L.length)
      (PolyRaw.cons (PolyRaw.const []) (PolyRaw.comp (f := fun p : ℕ × List (List ℕ) ×
        List (List ℕ) => p.2) (g := fun x : List (List ℕ) × List (List ℕ) => x.1)
        PolyRaw.snd PolyRaw.fst))
      PolyRaw.rangeLength).congr fun p => by simp
  have hQ : PolyRaw (fun p : ℕ × List (List ℕ) × List (List ℕ) =>
      quads (List.range (p.2.1.length + 1))) :=
    PolyRaw.comp (f := fun p : ℕ × List (List ℕ) × List (List ℕ) => List.range (p.2.1.length + 1))
      (g := quads) hR polyRaw_quads
  have h4 : PolyRaw (fun q : (ℕ × List (List ℕ) × List (List ℕ)) × (ℕ × ℕ × ℕ × ℕ) =>
      [q.2.2.2.2]) :=
    PolyRaw.singleton (PolyRaw.comp
      (f := fun q : (ℕ × List (List ℕ) × List (List ℕ)) × (ℕ × ℕ × ℕ × ℕ) => q.2)
      (g := fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.2) PolyRaw.snd
      (PolyRaw.comp (f := fun r : ℕ × ℕ × ℕ × ℕ => r.2) (g := fun r : ℕ × ℕ × ℕ => r.2.2)
        PolyRaw.snd (PolyRaw.comp (f := fun r : ℕ × ℕ × ℕ => r.2) (g := fun r : ℕ × ℕ => r.2)
          PolyRaw.snd PolyRaw.snd)))
  have hfl : PolyRaw (fun p : ℕ × List (List ℕ) × List (List ℕ) =>
      (quads (List.range (p.2.1.length + 1))).flatMap fun q =>
        if chainTest (p, q) then [q.2.2.2] else []) :=
    PolyRaw.listFlatMap (h := fun p : ℕ × List (List ℕ) × List (List ℕ) =>
        quads (List.range (p.2.1.length + 1)))
      (f := fun p q => if chainTest (p, q) then [q.2.2.2] else []) hQ
      (PolyRaw.ite polyRaw_chainTest h4 PolyRaw.nil)
  exact (PolyRaw.comp (g := fun L : List ℕ => L.take 1) hfl polyRaw_take_one).congr fun p => rfl

theorem polyRaw_delStep_s :
    PolyRaw (fun p : List ℕ × SI => delStep p.1 p.2) := by
  have hs : PolyRaw (fun p : List ℕ × SI => p.2) := PolyRaw.snd
  have hdel : ∀ {j : SI → List (List ℕ)}, PolyRaw j →
      PolyRaw (fun p : List ℕ × SI => p.1.flatMap fun x => delSplits p.2.1 x (j p.2)) :=
    fun {j} hj => PolyRaw.listFlatMap (h := fun p : List ℕ × SI => p.1)
      (f := fun p x => delSplits p.2.1 x (j p.2)) PolyRaw.fst
      (PolyRaw.comp (f := fun q : (List ℕ × SI) × ℕ => (q.1.2.1, q.2, j q.1.2))
        (g := fun r : ℕ × ℕ × List (List ℕ) => delSplits r.1 r.2.1 r.2.2)
        (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst)
          (PolyRaw.pair PolyRaw.snd (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) hj)))
        polyRaw_delSplits)
  have hm1 : PolyRaw (fun p : List ℕ × SI => p.2.1 - 1) :=
    PolyRaw.comp (f := fun p : List ℕ × SI => (p.2.1, 1)) (g := fun r : ℕ × ℕ => r.1 - r.2)
      (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst) (PolyRaw.const 1))
      BinaryNatArith.natSub_raw
  exact (PolyRaw.ite (PolyRaw.comp (g := fun r : ℕ × ℕ => decide (r.1 = r.2))
      (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.length) (PolyRaw.const 0)) PolyRaw.natEq)
    (PolyRaw.pair (PolyRaw.const false) hs)
    (PolyRaw.pair (PolyRaw.const true) (PolyRaw.pair hm1 (PolyRaw.pair (hdel polyRaw_s21)
      (PolyRaw.pair (hdel polyRaw_s221) (PolyRaw.comp PolyRaw.snd polyRaw_s222)))))).congr
    fun p => rfl

theorem polyRaw_chainStep : PolyRaw chainStep :=
  (PolyRaw.comp (f := fun s : SI => (chainXs s.1 s.2.1 s.2.2.1, s))
    (g := fun p : List ℕ × SI => delStep p.1 p.2)
    (PolyRaw.pair (PolyRaw.comp (f := fun s : SI => (s.1, s.2.1, s.2.2.1))
      (g := fun p : ℕ × List (List ℕ) × List (List ℕ) => chainXs p.1 p.2.1 p.2.2)
      (PolyRaw.pair PolyRaw.fst (PolyRaw.pair polyRaw_s21 polyRaw_s221)) polyRaw_chainXs)
      PolyRaw.id) polyRaw_delStep_s).congr fun _ => rfl

theorem length_chainXs_le (m : ℕ) (l l' : List (List ℕ)) : (chainXs m l l').length ≤ 1 := by
  unfold chainXs
  exact (List.length_take_le _ _).trans (by simp)

theorem len_delStep_le {xs : List ℕ} (hxs : xs.length ≤ 1) (s : SI) :
    (bitEncode (delStep xs s).2).length ≤ (bitEncode s).length := by
  obtain ⟨m, l, l', k⟩ := s
  unfold delStep
  split_ifs
  · exact le_rfl
  · simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have h1 := len_flatMap_le_of_length_le_one hxs (fun x => delSplits m x l) _
      (fun x _ => len_delSplits_le m x l)
    have h2 := len_flatMap_le_of_length_le_one hxs (fun x => delSplits m x l') _
      (fun x _ => len_delSplits_le m x l')
    have h3 := Nat.size_le_size (Nat.sub_le m 1)
    omega

end WantedExt.Biology.TBRKernelWanted.Kernel
