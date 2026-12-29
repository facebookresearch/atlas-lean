/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.MetabelianConjugacy.IntegralUnitsComplete

/-!
# Recognising independent integral units

For a fixed duplicate-free list over a finite, primitively codable variable type, the coded
families giving multiplicatively independent units integral with integral inverses on that
list are recursively enumerable (`integral_RE_proof`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal

noncomputable section

open FreeAbelianGroup (of)

variable {A M G I J : Type} [CommGroup A] [AddCommGroup M] [Group G]

namespace OrbitReduction

open PolynomialSearch

variable {B : Type} [AddCommGroup B] [Module (Pol I) B]

variable {s t : List I} {x y z : B}

variable (K : Submodule (Pol I) (Row I J))

namespace ExtraVariable

variable {D : Type} [AddCommGroup D] [Module (Pol (Option I)) D]

variable {D' : Type} [AddCommGroup D'] [Module (Pol I) D']

namespace Eliminate

variable {R E H : Type} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup H] [Module R H]

variable (T : Module.End R E) (U : Submodule R E)

variable [DecidableEq I]

section Ann

variable {V D : Type} [AddCommGroup V] [Module (Pol I) V]

namespace Separation
open Rank

variable {D : Type} [CommRing D]

variable [Finite I] [Primcodable I]

variable {Z : Type} [Primcodable Z]

open MathlibExt.GroupTheory.MetabelianConjugacy.Internal.RatCode
open MathlibExt.GroupTheory.MetabelianConjugacy.Internal.UnitIndependence

section PrimrecEval

open Primrec

private theorem primrec_lookupM : Primrec₂ (lookupM (I := I)) := by
  unfold lookupM
  exact (option_getD.comp (listLookup.comp snd fst) (const [])).to₂

private theorem primrec_evWord : Primrec fun x : (ℕ × List (I × Mc))
    × List I => evWord x.1.1 x.1.2 x.2 := by
  unfold evWord
  have hstep : Primrec₂ fun (x : (ℕ × List (I × Mc)) × List I) (p : I × Mc) =>
      mmul x.1.1 (lookupM x.1.2 p.1) p.2 :=
    (primrec_mmul.comp ((fst.comp (fst.comp fst)).pair
      ((primrec_lookupM.comp (snd.comp (fst.comp fst)) (fst.comp snd)).pair (snd.comp snd)))).of_eq
      fun _ => rfl
  exact list_foldr snd (primrec_mone.comp (fst.comp fst)) hstep

private theorem primrec_evCode : Primrec fun x : (ℕ × List (I × Mc)) × Scalar I =>
    evCode x.1.1 x.1.2 x.2 := by
  unfold evCode
  have hw : Primrec fun q : ((ℕ × List (I × Mc)) × Scalar I) × (List I × Unit × Bool) × Mc =>
      evWord q.1.1.1 q.1.1.2 q.2.1.1 :=
    (primrec_evWord.comp ((fst.comp fst).pair (fst.comp (fst.comp snd)))).of_eq fun _ => rfl
  have hneg : Primrec fun q : ((ℕ × List (I × Mc)) × Scalar I) × (List I × Unit × Bool) × Mc =>
      mneg q.1.1.1 (evWord q.1.1.1 q.1.1.2 q.2.1.1) :=
    (primrec_mneg.comp ((fst.comp (fst.comp fst)).pair hw)).of_eq fun _ => rfl
  have hc : Primrec fun q : ((ℕ × List (I × Mc)) × Scalar I) × (List I × Unit × Bool) × Mc =>
      cond q.2.1.2.2 (evWord q.1.1.1 q.1.1.2 q.2.1.1) (mneg q.1.1.1
          (evWord q.1.1.1 q.1.1.2 q.2.1.1)) :=
    Primrec.cond (snd.comp (snd.comp (fst.comp snd))) hw hneg
  have hstep : Primrec₂ fun (x : (ℕ × List (I × Mc)) × Scalar I) (p : (List I × Unit × Bool)
      × Mc) =>
      madd x.1.1 (cond p.1.2.2 (evWord x.1.1 x.1.2 p.1.1) (mneg x.1.1 (evWord x.1.1 x.1.2 p.1.1)))
        p.2 :=
    (primrec_madd.comp ((fst.comp (fst.comp fst)).pair (hc.pair (snd.comp snd)))).of_eq
      fun _ => rfl
  exact list_foldr snd (primrec_mzero.comp (fst.comp fst)) hstep

private theorem primrec_wsOf (s : List I) : Primrec fun z : Family I × CC I => wsOf s z.1 z.2 := by
  unfold wsOf
  have hin : Primrec₂ fun (z : Family I × CC I) (i : I) =>
      evCode z.2.1.1 z.2.1.2 (codeAt z.1.2 i) :=
    (primrec_evCode.comp (((fst.comp (fst.comp (snd.comp fst))).pair
      (snd.comp (fst.comp (snd.comp fst)))).pair
      (at_rec.comp (snd.comp (fst.comp fst)) snd))).of_eq fun _ => rfl
  exact list_map (const s) hin

end PrimrecEval

section ChkRE

open Primrec

private theorem re_of_pp {α : Type} [Primcodable α] {p : α → Prop} (h : PrimrecPred p) : REPred p :=
  (PrimrecPred.computablePred h).to_re

private theorem re_meq {α : Type} [Primcodable α] {D : α → ℕ} {A B : α → Mc} (hD : Primrec D)
    (hA : Primrec A) (hB : Primrec B) : REPred fun a => meq (D a) (A a) (B a) :=
  re_of_pp (primrec_meq.comp (hD.pair hA) hB)

private theorem re_qeq {α : Type} [Primcodable α] {A B : α → Qc} (hA : Primrec A) (hB : Primrec B) :
    REPred fun a => qeq (A a) (B a) :=
  re_of_pp (primrec_qeq.comp hA hB)

private theorem re_qle {α : Type} [Primcodable α] {A B : α → Qc} (hA : Primrec A) (hB : Primrec B) :
    REPred fun a => qle (A a) (B a) :=
  re_of_pp (primrec_qle.comp hA hB)

private theorem re_qlt {α : Type} [Primcodable α] {A B : α → Qc} (hA : Primrec A) (hB : Primrec B) :
    REPred fun a => qlt (A a) (B a) :=
  re_of_pp (primrec_qlt.comp hA hB)

private theorem re_all {α β : Type} [Primcodable α] [Primcodable β] {R : α → β → Prop}
    (hR : REPred fun p : α × β => R p.1 p.2) {c : α → List β} (hc : Primrec c) :
    REPred fun a => ∀ b ∈ c a, R a b :=
  MetaMathlibExt.REPred.forall_mem hR hc

private theorem primrec_mmul' {α : Type} [Primcodable α] {D : α → ℕ} {A B : α → Mc} (hD : Primrec D)
    (hA : Primrec A) (hB : Primrec B) : Primrec fun a => mmul (D a) (A a) (B a) :=
  (primrec_mmul.comp (hD.pair (hA.pair hB))).of_eq fun _ => rfl

private theorem primrec_getD' {α β : Type} [Primcodable α] [Primcodable β] (d : β) {l : α → List β}
    {k : α → ℕ} (hl : Primrec l) (hk : Primrec k) : Primrec fun a => (l a).getD (k a) d :=
  (list_getD d).comp hl hk

/-- The context of the check: a family and a certificate code. -/
private abbrev Ctx (I : Type) := Family I × CC I

/-- The encoding of contexts. -/
private instance instPrimcodableCtx : Primcodable (Ctx I) := inferInstance

/-- The encoding of polynomial codes. -/
private instance instPrimcodableScalar : Primcodable (Scalar I) := inferInstance

/-- The encoding of a pair consisting of an index and a matrix code. -/
private instance instPrimcodableIMc : Primcodable (I × Mc) := inferInstance

section Acc

variable {β : Type} [Primcodable β]

private theorem pD {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.1.1 :=
  fst.comp (fst.comp (snd.comp hf))
private theorem pX {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.1.2 :=
  snd.comp (fst.comp (snd.comp hf))
private theorem pWinv {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.2.1.1 :=
  fst.comp (fst.comp (snd.comp (snd.comp hf)))
private theorem pzs {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.2.1.2.1 :=
  fst.comp (snd.comp (fst.comp (snd.comp (snd.comp hf))))
private theorem pLs {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.2.1.2.2.1 :=
  fst.comp (snd.comp (snd.comp (fst.comp (snd.comp (snd.comp hf)))))
private theorem pφs {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.2.1.2.2.2.1 :=
  fst.comp (snd.comp (snd.comp (snd.comp (fst.comp (snd.comp (snd.comp hf))))))
private theorem pN {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.2.1.2.2.2.2 :=
  snd.comp (snd.comp (snd.comp (snd.comp (fst.comp (snd.comp (snd.comp hf))))))
private theorem pys {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.2.2.1 :=
  fst.comp (snd.comp (snd.comp (snd.comp hf)))
private theorem pco {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.2.2.2.1 :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hf))))
private theorem pRs {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.2.2.2.2.1 :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hf)))))
private theorem pT {f : β → Ctx I} (hf : Primrec f) : Primrec fun b => (f b).2.2.2.2.2.2 :=
  snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hf)))))
private theorem pWs (s : List I) {f : β → Ctx I} (hf : Primrec f) :
    Primrec fun b => wsOf s (f b).1 (f b).2 :=
  (primrec_wsOf s).comp hf

end Acc

private theorem pmpow {β : Type} [Primcodable β] {D N : β → ℕ} {A : β → Mc} (hD : Primrec D)
    (hA : Primrec A)
    (hN : Primrec N) : Primrec fun b => mpow (D b) (A b) (N b) :=
  (primrec_mpow.comp ((hD.pair hA).pair hN)).of_eq fun _ => rfl

private theorem pmatE {β : Type} [Primcodable β] {D : β → ℕ} {W W' : β → List Mc} {e : β → List Zc}
    (hD : Primrec D) (hW : Primrec W) (hW' : Primrec W') (he : Primrec e) :
    Primrec fun b => matE (D b) (W b) (W' b) (e b) :=
  (primrec_matE.comp (hD.pair (hW.pair (hW'.pair he)))).of_eq fun _ => rfl

private theorem re_c1 : REPred fun z : Ctx I => ∀ a ∈ z.2.1.2, ∀ b ∈ z.2.1.2,
    meq z.2.1.1 (mmul z.2.1.1 a.2 b.2) (mmul z.2.1.1 b.2 a.2) := by
  have h0 : REPred fun q : (Ctx I × (I × Mc)) × (I × Mc) =>
      meq q.1.1.2.1.1 (mmul q.1.1.2.1.1 q.1.2.2 q.2.2) (mmul q.1.1.2.1.1 q.2.2 q.1.2.2) :=
    re_meq (pD (fst.comp fst))
      (primrec_mmul' (pD (fst.comp fst)) (snd.comp (snd.comp fst)) (snd.comp snd))
      (primrec_mmul' (pD (fst.comp fst)) (snd.comp snd) (snd.comp (snd.comp fst)))
  have h1 := re_all (R := fun (q : Ctx I × (I × Mc)) (b : I × Mc) =>
    meq q.1.2.1.1 (mmul q.1.2.1.1 q.2.2 b.2) (mmul q.1.2.1.1 b.2 q.2.2)) h0
    (c := fun q => q.1.2.1.2) (pX fst)
  exact re_all (R := fun (z : Ctx I) (a : I × Mc) => ∀ b ∈ z.2.1.2,
    meq z.2.1.1 (mmul z.2.1.1 a.2 b.2) (mmul z.2.1.1 b.2 a.2)) h1 (c := fun z => z.2.1.2)
    (pX Primrec.id)

private theorem re_c2 : REPred fun z : Ctx I => ∀ g ∈ z.1.1, meq z.2.1.1 (evCode z.2.1.1 z.2.1.2 g)
    (mzero z.2.1.1) := by
  have h0 : REPred fun q : Ctx I × Scalar I =>
      meq q.1.2.1.1 (evCode q.1.2.1.1 q.1.2.1.2 q.2) (mzero q.1.2.1.1) :=
    re_meq (pD fst) ((primrec_evCode.comp (((pD fst).pair (pX fst)).pair snd)).of_eq fun _ => rfl)
      (primrec_mzero.comp (pD fst))
  exact re_all (R := fun (z : Ctx I) (g : Scalar I) =>
    meq z.2.1.1 (evCode z.2.1.1 z.2.1.2 g) (mzero z.2.1.1)) h0 (c := fun z => z.1.1)
    (fst.comp fst)

private theorem re_c3 (s : List I) : REPred fun z : Ctx I => ∀ k ∈ List.range s.length,
    meq z.2.1.1 (mmul z.2.1.1 ((wsOf s z.1 z.2).getD k [])
        (z.2.2.1.1.getD k [])) (mone z.2.1.1) := by
  have h0 : REPred fun q : Ctx I × ℕ =>
      meq q.1.2.1.1 (mmul q.1.2.1.1 ((wsOf s q.1.1 q.1.2).getD q.2 []) (q.1.2.2.1.1.getD q.2 []))
        (mone q.1.2.1.1) :=
    re_meq (pD fst) (primrec_mmul' (pD fst) (primrec_getD' [] (pWs s fst) snd)
      (primrec_getD' [] (pWinv fst) snd)) (primrec_mone.comp (pD fst))
  exact re_all (R := fun (z : Ctx I) (k : ℕ) =>
    meq z.2.1.1 (mmul z.2.1.1 ((wsOf s z.1 z.2).getD k []) (z.2.2.1.1.getD k [])) (mone z.2.1.1))
    h0 (c := fun _ => List.range s.length) (const _)

private theorem re_c4 : REPred fun z : Ctx I => ∀ j ∈ List.range z.2.2.1.2.1.length,
    meq z.2.1.1 (mpow z.2.1.1 (z.2.2.1.2.2.1.getD j []) z.2.2.1.2.2.2.2) (mzero z.2.1.1) := by
  have h0 : REPred fun q : Ctx I × ℕ =>
      meq q.1.2.1.1 (mpow q.1.2.1.1 (q.1.2.2.1.2.2.1.getD q.2 []) q.1.2.2.1.2.2.2.2)
        (mzero q.1.2.1.1) :=
    re_meq (pD fst) (pmpow (pD fst) (primrec_getD' [] (pLs fst) snd) (pN fst))
      (primrec_mzero.comp (pD fst))
  exact re_all (R := fun (z : Ctx I) (j : ℕ) =>
    meq z.2.1.1 (mpow z.2.1.1 (z.2.2.1.2.2.1.getD j []) z.2.2.1.2.2.2.2) (mzero z.2.1.1)) h0
    (c := fun z => List.range z.2.2.1.2.1.length) (list_range.comp (list_length.comp
        (pzs Primrec.id)))

private theorem re_c5 (s : List I) : REPred fun z : Ctx I => ∀ j ∈ List.range z.2.2.1.2.1.length,
    meq z.2.1.1 (expM z.2.1.1 z.2.2.1.2.2.2.2 (z.2.2.1.2.2.1.getD j []))
      (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1 (z.2.2.1.2.1.getD j [])) := by
  have h0 : REPred fun q : Ctx I × ℕ =>
      meq q.1.2.1.1 (expM q.1.2.1.1 q.1.2.2.1.2.2.2.2 (q.1.2.2.1.2.2.1.getD q.2 []))
        (matE q.1.2.1.1 (wsOf s q.1.1 q.1.2) q.1.2.2.1.1 (q.1.2.2.1.2.1.getD q.2 [])) :=
    re_meq (pD fst)
      ((primrec_expM.comp (((pD fst).pair (pN fst)).pair (primrec_getD' [] (pLs fst) snd))).of_eq
        fun _ => rfl)
      (pmatE (pD fst) (pWs s fst) (pWinv fst) (primrec_getD' [] (pzs fst) snd))
  exact re_all (R := fun (z : Ctx I) (j : ℕ) =>
    meq z.2.1.1 (expM z.2.1.1 z.2.2.1.2.2.2.2 (z.2.2.1.2.2.1.getD j []))
      (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1 (z.2.2.1.2.1.getD j []))) h0
    (c := fun z => List.range z.2.2.1.2.1.length) (list_range.comp (list_length.comp
        (pzs Primrec.id)))

private theorem re_c6 : REPred fun z : Ctx I => ∀ j ∈ List.range z.2.2.1.2.1.length,
    ∀ j' ∈ List.range z.2.2.1.2.1.length,
    meq z.2.1.1 (mmul z.2.1.1 (z.2.2.1.2.2.1.getD j []) (z.2.2.1.2.2.1.getD j' []))
      (mmul z.2.1.1 (z.2.2.1.2.2.1.getD j' []) (z.2.2.1.2.2.1.getD j [])) := by
  have h0 : REPred fun q : (Ctx I × ℕ) × ℕ =>
      meq q.1.1.2.1.1 (mmul q.1.1.2.1.1 (q.1.1.2.2.1.2.2.1.getD q.1.2 [])
        (q.1.1.2.2.1.2.2.1.getD q.2 []))
        (mmul q.1.1.2.1.1 (q.1.1.2.2.1.2.2.1.getD q.2 []) (q.1.1.2.2.1.2.2.1.getD q.1.2 [])) :=
    re_meq (pD (fst.comp fst))
      (primrec_mmul' (pD (fst.comp fst)) (primrec_getD' [] (pLs (fst.comp fst)) (snd.comp fst))
        (primrec_getD' [] (pLs (fst.comp fst)) snd))
      (primrec_mmul' (pD (fst.comp fst)) (primrec_getD' [] (pLs (fst.comp fst)) snd)
        (primrec_getD' [] (pLs (fst.comp fst)) (snd.comp fst)))
  have h1 := re_all (R := fun (q : Ctx I × ℕ) (j' : ℕ) =>
    meq q.1.2.1.1 (mmul q.1.2.1.1 (q.1.2.2.1.2.2.1.getD q.2 []) (q.1.2.2.1.2.2.1.getD j' []))
      (mmul q.1.2.1.1 (q.1.2.2.1.2.2.1.getD j' []) (q.1.2.2.1.2.2.1.getD q.2 []))) h0
    (c := fun q => List.range q.1.2.2.1.2.1.length) (list_range.comp (list_length.comp (pzs fst)))
  exact re_all (R := fun (z : Ctx I) (j : ℕ) => ∀ j' ∈ List.range z.2.2.1.2.1.length,
    meq z.2.1.1 (mmul z.2.1.1 (z.2.2.1.2.2.1.getD j []) (z.2.2.1.2.2.1.getD j' []))
      (mmul z.2.1.1 (z.2.2.1.2.2.1.getD j' []) (z.2.2.1.2.2.1.getD j []))) h1
    (c := fun z => List.range z.2.2.1.2.1.length) (list_range.comp (list_length.comp
        (pzs Primrec.id)))

private theorem re_c7 : REPred fun z : Ctx I => ∀ a ∈ List.range z.2.2.1.2.1.length,
    ∀ b ∈ List.range z.2.2.1.2.1.length,
    qeq (pairM z.2.1.1 (z.2.2.1.2.2.2.1.getD a []) (z.2.2.1.2.2.1.getD b []))
      (if a = b then qone else qzero) := by
  have h0 : REPred fun q : (Ctx I × ℕ) × ℕ =>
      qeq (pairM q.1.1.2.1.1 (q.1.1.2.2.1.2.2.2.1.getD q.1.2 []) (q.1.1.2.2.1.2.2.1.getD q.2 []))
        (if q.1.2 = q.2 then qone else qzero) :=
    re_qeq ((primrec_pairM.comp ((pD (fst.comp fst)).pair
        ((primrec_getD' [] (pφs (fst.comp fst)) (snd.comp fst)).pair
          (primrec_getD' [] (pLs (fst.comp fst)) snd)))).of_eq fun _ => rfl)
      (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (const qone) (const qzero))
  have h1 := re_all (R := fun (q : Ctx I × ℕ) (b : ℕ) =>
    qeq (pairM q.1.2.1.1 (q.1.2.2.1.2.2.2.1.getD q.2 []) (q.1.2.2.1.2.2.1.getD b []))
      (if q.2 = b then qone else qzero)) h0
    (c := fun q => List.range q.1.2.2.1.2.1.length) (list_range.comp (list_length.comp (pzs fst)))
  exact re_all (R := fun (z : Ctx I) (a : ℕ) => ∀ b ∈ List.range z.2.2.1.2.1.length,
    qeq (pairM z.2.1.1 (z.2.2.1.2.2.2.1.getD a []) (z.2.2.1.2.2.1.getD b []))
      (if a = b then qone else qzero)) h1
    (c := fun z => List.range z.2.2.1.2.1.length) (list_range.comp (list_length.comp
        (pzs Primrec.id)))

/-- The value of a span combination at a coordinate. -/
private def spanVal (z : Ctx I) (k t : ℕ) : Qc :=
  qadd (qsum ((List.range z.2.2.1.2.1.length).map fun j =>
      qmul ((z.2.2.2.2.1.getD k ([], [])).1.getD j qzero) (qofZ ((z.2.2.1.2.1.getD j []).getD t (0,
          0)))))
    (qsum ((List.range z.2.2.2.1.length).map fun l =>
      qmul ((z.2.2.2.2.1.getD k ([], [])).2.getD l qzero) (qofZ ((z.2.2.2.1.getD l []).getD t (0,
          0)))))

private theorem primrec_spanVal : Primrec fun x : (Ctx I × ℕ) × ℕ => spanVal x.1.1 x.1.2 x.2 := by
  unfold spanVal
  have hco : Primrec fun x : (Ctx I × ℕ) × ℕ => x.1.1.2.2.2.2.1.getD x.1.2 ([], []) :=
    primrec_getD' ([], []) (pco (fst.comp fst)) (snd.comp fst)
  have hA : Primrec₂ fun (x : (Ctx I × ℕ) × ℕ) (j : ℕ) =>
      qmul ((x.1.1.2.2.2.2.1.getD x.1.2 ([], [])).1.getD j qzero)
        (qofZ ((x.1.1.2.2.1.2.1.getD j []).getD x.2 (0, 0))) :=
    primrec_qmul.comp (primrec_getD' qzero (fst.comp (hco.comp fst)) snd)
      ((primrec_getD' (0, 0) (primrec_getD' [] (pzs (fst.comp (fst.comp fst))) snd)
        (snd.comp fst)).pair (const 0))
  have hB : Primrec₂ fun (x : (Ctx I × ℕ) × ℕ) (l : ℕ) =>
      qmul ((x.1.1.2.2.2.2.1.getD x.1.2 ([], [])).2.getD l qzero)
        (qofZ ((x.1.1.2.2.2.1.getD l []).getD x.2 (0, 0))) :=
    primrec_qmul.comp (primrec_getD' qzero (snd.comp (hco.comp fst)) snd)
      ((primrec_getD' (0, 0) (primrec_getD' [] (pys (fst.comp (fst.comp fst))) snd)
        (snd.comp fst)).pair (const 0))
  exact primrec_qadd.comp
    (primrec_qsum (list_map (f := fun x : (Ctx I × ℕ) × ℕ => List.range x.1.1.2.2.1.2.1.length)
      (list_range.comp (list_length.comp (pzs (fst.comp fst)))) hA))
    (primrec_qsum (list_map (f := fun x : (Ctx I × ℕ) × ℕ => List.range x.1.1.2.2.2.1.length)
      (list_range.comp (list_length.comp (pys (fst.comp fst)))) hB))

private theorem re_c8 (s : List I) : REPred fun z : Ctx I => ∀ k ∈ List.range s.length,
    ∀ t ∈ List.range s.length, qeq (spanVal z k t) (if t = k then qone else qzero) := by
  have h0 : REPred fun q : (Ctx I × ℕ) × ℕ =>
      qeq (spanVal q.1.1 q.1.2 q.2) (if q.2 = q.1.2 then qone else qzero) :=
    re_qeq primrec_spanVal
      (Primrec.ite (Primrec.eq.comp snd (snd.comp fst)) (const qone) (const qzero))
  have h1 := re_all (R := fun (q : Ctx I × ℕ) (t : ℕ) =>
    qeq (spanVal q.1 q.2 t) (if t = q.2 then qone else qzero)) h0
    (c := fun _ => List.range s.length) (const _)
  exact re_all (R := fun (z : Ctx I) (k : ℕ) => ∀ t ∈ List.range s.length,
    qeq (spanVal z k t) (if t = k then qone else qzero)) h1
    (c := fun _ => List.range s.length) (const _)

private theorem re_c9 (s : List I) : REPred fun z : Ctx I => ∀ l ∈ List.range z.2.2.2.1.length,
    qle (mentry z.2.1.1 (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1 (z.2.2.2.1.getD l [])))
      (z.2.2.2.2.2.1.getD l qzero) ∧
    qle (mentry z.2.1.1 (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1 (negV (z.2.2.2.1.getD l []))))
      (z.2.2.2.2.2.1.getD l qzero) := by
  have hy := primrec_getD' [] (pys (fst : Primrec fun q : Ctx I × ℕ => q.1)) snd
  have hR := primrec_getD' qzero (pRs (fst : Primrec fun q : Ctx I × ℕ => q.1)) snd
  have h0 : REPred fun q : Ctx I × ℕ =>
      qle (mentry q.1.2.1.1 (matE q.1.2.1.1 (wsOf s q.1.1 q.1.2) q.1.2.2.1.1
        (q.1.2.2.2.1.getD q.2 []))) (q.1.2.2.2.2.2.1.getD q.2 qzero) ∧
      qle (mentry q.1.2.1.1 (matE q.1.2.1.1 (wsOf s q.1.1 q.1.2) q.1.2.2.1.1
        (negV (q.1.2.2.2.1.getD q.2 [])))) (q.1.2.2.2.2.2.1.getD q.2 qzero) :=
    MetaMathlibExt.REPred.and
      (re_qle ((primrec_mentry.comp ((pD fst).pair (pmatE (pD fst) (pWs s fst) (pWinv fst)
          hy))).of_eq
        fun _ => rfl) hR)
      (re_qle ((primrec_mentry.comp ((pD fst).pair (pmatE (pD fst) (pWs s fst) (pWinv fst)
        (primrec_negV.comp hy)))).of_eq fun _ => rfl) hR)
  exact re_all (R := fun (z : Ctx I) (l : ℕ) =>
    qle (mentry z.2.1.1 (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1 (z.2.2.2.1.getD l [])))
      (z.2.2.2.2.2.1.getD l qzero) ∧
    qle (mentry z.2.1.1 (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1 (negV (z.2.2.2.1.getD l []))))
      (z.2.2.2.2.2.1.getD l qzero)) h0
    (c := fun z => List.range z.2.2.2.1.length) (list_range.comp (list_length.comp
        (pys Primrec.id)))

private theorem re_c10 : REPred fun z : Ctx I => 0 < z.2.2.2.2.2.2 :=
  re_of_pp (nat_lt.comp (const 0) (pT Primrec.id))

/-- The product of the bounds of a context. -/
private def prodR (z : Ctx I)
    : Qc := qprod ((List.range z.2.2.2.1.length).map fun l => z.2.2.2.2.2.1.getD l qzero)

private theorem primrec_prodR : Primrec (prodR (I := I)) := by
  unfold prodR
  exact primrec_qprod.comp (list_map (f := fun z : Ctx I => List.range z.2.2.2.1.length)
    (list_range.comp (list_length.comp (pys Primrec.id)))
    (primrec_getD' qzero (pRs fst) snd))

private theorem re_netc {β : Type} [Primcodable β] {D m : β → ℕ} {P : β → Qc} {M : β → Mc}
    (hD : Primrec D) (hP : Primrec P) (hM : Primrec M) (hm : Primrec m) :
    REPred fun b => netc (D b) (P b) (M b) (m b) := by
  unfold netc
  have ht : Primrec fun b => mtrace (D b) (mpow (D b) (M b) (m b)) :=
    (primrec_mtrace.comp (hD.pair (pmpow hD hM hm))).of_eq fun _ => rfl
  exact re_qlt (primrec_qmul.comp (primrec_qpowc.comp hP hm)
      (((nat_mul.comp hD hD).pair (const 0)).pair (const 0)))
    (primrec_qmul.comp ht ht)

private theorem re_c11 (s : List I)
    : REPred fun z : Ctx I => ∀ c ∈ box z.2.2.2.2.2.2 z.2.2.2.1.length,
    (∀ l ∈ List.range z.2.2.2.1.length, ¬ bnd z.2.2.2.2.2.2 (c.getD l (0, 0))) ∨
    ∃ m, netc z.2.1.1 (prodR z) (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1
        (combo s.length z.2.2.2.1 c)) m ∨
      netc z.2.1.1 (prodR z) (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1
        (negV (combo s.length z.2.2.2.1 c))) m := by
  have hb : REPred fun q : (Ctx I × List Zc) × ℕ =>
      ¬ bnd q.1.1.2.2.2.2.2.2 (q.1.2.getD q.2 (0, 0)) := by
    unfold bnd
    have hx := primrec_getD' (0,
        0) (snd.comp fst : Primrec fun q : (Ctx I × List Zc) × ℕ => q.1.2) snd
    have hT := pT (fst.comp fst : Primrec fun q : (Ctx I × List Zc) × ℕ => q.1.1)
    exact re_of_pp (PrimrecPred.not ((Primrec.eq.comp (fst.comp hx) (nat_add.comp (snd.comp hx)
        hT)).or
      (Primrec.eq.comp (snd.comp hx) (nat_add.comp (fst.comp hx) hT))))
  have h1 := re_all (R := fun (q : Ctx I × List Zc) (l : ℕ) =>
    ¬ bnd q.1.2.2.2.2.2.2 (q.2.getD l (0, 0))) hb
    (c := fun q => List.range q.1.2.2.2.1.length) (list_range.comp (list_length.comp (pys fst)))
  have hcomb : Primrec fun r : (Ctx I × List Zc) × ℕ => combo s.length r.1.1.2.2.2.1 r.1.2 :=
    (primrec_combo.comp ((const s.length).pair ((pys (fst.comp fst)).pair (snd.comp fst)))).of_eq
      fun _ => rfl
  have hn : REPred fun r : (Ctx I × List Zc) × ℕ =>
      netc r.1.1.2.1.1 (prodR r.1.1) (matE r.1.1.2.1.1 (wsOf s r.1.1.1 r.1.1.2) r.1.1.2.2.1.1
        (combo s.length r.1.1.2.2.2.1 r.1.2)) r.2 ∨
      netc r.1.1.2.1.1 (prodR r.1.1) (matE r.1.1.2.1.1 (wsOf s r.1.1.1 r.1.1.2) r.1.1.2.2.1.1
        (negV (combo s.length r.1.1.2.2.2.1 r.1.2))) r.2 :=
    MetaMathlibExt.REPred.or
      (re_netc (pD (fst.comp fst)) (primrec_prodR.comp (fst.comp fst))
        (pmatE (pD (fst.comp fst)) (pWs s (fst.comp fst)) (pWinv (fst.comp fst)) hcomb) snd)
      (re_netc (pD (fst.comp fst)) (primrec_prodR.comp (fst.comp fst))
        (pmatE (pD (fst.comp fst)) (pWs s (fst.comp fst)) (pWinv (fst.comp fst))
          (primrec_negV.comp hcomb)) snd)
  have h2 := MetaMathlibExt.REPred.exists (R := fun (q : Ctx I × List Zc) (m : ℕ) =>
    netc q.1.2.1.1 (prodR q.1) (matE q.1.2.1.1 (wsOf s q.1.1 q.1.2) q.1.2.2.1.1
        (combo s.length q.1.2.2.2.1 q.2)) m ∨
      netc q.1.2.1.1 (prodR q.1) (matE q.1.2.1.1 (wsOf s q.1.1 q.1.2) q.1.2.2.1.1
        (negV (combo s.length q.1.2.2.2.1 q.2))) m) hn
  exact re_all (R := fun (z : Ctx I) (c : List Zc) =>
    (∀ l ∈ List.range z.2.2.2.1.length, ¬ bnd z.2.2.2.2.2.2 (c.getD l (0, 0))) ∨
    ∃ m, netc z.2.1.1 (prodR z) (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1
        (combo s.length z.2.2.2.1 c)) m ∨
      netc z.2.1.1 (prodR z) (matE z.2.1.1 (wsOf s z.1 z.2) z.2.2.1.1
        (negV (combo s.length z.2.2.2.1 c))) m) (MetaMathlibExt.REPred.or h1 h2)
    (c := fun z => box z.2.2.2.2.2.2 z.2.2.2.1.length)
    (primrec_box.comp (pT Primrec.id) (list_length.comp (pys Primrec.id)))

private theorem chk_RE (s : List I) : REPred fun z : Ctx I => Chk s z.1 z.2 := by
  refine (MetaMathlibExt.REPred.and re_c1 (MetaMathlibExt.REPred.and re_c2
    (MetaMathlibExt.REPred.and (re_c3 s) (MetaMathlibExt.REPred.and re_c4
    (MetaMathlibExt.REPred.and (re_c5 s) (MetaMathlibExt.REPred.and re_c6
    (MetaMathlibExt.REPred.and re_c7 (MetaMathlibExt.REPred.and (re_c8 s)
    (MetaMathlibExt.REPred.and (re_c9 s) (MetaMathlibExt.REPred.and re_c10
      (re_c11 s))))))))))).of_eq fun z => ?_
  unfold Chk spanVal prodR
  exact Iff.rfl

end ChkRE

section IntegralRE

open Primrec Polynomial

/-- A code for an integer constant polynomial. -/
private def constCode (a : Zc) : Scalar I :=
  List.replicate a.1 ([], (), true) ++ List.replicate a.2 ([], (), false)

/-- A code for the value of a monic integer polynomial with the given lower coefficients. -/
private def polyCode (co : List Zc) (c : Scalar I) : Scalar I :=
  power c co.length ++ ((List.range co.length).flatMap fun i =>
    product (constCode (co.getD i (0, 0))) (power c i))

private theorem valueOf_append (L : List (Scalar I)) (a b : Scalar I) :
    valueOf L (a ++ b) = valueOf L a + valueOf L b := by
  simp [valueOf, scalar, row_add, map_add]

private theorem valueOf_nil (L : List (Scalar I)) : valueOf L [] = 0 := by
  simp [valueOf, scalar_nil]

private theorem valueOf_flatMap (L : List (Scalar I)) (l : List ℕ) (f : ℕ → Scalar I) :
    valueOf L (l.flatMap f) = (l.map fun i => valueOf L (f i)).sum := by
  induction l with
  | nil => simp [valueOf_nil]
  | cons a l ih => rw [List.flatMap_cons, valueOf_append, ih]; simp

private theorem valueOf_constCode (L : List (Scalar I)) (a : Zc) :
    valueOf L (constCode a) = (zval a : AlgebraQ L) := by
  have h1 : ∀ (n : ℕ) (b : Bool), valueOf L (List.replicate n (([] : List I), (), b)) =
      n * (cond b (1 : AlgebraQ L) (-1)) := by
    intro n b
    induction n with
    | zero => simp [valueOf_nil]
    | succ n ih =>
      rw [List.replicate_succ, show (([] : List I), (), b) :: List.replicate n ([], (), b) =
        [([], (), b)] ++ List.replicate n ([], (), b) from rfl, valueOf_append, ih]
      have : valueOf L [(([] : List I), (), b)] = cond b 1 (-1) := by
        cases b <;> simp [valueOf, scalar_cons, scalar_nil, mono]
      rw [this]; push_cast; ring
  rw [constCode, valueOf_append, h1, h1]
  simp [zval]; ring

private theorem valueOf_polyCode (L : List (Scalar I)) (co : List Zc) (c : Scalar I) :
    valueOf L (polyCode co c) = valueOf L c ^ co.length +
      ∑ i ∈ Finset.range co.length, (zval (co.getD i (0, 0)) : AlgebraQ L) * valueOf L c ^ i := by
  rw [polyCode, valueOf_append, value_power, valueOf_flatMap]
  congr 1
  rw [list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [value_product, valueOf_constCode, value_power]

private theorem isIntegral_iff_code (L : List (Scalar I)) (c : Scalar I) :
    IsIntegral ℤ (valueOf L c) ↔ ∃ co : List Zc, valueOf L (polyCode co c) = valueOf L [] := by
  rw [valueOf_nil]
  constructor
  · rintro ⟨f, hf, hf0⟩
    refine ⟨(List.range f.natDegree).map fun i => zcode (f.coeff i), ?_⟩
    rw [valueOf_polyCode]
    rw [hf.as_sum, eval₂_add, eval₂_X_pow, eval₂_finsetSum] at hf0
    simp only [List.length_map, List.length_range]
    rw [← hf0]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range, zval_zcode, eval₂_mul, eval₂_X_pow]
    rw [eval₂_C, eq_intCast]
  · rintro ⟨co, hco⟩
    rw [valueOf_polyCode] at hco
    refine ⟨X ^ co.length + ∑ i : Fin co.length, C (zval (co.getD i (0, 0))) * X ^ (i : ℕ),
      monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, ← hco]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval₂_mul, eval₂_X_pow]
    rw [eval₂_C, eq_intCast]

private theorem primrec_replicate {γ : Type} [Primcodable γ] (x : γ) :
    Primrec fun n : ℕ => List.replicate n x := by
  have h : ∀ n, List.replicate n x = (fun l => x :: l)^[n] [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, ih, Function.iterate_succ_apply']
  have hstep : Primrec₂ fun (_ : ℕ) (l : List γ) => x :: l := list_cons.comp (const x) snd
  exact (nat_iterate (f := fun n : ℕ => n) Primrec.id (const []) hstep).of_eq fun n => (h n).symm

private theorem primrec_constCode : Primrec (constCode (I := I)) := by
  unfold constCode
  exact list_append.comp ((primrec_replicate _).comp fst) ((primrec_replicate _).comp snd)

private theorem primrec_polyCode : Primrec₂ (polyCode (I := I)) := by
  unfold polyCode
  have hin : Primrec₂ fun (x : List Zc × Scalar I) (i : ℕ) =>
      product (constCode (x.1.getD i (0, 0))) (power x.2 i) :=
    applyScalar_rec.comp (primrec_constCode.comp (primrec_getD' (0, 0) (fst.comp fst) snd))
      (power_rec'.comp (snd.comp fst) snd)
  exact list_append.comp (power_rec'.comp snd (list_length.comp fst))
    (list_flatMap (list_range.comp (list_length.comp fst)) hin)

private theorem re_isIntegral {β : Type} [Primcodable β] {L : β → List (Scalar I)}
    {c : β → Scalar I}
    (hL : Primrec L) (hc : Primrec c) : REPred fun b => IsIntegral ℤ (valueOf (L b) (c b)) := by
  have h0 : REPred fun q : β × List Zc =>
      valueOf (L q.1) (polyCode q.2 (c q.1)) = valueOf (L q.1) [] :=
    value_eq_RE (hL.comp fst) (primrec_polyCode.comp snd (hc.comp fst)) (const [])
  exact (MetaMathlibExt.REPred.exists (R := fun (b : β) (co : List Zc) =>
    valueOf (L b) (polyCode co (c b)) = valueOf (L b) []) h0).of_eq fun b =>
      (isIntegral_iff_code _ _).symm

private theorem integral_RE' (s : List I) : REPred (integral s) := by
  have h0 : REPred fun q : Family I × I => IsIntegral ℤ (member q.1 q.2) ∧
      ∃ b : AlgebraQ q.1.1, member q.1 q.2 * b = 1 ∧ IsIntegral ℤ b := by
    have hm := at_rec.comp (snd.comp fst : Primrec fun q : Family I × I => q.1.2) snd
    have h1 : REPred fun q : Family I × I => IsIntegral ℤ (member q.1 q.2) :=
      (re_isIntegral (fst.comp fst) hm).of_eq fun q => Iff.rfl
    have h2 : REPred fun q : (Family I × I) × Scalar I =>
        valueOf q.1.1.1 (product (codeAt q.1.1.2 q.1.2) q.2) = valueOf q.1.1.1 oneCode ∧
          IsIntegral ℤ (valueOf q.1.1.1 q.2) :=
      MetaMathlibExt.REPred.and
        (value_eq_RE (fst.comp (fst.comp fst)) (applyScalar_rec.comp (hm.comp fst) snd)
          (const oneCode))
        (re_isIntegral (fst.comp (fst.comp fst)) snd)
    have h3 := MetaMathlibExt.REPred.exists (R := fun (q : Family I × I) (c : Scalar I) =>
      valueOf q.1.1 (product (codeAt q.1.2 q.2) c) = valueOf q.1.1 oneCode ∧
        IsIntegral ℤ (valueOf q.1.1 c)) h2
    refine (MetaMathlibExt.REPred.and h1 h3).of_eq fun q => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, hc1, hc2⟩
      refine ⟨valueOf q.1.1 c, ?_, hc2⟩
      rw [value_product, value_one] at hc1
      exact hc1
    · rintro ⟨b, hb1, hb2⟩
      obtain ⟨c, rfl⟩ := value_onto q.1.1 b
      refine ⟨c, ?_, hb2⟩
      rw [value_product, value_one]
      exact hb1
  exact (re_all (R := fun (p : Family I) (i : I) => IsIntegral ℤ (member p i) ∧
      ∃ b : AlgebraQ p.1, member p i * b = 1 ∧ IsIntegral ℤ b) h0 (c := fun _ => s) (const s)).of_eq
    fun p => Iff.rfl

end IntegralRE

/-- For a duplicate-free list of indices in a finite, primitively codable type, the coded
families giving multiplicatively independent units integral in both directions on the list
are recursively enumerable. -/
theorem integral_RE_proof (s : List I) (hs : s.Nodup) :
    REPred (fun p => integral s p ∧ good s p) := by
  refine (MetaMathlibExt.REPred.and (integral_RE' s)
    (MetaMathlibExt.REPred.exists (R := fun (p : Family I) (cc : CC I) => Chk s p cc)
      (chk_RE s))).of_eq fun p => ?_
  constructor
  · rintro ⟨hi, cc, hc⟩
    exact ⟨hi, chk_sound s hs p cc hi hc⟩
  · rintro ⟨hi, hg⟩
    exact ⟨hi, chk_complete s hs p hi hg⟩

end Separation

end Ann

end Eliminate

end ExtraVariable

end OrbitReduction

end

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal
