/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Primrec.List
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Certificate

/-!
# The check of certificates is primitive recursive
-/

namespace MetaMathlibExt.FreeSplitting.Internal.Cert

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

open Primrec

variable {n : ℕ}

private theorem p_cm : Primrec (cm : Code n → ℕ) := Primrec.fst
private theorem p_1 : Primrec fun C : Code n => C.2.1 := Primrec.fst.comp Primrec.snd
private theorem p_r2 : Primrec fun C : Code n => C.2.2 := Primrec.snd.comp Primrec.snd
private theorem p_2 : Primrec fun C : Code n => C.2.2.1 := Primrec.fst.comp p_r2
private theorem p_r3 : Primrec fun C : Code n => C.2.2.2 := Primrec.snd.comp p_r2
private theorem p_3 : Primrec fun C : Code n => C.2.2.2.1 := Primrec.fst.comp p_r3
private theorem p_r4 : Primrec fun C : Code n => C.2.2.2.2 := Primrec.snd.comp p_r3
private theorem p_cT : Primrec (cT : Code n → List (Word n)) := Primrec.fst.comp p_r4
private theorem p_r5 : Primrec fun C : Code n => C.2.2.2.2.2 := Primrec.snd.comp p_r4
private theorem p_5 : Primrec fun C : Code n => C.2.2.2.2.2.1 := Primrec.fst.comp p_r5
private theorem p_cS : Primrec (cS : Code n → ℕ) := Primrec.snd.comp p_r5

private theorem p_cP : Primrec₂ (cP : Code n → ℕ → List (Sy n)) :=
  ((list_getD []).comp (p_1.comp Primrec.fst) Primrec.snd).to₂
private theorem p_cQ : Primrec₂ (cQ : Code n → ℕ → List (Sy n)) :=
  ((list_getD []).comp (p_2.comp Primrec.fst) Primrec.snd).to₂
private theorem p_cI : Primrec₂ (cI : Code n → ℕ → List (Sy n)) :=
  ((list_getD []).comp (p_3.comp Primrec.fst) Primrec.snd).to₂
private theorem p_cl : Primrec₂ (cl : Code n → ℕ → ℕ) :=
  ((list_getD 0).comp (p_5.comp Primrec.fst) Primrec.snd).to₂

private theorem p_shift : Primrec₂ (shift : Word n → List (Sy n) → List (Sy n)) :=
  (list_map Primrec.snd (Primrec.pair (list_append.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂).to₂

private theorem p_flp : Primrec (flp : Sy n → Sy n) :=
  Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.not.comp (Primrec.snd.comp Primrec.snd)))

private theorem p_mapflp : Primrec fun L : List (Sy n) => L.map flp :=
  list_map Primrec.id (p_flp.comp Primrec.snd).to₂

private theorem p_rv : Primrec (rv : List (Sy n) → List (Sy n)) := list_reverse.comp p_mapflp

private theorem p_cocStep : Primrec fun q : Code n × (Fin n × Bool) × List (Sy n) =>
    cocStep q.1 q.2.1 q.2.2 := by
  have hx : Primrec fun q : Code n × (Fin n × Bool) × List (Sy n) => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hL : Primrec fun q : Code n × (Fin n × Bool) × List (Sy n) => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hw : Primrec fun q : Code n × (Fin n × Bool) × List (Sy n) => [q.2.1] :=
    list_cons.comp hx (Primrec.const [])
  have hP : Primrec fun q : Code n × (Fin n × Bool) × List (Sy n) => cP q.1 q.2.1.1 :=
    p_cP.comp Primrec.fst (fin_val.comp (Primrec.fst.comp hx))
  refine (Primrec.cond (Primrec.snd.comp hx) (list_append.comp hP (p_shift.comp hw hL))
    (p_shift.comp hw (list_append.comp (p_rv.comp hP) hL))).of_eq fun q => ?_
  unfold cocStep
  cases q.2.1.2 <;> rfl

private theorem p_coc : Primrec₂ (coc : Code n → Word n → List (Sy n)) :=
  (list_foldr (α := Code n × Word n) (f := fun q => q.2) (g := fun _ => [])
    (h := fun q p => cocStep q.1 p.1 p.2) Primrec.snd (Primrec.const [])
    (p_cocStep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).to₂

private theorem p_modm {α : Type} [Primcodable α] {f : α → Code n} {g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => g a % cm (f a) :=
  nat_mod.comp hg (p_cm.comp hf)

private theorem p_pos : Primrec₂ (pos : Code n → Sy n → List (Sy n)) := by
  have hw : Primrec fun q : Code n × Sy n => q.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun q : Code n × Sy n => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec fun q : Code n × Sy n => q.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h1 : Primrec fun q : Code n × Sy n => coc q.1 q.2.1 := p_coc.comp Primrec.fst hw
  have h2 : Primrec fun q : Code n × Sy n => shift q.2.1 (cQ q.1 (q.2.2.1 % cm q.1)) :=
    p_shift.comp hw (p_cQ.comp Primrec.fst (p_modm Primrec.fst hj))
  have h3 : Primrec fun q : Code n × Sy n => (bif q.2.2.2 then [((q.2.1, q.2.2.1, false) : Sy n)]
      else []) :=
    Primrec.cond hb (list_cons.comp (Primrec.pair hw (Primrec.pair hj (Primrec.const false)))
      (Primrec.const [])) (Primrec.const [])
  refine (list_append.comp (list_append.comp h1 h2) h3).to₂.of_eq fun C s => ?_
  unfold pos
  cases s.2.2 <;> rfl

private theorem p_key : Primrec₂ (key : Code n → Sy n → Word n × ℕ) :=
  (Primrec.pair (MetaMathlibExt.primrec_free_group_reduce.comp (Primrec.fst.comp Primrec.snd))
    (p_modm Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).to₂

private theorem count_eq_foldr {β : Type} [BEq β] [LawfulBEq β] [DecidableEq β] (k : β)
    (L : List β) :
    L.count k = L.foldr (fun b s => if b = k then s + 1 else s) 0 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.foldr_cons, ← ih, List.count_cons]
    by_cases h : b = k
    · simp [h]
    · simp [h]

private theorem p_occ :
    Primrec fun q : Code n × List (Sy n) × (Word n × ℕ) => occ q.1 q.2.1 q.2.2 := by
  have h1 : Primrec fun q : Code n × List (Sy n) × (Word n × ℕ) => q.2.1.map (key q.1) :=
    list_map (Primrec.fst.comp Primrec.snd) (p_key.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd).to₂
  refine (list_foldr (g := fun _ => 0)
    (h := fun (q : Code n × List (Sy n) × (Word n × ℕ)) (p : (Word n × ℕ) × ℕ) =>
      if p.1 = q.2.2 then p.2 + 1 else p.2) h1 (Primrec.const 0) ?_).of_eq fun q => by
      rw [occ, count_eq_foldr]
  exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂

private theorem p_evB : Primrec₂ (evB : Code n → List (Sy n) → Bool) := by
  refine (list_all Primrec.snd (?_ : Primrec₂ fun (q : Code n × List (Sy n)) (s : Sy n) =>
    decide (occ q.1 q.2 (key q.1 s) % 2 = 0))).to₂
  exact (Primrec.eq.decide.comp (nat_mod.comp (p_occ.comp (Primrec.pair
    (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst)
    (p_key.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))) (Primrec.const 2))
    (Primrec.const 0)).to₂

private theorem p_eqvB : Primrec fun q : Code n × Sy n × Sy n => eqvB q.1 q.2.1 q.2.2 :=
  p_evB.comp Primrec.fst (list_append.comp (p_pos.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (p_pos.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

-- Substitution is primitive recursive.
public theorem primrec_sbst : Primrec₂ (sbst : List (Word n) → Word n → Word n) :=
  (Equation.primrec_subst.comp (list_map Primrec.snd (Primrec.pair
    (sumInr.comp (fin_val.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp Primrec.snd)).to₂) Primrec.fst).to₂

-- The first symbol listed for the image of an oriented representative edge, or `s₀` if there is
-- none.
private def fe (C : Code n) (t : ℕ × Bool) : Sy n :=
  (bif t.2 then rv (cI C (t.1 % cm C)) else cI C (t.1 % cm C)).getD 0 s₀

private theorem p_fe : Primrec₂ (fe : Code n → ℕ × Bool → Sy n) := by
  have hI : Primrec fun q : Code n × (ℕ × Bool) => cI q.1 (q.2.1 % cm q.1) :=
    p_cI.comp Primrec.fst (p_modm Primrec.fst (Primrec.fst.comp Primrec.snd))
  exact ((list_getD s₀).comp (Primrec.cond (Primrec.snd.comp Primrec.snd) (p_rv.comp hI) hI)
    (Primrec.const 0)).to₂

private theorem fs_eq (A : List (Word n)) (C : Code n) (s : Sy n) :
    fs A C s = (sbst A s.1 ++ (fe C s.2).1, (fe C s.2).2) := by
  unfold fs fe
  cases s.2.2 <;> rfl

private theorem p_fs : Primrec fun q : List (Word n) × Code n × Sy n => fs q.1 q.2.1 q.2.2 := by
  have hC : Primrec fun q : List (Word n) × Code n × Sy n => q.2.1 := Primrec.fst.comp Primrec.snd
  have hs : Primrec fun q : List (Word n) × Code n × Sy n => q.2.2 := Primrec.snd.comp Primrec.snd
  have he : Primrec fun q : List (Word n) × Code n × Sy n => fe q.2.1 q.2.2.2 :=
    p_fe.comp hC (Primrec.snd.comp hs)
  exact (Primrec.pair (list_append.comp (primrec_sbst.comp Primrec.fst (Primrec.fst.comp hs))
    (Primrec.fst.comp he)) (Primrec.snd.comp he)).of_eq fun q => (fs_eq _ _ _).symm

-- A primitive recursive function of three primitive recursive arguments is primitive recursive.
private theorem comp3 {α κ β γ σ : Type} [Primcodable α] [Primcodable κ] [Primcodable β]
    [Primcodable γ] [Primcodable σ] {F : κ × β × γ → σ} (hF : Primrec F) {f : α → κ} {g : α → β}
    {h : α → γ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => F (f a, g a, h a) :=
  hF.comp (Primrec.pair hf (Primrec.pair hg hh))

private theorem eqf_aux {κ β γ : Type} [Primcodable κ] [Primcodable β] [Primcodable γ]
    {F : κ × β × β → Bool} (hF : Primrec F) {g : γ × κ × β → β} (hg : Primrec g) :
    Primrec fun q : (γ × κ) × β × β =>
      F (q.1.2, q.2.1, q.2.2) && F (q.1.2, g (q.1.1, q.1.2, q.2.1), g (q.1.1, q.1.2, q.2.2)) := by
  have hA : Primrec fun q : (γ × κ) × β × β => q.1.1 := Primrec.fst.comp Primrec.fst
  have hC : Primrec fun q : (γ × κ) × β × β => q.1.2 := Primrec.snd.comp Primrec.fst
  have hx : Primrec fun q : (γ × κ) × β × β => q.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun q : (γ × κ) × β × β => q.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.and.comp (comp3 hF hC hx hy) (comp3 hF hC (comp3 hg hA hC hx) (comp3 hg hA hC hy))

private theorem p_eqfB : Primrec fun q : (List (Word n) × Code n) × Sy n × Sy n =>
    eqfB q.1.1 q.1.2 q.2.1 q.2.2 :=
  (eqf_aux (F := fun q : Code n × Sy n × Sy n => eqvB q.1 q.2.1 q.2.2)
    (g := fun q : List (Word n) × Code n × Sy n => fs q.1 q.2.1 q.2.2) p_eqvB p_fs).of_eq
    fun q => by rw [eqfB]

private theorem p_lft : Primrec₂ (lft : Sy n → List (Sy n) → List (Sy n)) :=
  (list_cons.comp Primrec.fst (p_mapflp.comp Primrec.snd)).to₂

private theorem p_rgt : Primrec₂ (rgt : List (Sy n) → Sy n → List (Sy n)) :=
  (list_append.comp Primrec.fst (list_cons.comp Primrec.snd (Primrec.const []))).to₂

private theorem p_pathF : Primrec fun q : (List (Word n) × Code n) × Sy n × List (Sy n) × Sy n =>
    pathF q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  have hx : Primrec fun q : (List (Word n) × Code n) × Sy n × List (Sy n) × Sy n => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hL : Primrec fun q : (List (Word n) × Code n) × Sy n × List (Sy n) × Sy n => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hy : Primrec fun q : (List (Word n) × Code n) × Sy n × List (Sy n) × Sy n => q.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine list_all (list_range.comp (Primrec.succ.comp (list_length.comp hL))) ?_
  exact (p_eqfB.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
    ((list_getD s₀).comp ((p_lft.comp hx hL).comp Primrec.fst) Primrec.snd)
    ((list_getD s₀).comp ((p_rgt.comp hL hy).comp Primrec.fst) Primrec.snd)))).to₂

private theorem p_pathV : Primrec fun q : Code n × Sy n × List (Sy n) × Sy n =>
    pathV q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hx : Primrec fun q : Code n × Sy n × List (Sy n) × Sy n => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hL : Primrec fun q : Code n × Sy n × List (Sy n) × Sy n => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hy : Primrec fun q : Code n × Sy n × List (Sy n) × Sy n => q.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine list_all (list_range.comp (Primrec.succ.comp (list_length.comp hL))) ?_
  exact (p_eqvB.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
    ((list_getD s₀).comp ((p_lft.comp hx hL).comp Primrec.fst) Primrec.snd)
    ((list_getD s₀).comp ((p_rgt.comp hL hy).comp Primrec.fst) Primrec.snd)))).to₂

-- A primitive recursive function of four primitive recursive arguments is primitive recursive.
private theorem comp4 {α κ β γ δ σ : Type} [Primcodable α] [Primcodable κ] [Primcodable β]
    [Primcodable γ] [Primcodable δ] [Primcodable σ] {F : κ × β × γ × δ → σ} (hF : Primrec F)
    {f : α → κ} {g : α → β} {h : α → γ} {k : α → δ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) (hk : Primrec k) : Primrec fun a => F (f a, g a, h a, k a) :=
  hF.comp (Primrec.pair hf (Primrec.pair hg (Primrec.pair hh hk)))

private theorem p_sym {α : Type} [Primcodable α] {f : α → Word n} {g : α → ℕ} {h : α → Bool}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => ((f a, g a, h a) : Sy n) :=
  Primrec.pair hf (Primrec.pair hg hh)

private theorem p_chk1 : Primrec fun q : List (Word n) × Code n => chk1 q.1 q.2 := by
  have h1 : Primrec fun p : (List (Word n) × Code n) × Fin n =>
      pathF p.1.1 p.1.2 s₀ (cP p.1.2 p.2) ([(p.2, true)], 0, false) :=
    comp4 (F := fun q : (List (Word n) × Code n) × Sy n × List (Sy n) × Sy n =>
      pathF q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2) p_pathF Primrec.fst (Primrec.const s₀)
      (p_cP.comp (Primrec.snd.comp Primrec.fst) (fin_val.comp Primrec.snd))
      (p_sym (list_cons.comp (Primrec.pair Primrec.snd (Primrec.const true)) (Primrec.const []))
        (Primrec.const 0) (Primrec.const false))
  exact (list_all (Primrec.const (List.finRange n)) h1.to₂).of_eq fun q => by rw [chk1]

private theorem p_chk2 : Primrec fun q : List (Word n) × Code n => chk2 q.1 q.2 := by
  have h1 : Primrec fun p : (List (Word n) × Code n) × ℕ =>
      pathF p.1.1 p.1.2 s₀ (cQ p.1.2 p.2) ([], p.2, false) :=
    comp4 (F := fun q : (List (Word n) × Code n) × Sy n × List (Sy n) × Sy n =>
      pathF q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2) p_pathF Primrec.fst (Primrec.const s₀)
      (p_cQ.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (p_sym (Primrec.const []) Primrec.snd (Primrec.const false))
  exact (list_all (list_range.comp (p_cm.comp Primrec.snd)) h1.to₂).of_eq fun q => by rw [chk2]

private theorem p_isEmpty {α : Type} [Primcodable α] {f : α → List (Sy n)} (hf : Primrec f) :
    Primrec fun a => (f a).isEmpty :=
  (Primrec.eq.decide.comp (list_length.comp hf) (Primrec.const 0)).of_eq fun a => by
    cases f a <;> simp

private theorem p_chk3 : Primrec fun q : List (Word n) × Code n => chk3 q.1 q.2 := by
  have hA : Primrec fun p : (List (Word n) × Code n) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hC : Primrec fun p : (List (Word n) × Code n) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hI : Primrec fun p : (List (Word n) × Code n) × ℕ => cI p.1.2 p.2 :=
    p_cI.comp hC Primrec.snd
  have hf : ∀ b : Bool, Primrec fun p : (List (Word n) × Code n) × ℕ =>
      fs p.1.1 p.1.2 ([], p.2, b) := fun b =>
    comp3 (F := fun q : List (Word n) × Code n × Sy n => fs q.1 q.2.1 q.2.2) p_fs hA hC
      (p_sym (Primrec.const []) Primrec.snd (Primrec.const b))
  have h1 : Primrec fun p : (List (Word n) × Code n) × ℕ =>
      pathV p.1.2 (fs p.1.1 p.1.2 ([], p.2, false)) (cI p.1.2 p.2)
        (fs p.1.1 p.1.2 ([], p.2, true)) :=
    comp4 (F := fun q : Code n × Sy n × List (Sy n) × Sy n => pathV q.1 q.2.1 q.2.2.1 q.2.2.2)
      p_pathV hC (hf false) hI (hf true)
  exact (list_all (list_range.comp (p_cm.comp Primrec.snd))
    (Primrec.and.comp (Primrec.not.comp (p_isEmpty hI)) h1).to₂).of_eq fun q => by rw [chk3]

private theorem p_sideB : Primrec fun q : Code n × ℕ × Sy n => sideB q.1 q.2.1 q.2.2 := by
  have hj : Primrec fun q : Code n × ℕ × Sy n => q.2.1 := Primrec.fst.comp Primrec.snd
  have h1 : Primrec fun q : Code n × ℕ × Sy n => pos q.1 q.2.2 ++ pos q.1 ([], q.2.1, false) :=
    list_append.comp (p_pos.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (p_pos.comp Primrec.fst (p_sym (Primrec.const []) hj (Primrec.const false)))
  have h2 : Primrec fun q : Code n × ℕ × Sy n =>
      occ q.1 (pos q.1 q.2.2 ++ pos q.1 ([], q.2.1, false)) ([], q.2.1) :=
    comp3 (F := fun q : Code n × List (Sy n) × (Word n × ℕ) => occ q.1 q.2.1 q.2.2) p_occ
      Primrec.fst h1 (Primrec.pair (Primrec.const []) hj)
  exact (Primrec.eq.decide.comp (nat_mod.comp h2 (Primrec.const 2)) (Primrec.const 1)).of_eq
    fun q => by rw [sideB]

private theorem p_chk4 : Primrec (chk4 : Code n → Bool) := by
  have hC : Primrec fun p : (Code n × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hT : Primrec fun p : (Code n × ℕ) × ℕ => cT p.1.1 := p_cT.comp hC
  have h1 : ∀ b : Bool, Primrec fun p : ((Code n × ℕ) × ℕ) × Word n =>
      sideB p.1.1.1 p.1.1.2 (p.2, p.1.2, b) := fun b =>
    comp3 (F := fun q : Code n × ℕ × Sy n => sideB q.1 q.2.1 q.2.2) p_sideB
      (hC.comp Primrec.fst) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (p_sym Primrec.snd (Primrec.snd.comp Primrec.fst) (Primrec.const b))
  have h2 : Primrec fun p : (Code n × ℕ) × ℕ =>
      ((cT p.1.1).any (fun w => sideB p.1.1 p.1.2 (w, p.2, false)) &&
      (cT p.1.1).any (fun w => !sideB p.1.1 p.1.2 (w, p.2, false)) &&
      (cT p.1.1).any (fun w => sideB p.1.1 p.1.2 (w, p.2, true)) &&
      (cT p.1.1).any (fun w => !sideB p.1.1 p.1.2 (w, p.2, true))) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (list_any hT (h1 false).to₂)
      (list_any hT (Primrec.not.comp (h1 false)).to₂)) (list_any hT (h1 true).to₂))
      (list_any hT (Primrec.not.comp (h1 true)).to₂)
  exact (list_all (list_range.comp p_cm) (list_all (list_range.comp (p_cm.comp Primrec.fst))
    h2.to₂).to₂).of_eq fun q => by rw [chk4]

private theorem p_iter : Primrec fun q : (List (Word n) × Code n) × Sy n =>
    (fs q.1.1 q.1.2)^[2 * cm q.1.2] q.2 := by
  have h1 : Primrec fun p : ((List (Word n) × Code n) × Sy n) × Sy n => fs p.1.1.1 p.1.1.2 p.2 :=
    comp3 (F := fun q : List (Word n) × Code n × Sy n => fs q.1 q.2.1 q.2.2) p_fs
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact nat_iterate (nat_mul.comp (Primrec.const 2) (p_cm.comp (Primrec.snd.comp Primrec.fst)))
    Primrec.snd h1.to₂

private theorem p_chk5 : Primrec fun q : List (Word n) × Code n => chk5 q.1 q.2 := by
  have hC : Primrec fun p : ((List (Word n) × Code n) × ℕ) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hI : Primrec fun p : ((List (Word n) × Code n) × ℕ) × ℕ => cI p.1.1.2 p.1.2 :=
    p_cI.comp hC (Primrec.snd.comp Primrec.fst)
  have h1 : Primrec fun p : ((List (Word n) × Code n) × ℕ) × ℕ =>
      flp ((cI p.1.1.2 p.1.2).getD p.2 s₀) := p_flp.comp ((list_getD s₀).comp hI Primrec.snd)
  have h2 : Primrec fun p : ((List (Word n) × Code n) × ℕ) × ℕ =>
      (cI p.1.1.2 p.1.2).getD (p.2 + 1) s₀ :=
    (list_getD s₀).comp hI (Primrec.succ.comp Primrec.snd)
  have h3 : ∀ {g : ((List (Word n) × Code n) × ℕ) × ℕ → Sy n}, Primrec g →
      Primrec fun p : ((List (Word n) × Code n) × ℕ) × ℕ =>
        key p.1.1.2 ((fs p.1.1.1 p.1.1.2)^[2 * cm p.1.1.2] (g p)) := fun hg =>
    p_key.comp hC (p_iter.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) hg))
  have h4 := Primrec.not.comp (Primrec.eq.decide.comp (h3 h1) (h3 h2))
  have hI' : Primrec fun p : (List (Word n) × Code n) × ℕ => (cI p.1.2 p.2).length - 1 :=
    nat_sub.comp (list_length.comp (p_cI.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (Primrec.const 1)
  exact (list_all (list_range.comp (p_cm.comp Primrec.snd))
    (list_all (list_range.comp hI') h4.to₂).to₂).of_eq fun q => by rw [chk5]

private theorem p_chk6 : Primrec (chk6 : Code n → Bool) := by
  have hI : Primrec fun p : Code n × ℕ => cI p.1 p.2 := p_cI
  have hS : Primrec fun p : Code n × ℕ => cS p.1 := p_cS.comp Primrec.fst
  have h1 : Primrec fun p : Code n × ℕ => decide ((cI p.1 p.2).length = 1) :=
    Primrec.eq.decide.comp (list_length.comp hI) (Primrec.const 1)
  have h2 : Primrec fun p : (Code n × ℕ) × Sy n => cl p.1.1 (p.2.2.1 % cm p.1.1) :=
    p_cl.comp (Primrec.fst.comp Primrec.fst) (p_modm (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have h3 : Primrec fun p : Code n × ℕ => ((cI p.1 p.2).map fun s => cl p.1 (s.2.1 % cm p.1)).sum :=
    list_sum (list_map hI h2.to₂)
  have h4 : Primrec fun p : Code n × ℕ => decide (1 ≤ cl p.1 p.2) :=
    Primrec.nat_le.decide.comp (Primrec.const 1) p_cl
  have h5 : Primrec fun p : Code n × ℕ => decide (cl p.1 p.2 ≤ cS p.1) :=
    Primrec.nat_le.decide.comp p_cl hS
  have h6 : Primrec fun p : Code n × ℕ => decide ((cS p.1 + 1) * cl p.1 p.2 ≤
      cS p.1 * ((cI p.1 p.2).map fun s => cl p.1 (s.2.1 % cm p.1)).sum) :=
    Primrec.nat_le.decide.comp (nat_mul.comp (Primrec.succ.comp hS) p_cl) (nat_mul.comp hS h3)
  exact (Primrec.or.comp (list_all (list_range.comp p_cm) h1.to₂)
    (list_all (list_range.comp p_cm) (Primrec.and.comp (Primrec.and.comp h4 h5) h6).to₂)).of_eq
    fun q => by rw [chk6]

-- The check of certificates is primitive recursive.
public theorem primrec_chkB : Primrec₂ (chkB : List (Word n) → Code n → Bool) := by
  have h1 : Primrec fun q : List (Word n) × Code n => decide (1 ≤ cm q.2) :=
    Primrec.nat_le.decide.comp (Primrec.const 1) (p_cm.comp Primrec.snd)
  have h2 : Primrec fun q : List (Word n) × Code n => chkB q.1 q.2 :=
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp h1 p_chk1) p_chk2) p_chk3) (p_chk4.comp Primrec.snd)) p_chk5)
      (p_chk6.comp Primrec.snd)).of_eq fun q => by rw [chkB]
  exact h2.to₂

private theorem p_tot : Primrec (tot : List (List (Sy n)) → ℕ) :=
  (list_sum (list_map Primrec.id (list_sum (list_map Primrec.snd
    (list_length.comp (Primrec.fst.comp Primrec.snd)).to₂)).to₂)).of_eq fun q => by rw [tot]; rfl

-- The size of certificates is primitive recursive.
public theorem primrec_size : Primrec (size : Code n → ℕ) := by
  have h1 : Primrec fun C : Code n => 2 * cm C + cS C + 1 :=
    Primrec.succ.comp (nat_add.comp (nat_mul.comp (Primrec.const 2) p_cm) p_cS)
  have h2 : Primrec fun C : Code n => 2 * (tot C.2.1 + tot C.2.2.1 + tot C.2.2.2.1) :=
    nat_mul.comp (Primrec.const 2) (nat_add.comp (nat_add.comp (p_tot.comp p_1) (p_tot.comp p_2))
      (p_tot.comp p_3))
  exact (nat_add.comp h1 h2).of_eq fun C => by rw [size]

end MetaMathlibExt.FreeSplitting.Internal.Cert
