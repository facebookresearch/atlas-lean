/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Encoding
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Union
import CSLibExt.Logics.FirstOrder.Completeness

public section

/-!
# Finite undecidability of first-order theories

A theory in a finite first-order language is finitely undecidable when no finitely
axiomatizable subtheory in the same language has a decision procedure for its semantic
consequences. A structure has the property when its complete theory does. The machine
receives the fixed prefix encoding of the sentence, after numbering the finite set of
language symbols. No encoding of the sentence type is a caller-supplied instance.

Compactness shows that it suffices to consider finite subsets of the original axioms:
even a finite axiomatization using other consequences can be replaced by a finite
subset with the same models. We take finite subsets to include the empty set, as in
Tyrrell's definitions without a nonemptiness condition.

Sources: Tyrrell, *Finite undecidability in NIP fields*, [Definition 1.3](https://arxiv.org/abs/2210.12729v4),
and *Finite undecidability in PAC and PRC fields*, [Definition 1.2](https://arxiv.org/abs/2212.12918v2).
-/

namespace FirstOrder.Language.Theory

open Cslib.Decidability Computability

universe u v w

variable {L : Language.{u, v}} {T U : L.Theory}

/-- The sentences that hold in every nonempty model of the theory. -/
@[expose] def consequences (T : L.Theory) : L.Theory := {φ | T ⊨ᵇ φ}

/-- Adding axioms cannot remove consequences. -/
theorem consequences_mono (h : T ⊆ U) : T.consequences ⊆ U.consequences :=
  fun _ hφ => models_of_models_theory (fun _ hψ => models_sentence_of_mem (h hψ)) hφ

/-- A theory is finitely axiomatizable if some finite set of sentences in the same language
has exactly its consequences. That set need not initially be a subset of the theory. -/
@[expose] def IsFinitelyAxiomatizable (T : L.Theory) : Prop :=
  ∃ A : Finset L.Sentence, consequences (A : L.Theory) = T.consequences

/-- By compactness, a finitely axiomatizable theory can use finitely many of its own axioms. -/
theorem IsFinitelyAxiomatizable.exists_finset_subset (h : T.IsFinitelyAxiomatizable) :
    ∃ A : Finset L.Sentence, (A : L.Theory) ⊆ T ∧
      consequences (A : L.Theory) = T.consequences := by
  classical
  obtain ⟨B, hB⟩ := h
  have hm (φ : B) : T ⊨ᵇ (φ : L.Sentence) := by
    have hφ : (φ : L.Sentence) ∈ consequences (B : L.Theory) := models_sentence_of_mem φ.property
    change (φ : L.Sentence) ∈ T.consequences
    rwa [← hB]
  choose A hA hφ using fun φ : B => models_iff_finset_models.mp (hm φ)
  let C : Finset L.Sentence := B.attach.biUnion A
  have hC : (C : L.Theory) ⊆ T := by
    intro ψ hψ
    obtain ⟨φ, _, hf⟩ := Finset.mem_biUnion.mp (show ψ ∈ C from hψ)
    exact hA φ hf
  refine ⟨C, hC, Set.Subset.antisymm (consequences_mono hC) ?_⟩
  intro ψ hψ
  have hψ' : ψ ∈ consequences (B : L.Theory) := hB.symm ▸ hψ
  refine models_of_models_theory (fun χ hχ => ?_) hψ'
  let φ : B := ⟨χ, hχ⟩
  apply consequences_mono (T := (A φ : L.Theory)) (U := (C : L.Theory)) _ (hφ φ)
  intro η hη
  exact Finset.mem_biUnion.mpr ⟨φ, Finset.mem_attach _ _, hη⟩

/-- A finite set of axioms is already a finite axiomatization of itself. -/
theorem isFinitelyAxiomatizable_coe_finset (A : Finset L.Sentence) :
    IsFinitelyAxiomatizable (A : L.Theory) := ⟨A, rfl⟩

/-- Discharge a list of sentence premises into a string of nested implications. -/
@[expose] def withPremises (ps : List L.Sentence) (φ : L.Sentence) : L.Sentence :=
  ps.foldr (fun ψ χ => ψ.imp χ) φ

private theorem realize_withPremises (ps : List L.Sentence) (φ : L.Sentence) (M : Type w)
    [L.Structure M] : M ⊨ withPremises ps φ ↔ ((∀ ψ ∈ ps, M ⊨ ψ) → M ⊨ φ) := by
  induction ps with
  | nil => simp [withPremises]
  | cons ψ ps ih =>
    rw [withPremises, List.foldr_cons, Sentence.realize_imp]
    change (M ⊨ ψ → M ⊨ withPremises ps φ) ↔ _
    rw [ih]
    constructor
    · intro h hall
      exact h (hall ψ (List.mem_cons_self ..)) fun χ hχ => hall χ (List.mem_cons_of_mem _ hχ)
    · intro h hψ hps
      exact h fun χ hχ => (List.mem_cons.mp hχ).elim (fun e => e.symm ▸ hψ) (hps χ)

/-- A consequence of finitely many premises is equivalent to the logical validity of the
nested implication formed by discharging them. This uses the same nonempty-model convention. -/
theorem models_premises_iff (ps : List L.Sentence) (φ : L.Sentence) :
    ({ψ | ψ ∈ ps} : L.Theory) ⊨ᵇ φ ↔ (∅ : L.Theory) ⊨ᵇ withPremises ps φ := by
  constructor
  · intro h
    apply models_sentence_iff.mpr
    intro M
    apply (realize_withPremises ps φ M).mpr
    intro hall
    let _ : M ⊨ ({ψ | ψ ∈ ps} : L.Theory) := ⟨fun ψ hψ => hall ψ hψ⟩
    exact h.realize_sentence M
  · intro h
    apply models_sentence_iff.mpr
    intro M
    exact (realize_withPremises ps φ M).mp (h.realize_sentence M) fun _ hψ =>
      realize_sentence_of_mem ({ψ | ψ ∈ ps} : L.Theory) hψ

/-- A finite first-order signature, presented by a numbering of its function and relation
symbols. Arity and the function/relation distinction remain part of each symbol. -/
structure FiniteAlphabet (L : Language.{u, v}) where
  /-- Number of function and relation symbols, counting their arities. -/
  size : ℕ
  /-- A bijection from the symbols to the finite alphabet of numbers. -/
  index : L.Symbols ≃ Fin size

namespace FiniteAlphabet

-- A strict right-to-left check of Mathlib's prefix grammar. A variable pushes one term; an
-- n-ary function must first find n terms and replaces them with one. Unlike `Term.listDecode`,
-- failure is sticky: a variable prepended to an invalid suffix cannot hide the failure.
private def termStackCount {α : Type*} : List (α ⊕ (Σ n, L.Functions n)) → Option ℕ
  | [] => some 0
  | .inl _ :: tokens => (termStackCount tokens).map Nat.succ
  | .inr ⟨n, _⟩ :: tokens =>
    (termStackCount tokens).bind fun k => if n ≤ k then some (k - n + 1) else none

private theorem termStackCount_push {α : Type*} (t : L.Term α)
    (tokens : List (α ⊕ (Σ n, L.Functions n))) :
    termStackCount (t.listEncode ++ tokens) = (termStackCount tokens).map Nat.succ := by
  induction t generalizing tokens with
  | var => rfl
  | @func n f ts ih =>
    have args (is : List (Fin n)) :
        termStackCount ((is.flatMap fun i => (ts i).listEncode) ++ tokens) =
          (termStackCount tokens).map (· + is.length) := by
      induction is with
      | nil =>
        cases h : termStackCount tokens <;> simp [h]
      | cons i is hi =>
        rw [List.flatMap_cons, List.append_assoc, ih i, hi]
        cases termStackCount tokens <;> simp [Nat.succ_eq_add_one, Nat.add_assoc]
    rw [Term.listEncode, List.cons_append, termStackCount, args]
    cases termStackCount tokens with
    | none => rfl
    | some k => simp

private theorem termStackCount_decode_exact {α : Type*}
    (tokens : List (α ⊕ (Σ n, L.Functions n))) {d : ℕ} (h : termStackCount tokens = some d) :
    (Term.listDecode tokens).length = d ∧
      (Term.listDecode tokens).flatMap Term.listEncode = tokens := by
  induction tokens generalizing d with
  | nil => simpa [termStackCount, Term.listDecode, eq_comm] using h
  | cons t tokens ih =>
    cases hc : termStackCount tokens with
    | none => cases t <;> simp [termStackCount, hc] at h
    | some k =>
      obtain ⟨hl, he⟩ := ih hc
      cases t with
      | inl a =>
        simp only [termStackCount, hc, Option.map_some, Option.some.injEq] at h
        exact ⟨(by simpa [Term.listDecode, hl, Nat.succ_eq_add_one] using h),
          by simp [Term.listDecode, Term.listEncode, he]⟩
      | inr sym =>
        obtain ⟨n, f⟩ := sym
        simp only [termStackCount, hc, Option.bind_some] at h
        split at h
        · rename_i hn
          have hn' : n ≤ (Term.listDecode tokens).length := by rw [hl]; exact hn
          have args : ((List.finRange n).map fun i => (Term.listDecode tokens)[i]) =
              (Term.listDecode tokens).take n := by
            apply List.ext_getElem
            · simp [List.length_take_of_le hn']
            · intro i h₁ h₂
              simp
          simp only [Term.listDecode, hn', ↓reduceDIte, Option.some.injEq] at h ⊢
          constructor
          · simpa [hl, Nat.succ_eq_add_one] using h
          · simp only [List.flatMap_cons, Term.listEncode, List.cons_append]
            rw [← List.flatMap_map, args, ← List.flatMap_append, List.take_append_drop, he]
        · contradiction

private theorem termStackCount_single_iff {α : Type*} (tokens : List (α ⊕ (Σ n, L.Functions n))) :
    termStackCount tokens = some 1 ↔ ∃ t : L.Term α, t.listEncode = tokens := by
  constructor
  · intro h
    obtain ⟨hl, he⟩ := termStackCount_decode_exact tokens h
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
    exact ⟨t, by simpa [ht] using he⟩
  · rintro ⟨t, rfl⟩
    have h := termStackCount_push t []
    simpa [termStackCount] using h

@[instance_reducible] private def functionEncoding (A : FiniteAlphabet L) :
    Encodable (Σ n, L.Functions n) :=
  Encodable.ofLeftInjection (fun f => A.index (.inl f))
    (fun i => (A.index.symm i).getLeft?) (fun f => by simp)

private theorem decode_fin_cases (k n : ℕ) : Encodable.decode (α := Fin k) n =
    if h : n < k then some ⟨n, h⟩ else none := by
  rw [show Encodable.decode (α := Fin k) n =
    (Encodable.decodeSubtype n).map Fin.equivSubtype.symm by
      rw [Fin.encodable, Encodable.decode_ofEquiv]
      rfl]
  by_cases h : n < k <;> simp [Encodable.decodeSubtype, h]

-- Each table cell reports a function's arity, or `none` when the numbered symbol is a relation.
private def functionArities (A : FiniteAlphabet L) : List (Option ℕ) :=
  (List.finRange A.size).map fun i => (A.index.symm i).getLeft?.map Sigma.fst

private def functionDemand (A : FiniteAlphabet L) (n : ℕ) : Option ℕ :=
  A.functionArities[n]?.join

private theorem functionDemand_eq (A : FiniteAlphabet L) (n : ℕ) :
    A.functionDemand n = ((@Encodable.decode _ (functionEncoding A) n).map Sigma.fst) := by
  change A.functionArities[n]?.join =
    (((Encodable.decode (α := Fin A.size) n).bind fun i =>
      (A.index.symm i).getLeft?).map Sigma.fst)
  rw [decode_fin_cases]
  by_cases h : n < A.size <;> simp [functionArities, h]

private theorem primrec_functionDemand (A : FiniteAlphabet L) : Primrec A.functionDemand := by
  refine (Primrec.list_getElem?₁ A.functionArities).option_bind (Primrec.snd.to₂) |>.of_eq ?_
  intro n
  unfold functionDemand
  cases A.functionArities[n]? <;> rfl

-- Recover the number of subterms a prefix token consumes. An out-of-scope variable or
-- an index not naming a function cannot be used as a term token.
private def termDemand (A : FiniteAlphabet L) (k n : ℕ) : Option ℕ :=
  bif n.bodd then A.functionDemand n.div2 else
    bif n.div2.bodd then (if n.div2.div2 < k then some 0 else none) else none

private theorem termDemand_eq (A : FiniteAlphabet L) (k n : ℕ) :
    letI := functionEncoding A
    A.termDemand k n =
      (Encodable.decode (α := (Empty ⊕ Fin k) ⊕ (Σ a, L.Functions a)) n).map
        (Sum.elim (fun _ => 0) Sigma.fst) := by
  let _ := functionEncoding A
  have empty (x : ℕ) : Encodable.decode (α := Empty) x = none := by
    cases Encodable.decode (α := Empty) x with
    | none => rfl
    | some e => exact e.elim
  cases hn : n.bodd with
  | true =>
    simp [termDemand, Encodable.decodeSum, hn, A.functionDemand_eq, Option.map_map,
      Function.comp_def]
  | false =>
    cases hn' : n.div2.bodd <;>
      simp [termDemand, Encodable.decodeSum, hn, hn', empty, decode_fin_cases]

private theorem primrec_termDemand (A : FiniteAlphabet L) : Primrec₂ A.termDemand := by
  let h : Primrec (fun p : ℕ × ℕ => p.2.div2) := Primrec.nat_div2.comp Primrec.snd
  let h' := Primrec.nat_div2.comp h
  exact (Primrec.cond (Primrec.nat_bodd.comp Primrec.snd) (A.primrec_functionDemand.comp h)
    (Primrec.cond (Primrec.nat_bodd.comp h)
      (Primrec.ite (Primrec.nat_lt.comp h' Primrec.fst)
        (Primrec.const (some 0)) (Primrec.const none))
      (Primrec.const none))).to₂

-- Proof premises may use natural-number names for free variables; the bound-variable
-- and function-symbol branches still use the same structural codes.
private def openTermDemand (A : FiniteAlphabet L) (k n : ℕ) : Option ℕ :=
  bif n.bodd then A.functionDemand n.div2 else
    bif n.div2.bodd then (if n.div2.div2 < k then some 0 else none) else some 0

private theorem openTermDemand_eq (A : FiniteAlphabet L) (k n : ℕ) :
    letI := functionEncoding A
    A.openTermDemand k n =
      (Encodable.decode (α := (ℕ ⊕ Fin k) ⊕ (Σ a, L.Functions a)) n).map
        (Sum.elim (fun _ => 0) Sigma.fst) := by
  let _ := functionEncoding A
  cases hn : n.bodd with
  | true =>
    simp [openTermDemand, Encodable.decodeSum, hn, A.functionDemand_eq, Option.map_map,
      Function.comp_def]
  | false =>
    cases hd : n.div2.bodd <;>
      simp [openTermDemand, Encodable.decodeSum, hn, hd, decode_fin_cases]

private theorem primrec_openTermDemand (A : FiniteAlphabet L) : Primrec₂ A.openTermDemand := by
  let h : Primrec (fun p : ℕ × ℕ => p.2.div2) := Primrec.nat_div2.comp Primrec.snd
  let h' := Primrec.nat_div2.comp h
  exact (Primrec.cond (Primrec.nat_bodd.comp Primrec.snd) (A.primrec_functionDemand.comp h)
    (Primrec.cond (Primrec.nat_bodd.comp h)
      (Primrec.ite (Primrec.nat_lt.comp h' Primrec.fst)
        (Primrec.const (some 0)) (Primrec.const none)) (Primrec.const (some 0)))).to₂

private def extendTermStack (arity depth : Option ℕ) : Option ℕ := do
  let d ← depth
  let n ← arity
  if n ≤ d then some (d - n + 1) else none

private theorem primrec_extendTermStack : Primrec₂ extendTermStack := by
  let bump (p : ℕ × ℕ) : Option ℕ := if p.1 ≤ p.2 then some (p.2 - p.1 + 1) else none
  have hb : Primrec bump := Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd)
    (Primrec.option_some.comp (Primrec.succ.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))
    (Primrec.const none)
  have h₁ : Primrec₂ (fun (a : Option ℕ) d => a.bind fun n => bump (n, d)) :=
    (Primrec.fst.option_bind
      (hb.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂).to₂
  exact (Primrec.snd.option_bind (h₁.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

-- Check a list of raw prefix tokens at a given scope, retaining only the depth of the stack.
private def checkTermStack (A : FiniteAlphabet L) (k : ℕ) (tokens : List ℕ) : Option ℕ :=
  tokens.foldr (fun n d => extendTermStack (A.termDemand k n) d) (some 0)

private theorem primrec_checkTermStack (A : FiniteAlphabet L) : Primrec₂ A.checkTermStack :=
  (Primrec.list_foldr Primrec.snd (Primrec.const (some 0))
    (primrec_extendTermStack.comp
      (A.primrec_termDemand.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

private theorem checkTermStack_encode_tokens (A : FiniteAlphabet L) (k : ℕ)
    (ts : List ((Empty ⊕ Fin k) ⊕ (Σ a, L.Functions a))) :
    letI := functionEncoding A
    A.checkTermStack k (ts.map Encodable.encode) = termStackCount ts := by
  let _ := functionEncoding A
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, checkTermStack, List.foldr_cons, ← checkTermStack, ih, A.termDemand_eq]
    rw [Encodable.encodek]
    cases t with
    | inl a =>
      cases h : termStackCount ts <;> simp [extendTermStack, termStackCount, h]
    | inr f =>
      obtain ⟨n, f⟩ := f
      rfl

private def checkOpenTermStack (A : FiniteAlphabet L) (k : ℕ) (ts : List ℕ) : Option ℕ :=
  ts.foldr (fun n d => extendTermStack (A.openTermDemand k n) d) (some 0)

private theorem primrec_checkOpenTermStack (A : FiniteAlphabet L) : Primrec₂ A.checkOpenTermStack :=
  (Primrec.list_foldr Primrec.snd (Primrec.const (some 0))
    (primrec_extendTermStack.comp
      (A.primrec_openTermDemand.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

private theorem checkOpenTermStack_encode (A : FiniteAlphabet L) (k : ℕ)
    (ts : List ((ℕ ⊕ Fin k) ⊕ (Σ a, L.Functions a))) :
    letI := functionEncoding A
    A.checkOpenTermStack k (ts.map Encodable.encode) = termStackCount ts := by
  let _ := functionEncoding A
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, checkOpenTermStack, List.foldr_cons, ← checkOpenTermStack,
      ih, A.openTermDemand_eq, Encodable.encodek]
    cases t with
    | inl a =>
      cases h : termStackCount ts <;> simp [extendTermStack, termStackCount, h]
    | inr f =>
      obtain ⟨n, f⟩ := f
      rfl

-- Sum and finite-index encodings have no extra representatives on successful decoding.
private theorem encode_of_decode_sum {α β : Type*} [Encodable α] [Encodable β]
    (left : ∀ n (a : α), Encodable.decode n = some a → Encodable.encode a = n)
    (right : ∀ n (b : β), Encodable.decode n = some b → Encodable.encode b = n)
    (n : ℕ) (x : α ⊕ β) (h : Encodable.decode n = some x) : Encodable.encode x = n := by
  have hn := Nat.bodd_add_div2 n
  cases hb : n.bodd with
  | false =>
    rw [Encodable.decode_sum_val, Encodable.decodeSum, hb] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Encodable.encode_inl, left _ _ ha]
    simpa only [hb, Bool.toNat_false, Nat.zero_add] using hn
  | true =>
    rw [Encodable.decode_sum_val, Encodable.decodeSum, hb] at h
    obtain ⟨b, h', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Encodable.encode_inr, right _ _ h']
    simp only [hb, Bool.toNat_true] at hn
    omega

private theorem encode_of_decode_fin (k n : ℕ) (i : Fin k)
    (h : Encodable.decode n = some i) : Encodable.encode i = n := by
  rw [decode_fin_cases] at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · cases h

private theorem encode_of_decode_function (A : FiniteAlphabet L) (n : ℕ)
    (f : Σ k, L.Functions k) (h : @Encodable.decode _ (functionEncoding A) n = some f) :
    @Encodable.encode _ (functionEncoding A) f = n := by
  change ((Encodable.decode (α := Fin A.size) n).bind fun i =>
    (A.index.symm i).getLeft?) = some f at h
  rw [decode_fin_cases] at h
  split at h
  · rename_i hn
    have hf : A.index.symm ⟨n, hn⟩ = .inl f := by
      change (A.index.symm ⟨n, hn⟩).getLeft? = some f at h
      cases hs : A.index.symm ⟨n, hn⟩ <;> simp_all
    change (A.index (.inl f)).val = n
    rw [← hf, A.index.apply_symm_apply]
  · cases h

private theorem encode_of_decode_termToken (A : FiniteAlphabet L) (k n : ℕ)
    (t : (Empty ⊕ Fin k) ⊕ (Σ a, L.Functions a)) :
    letI := functionEncoding A
    Encodable.decode n = some t → Encodable.encode t = n := by
  let _ := functionEncoding A
  exact encode_of_decode_sum
    (encode_of_decode_sum (fun _ e => e.elim) (encode_of_decode_fin k))
    (A.encode_of_decode_function) n t

private theorem encode_of_decode_openTermToken (A : FiniteAlphabet L) (k n : ℕ)
    (t : (ℕ ⊕ Fin k) ⊕ (Σ a, L.Functions a)) :
    letI := functionEncoding A
    Encodable.decode n = some t → Encodable.encode t = n := by
  let _ := functionEncoding A
  have natCode (n m : ℕ) (h : Encodable.decode n = some m) : Encodable.encode m = n :=
    (Option.some.inj h).symm
  exact encode_of_decode_sum (encode_of_decode_sum natCode (encode_of_decode_fin k))
    A.encode_of_decode_function n t

private theorem checkOpenTermStack_decode (A : FiniteAlphabet L) (k : ℕ)
    (tokens : List ℕ) {d : ℕ} (h : A.checkOpenTermStack k tokens = some d) :
    letI := functionEncoding A
    ∃ ts : List ((ℕ ⊕ Fin k) ⊕ (Σ a, L.Functions a)),
      ts.map Encodable.encode = tokens ∧ termStackCount ts = some d := by
  let _ := functionEncoding A
  induction tokens generalizing d with
  | nil => exact ⟨[], rfl, h⟩
  | cons n tokens ih =>
    have hl := h
    rw [checkOpenTermStack, List.foldr_cons, ← checkOpenTermStack, A.openTermDemand_eq] at hl
    cases hd : A.checkOpenTermStack k tokens with
    | none => simp [extendTermStack, hd] at hl
    | some j =>
      cases ht : Encodable.decode (α := (ℕ ⊕ Fin k) ⊕ (Σ a, L.Functions a)) n with
      | none => simp [extendTermStack, hd, ht] at hl
      | some t =>
        obtain ⟨ts, hrs, _⟩ := ih hd
        have he : (t :: ts).map Encodable.encode = n :: tokens := by
          rw [List.map_cons, A.encode_of_decode_openTermToken k n t ht, hrs]
        exact ⟨t :: ts, he, by rw [← A.checkOpenTermStack_encode k, he]; exact h⟩

private theorem checkOpenTermStack_single_iff (A : FiniteAlphabet L) (k : ℕ)
    (tokens : List ℕ) :
    letI := functionEncoding A
    A.checkOpenTermStack k tokens = some 1 ↔
      ∃ t : L.Term (ℕ ⊕ Fin k), t.listEncode.map Encodable.encode = tokens := by
  let _ := functionEncoding A
  constructor
  · intro h
    obtain ⟨ts, ht, hs⟩ := A.checkOpenTermStack_decode k tokens h
    obtain ⟨t, he⟩ := (termStackCount_single_iff ts).mp hs
    exact ⟨t, (congrArg (List.map Encodable.encode) he).trans ht⟩
  · rintro ⟨t, rfl⟩
    rw [A.checkOpenTermStack_encode]
    exact (termStackCount_single_iff _).mpr ⟨t, rfl⟩

private theorem checkTermStack_decode_tokens (A : FiniteAlphabet L) (k : ℕ)
    (tokens : List ℕ) {d : ℕ} (h : A.checkTermStack k tokens = some d) :
    letI := functionEncoding A
    ∃ ts : List ((Empty ⊕ Fin k) ⊕ (Σ a, L.Functions a)),
      ts.map Encodable.encode = tokens ∧ termStackCount ts = some d := by
  let _ := functionEncoding A
  induction tokens generalizing d with
  | nil => exact ⟨[], rfl, h⟩
  | cons n tokens ih =>
    have h' := h
    rw [checkTermStack, List.foldr_cons, ← checkTermStack, A.termDemand_eq] at h'
    cases hd : A.checkTermStack k tokens with
    | none => simp [extendTermStack, hd] at h'
    | some j =>
      cases ht : Encodable.decode (α := (Empty ⊕ Fin k) ⊕ (Σ a, L.Functions a)) n with
      | none => simp [extendTermStack, hd, ht] at h'
      | some t =>
        obtain ⟨ts, hrs, _⟩ := ih hd
        have hc : (t :: ts).map Encodable.encode = n :: tokens := by
          rw [List.map_cons, A.encode_of_decode_termToken k n t ht, hrs]
        exact ⟨t :: ts, hc, by rw [← A.checkTermStack_encode_tokens k, hc]; exact h⟩

private theorem checkTermStack_single_iff (A : FiniteAlphabet L) (k : ℕ) (tokens : List ℕ) :
    letI := functionEncoding A
    A.checkTermStack k tokens = some 1 ↔
      ∃ t : L.Term (Empty ⊕ Fin k), t.listEncode.map Encodable.encode = tokens := by
  let _ := functionEncoding A
  constructor
  · intro h
    obtain ⟨ts, hc, hd⟩ := A.checkTermStack_decode_tokens k tokens h
    obtain ⟨t, ht⟩ := (termStackCount_single_iff ts).mp hd
    exact ⟨t, ht ▸ hc⟩
  · rintro ⟨t, rfl⟩
    rw [A.checkTermStack_encode_tokens k]
    exact (termStackCount_single_iff _).mpr ⟨t, rfl⟩

-- The even outer tag denotes a scoped term; the paired payload is its scope and token list.
private def termCodeScopeBy (check : ℕ → List ℕ → Option ℕ) (n : ℕ) : Option ℕ :=
  let p := n.div2.unpair
  bif n.bodd then none else
    if (Encodable.decode₂ (List ℕ) p.2).bind (check p.1) = some 1 then some p.1 else none

private theorem primrec_termCodeScopeBy {check : ℕ → List ℕ → Option ℕ}
    (hc : Primrec₂ check) : Primrec (termCodeScopeBy check) := by
  let pair := Primrec.unpair.comp Primrec.nat_div2
  let scope := Primrec.fst.comp pair
  let payload := Primrec.snd.comp pair
  have stack : Primrec (fun n : ℕ => (Encodable.decode₂ (List ℕ) n.div2.unpair.2).bind
      (check n.div2.unpair.1)) :=
    (Primrec.decode₂.comp payload).option_bind
      (hc.comp (scope.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.cond Primrec.nat_bodd (Primrec.const none)
    (Primrec.ite (Primrec.eq.comp stack (Primrec.const (some 1)))
      (Primrec.option_some.comp scope) (Primrec.const none))

private theorem termCodeScopeBy_eq_some_iff {check : ℕ → List ℕ → Option ℕ}
    {T : ℕ → Type*} (tokensOf : (k : ℕ) → T k → List ℕ)
    (valid : ∀ k l, check k l = some 1 ↔ ∃ t : T k, tokensOf k t = l) (n k : ℕ) :
    termCodeScopeBy check n = some k ↔
      ∃ t : T k, n = 2 * Nat.pair k (Encodable.encode (tokensOf k t)) := by
  constructor
  · intro h
    have hn : n.bodd = false := by
      cases hb : n.bodd
      · rfl
      · simp [termCodeScopeBy, hb] at h
    let p := n.div2.unpair
    change (bif n.bodd then none else
      if (Encodable.decode₂ (List ℕ) p.2).bind (check p.1) = some 1
        then some p.1 else none) = some k at h
    rw [hn] at h
    simp only [Bool.cond_false] at h
    split at h
    · rename_i hstack
      have hscope := Option.some.inj h
      obtain ⟨l, hl, hs⟩ := Option.bind_eq_some_iff.mp hstack
      obtain ⟨t, ht⟩ := (valid p.1 l).mp hs
      cases hscope
      refine ⟨t, ?_⟩
      rw [ht, Encodable.decode₂_eq_some.mp hl]
      change n = 2 * Nat.pair n.div2.unpair.1 n.div2.unpair.2
      rw [Nat.pair_unpair]
      simpa only [hn, Bool.toNat_false, Nat.zero_add] using (Nat.bodd_add_div2 n).symm
    · cases h
  · rintro ⟨t, rfl⟩
    let l := tokensOf k t
    have hs := (valid k l).mpr ⟨t, rfl⟩
    simp [termCodeScopeBy, Nat.div2_val, l, Nat.unpair_pair, hs]

private def termCodeScope (A : FiniteAlphabet L) : ℕ → Option ℕ :=
  termCodeScopeBy A.checkTermStack

private theorem primrec_termCodeScope (A : FiniteAlphabet L) : Primrec A.termCodeScope :=
  primrec_termCodeScopeBy A.primrec_checkTermStack

private theorem termCodeScope_eq_some_iff (A : FiniteAlphabet L) (n k : ℕ) :
    letI := functionEncoding A
    A.termCodeScope n = some k ↔ ∃ t : L.Term (Empty ⊕ Fin k),
      n = 2 * Nat.pair k (Encodable.encode (t.listEncode.map Encodable.encode)) := by
  let _ := functionEncoding A
  exact termCodeScopeBy_eq_some_iff (T := fun k => L.Term (Empty ⊕ Fin k))
    (fun _ t => t.listEncode.map Encodable.encode) A.checkTermStack_single_iff n k

private def openTermCodeScope (A : FiniteAlphabet L) : ℕ → Option ℕ :=
  termCodeScopeBy A.checkOpenTermStack

private theorem primrec_openTermCodeScope (A : FiniteAlphabet L) : Primrec A.openTermCodeScope :=
  primrec_termCodeScopeBy A.primrec_checkOpenTermStack

private theorem openTermCodeScope_eq_some_iff (A : FiniteAlphabet L) (n k : ℕ) :
    letI := functionEncoding A
    A.openTermCodeScope n = some k ↔ ∃ t : L.Term (ℕ ⊕ Fin k),
      n = 2 * Nat.pair k (Encodable.encode (t.listEncode.map Encodable.encode)) := by
  let _ := functionEncoding A
  exact termCodeScopeBy_eq_some_iff (T := fun k => L.Term (ℕ ⊕ Fin k))
    (fun _ t => t.listEncode.map Encodable.encode) A.checkOpenTermStack_single_iff n k

-- The prefix list makes instantiation a local rewrite on its variable tokens.
private def numericTermTokens (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    (t : L.Term α) : List ℕ :=
  letI := functionEncoding A
  t.listEncode.map Encodable.encode

private theorem numericTermTokens_func (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    A.numericTermTokens (.func f ts) =
      (2 * (A.index (.inl ⟨n, f⟩)).val + 1) ::
        (List.finRange n).flatMap (fun i => A.numericTermTokens (ts i)) := by
  let _ := functionEncoding A
  simp only [numericTermTokens, Term.listEncode, List.map_cons, List.map_flatMap]
  rfl

private theorem numericTermTokens_subst (A : FiniteAlphabet L) {α β : Type*}
    [Encodable α] [Encodable β] (f : α → L.Term β) (op : ℕ → List ℕ)
    (hvar : ∀ a, op (2 * Encodable.encode a) = A.numericTermTokens (f a))
    (hfunc : ∀ (n : ℕ) (g : L.Functions n),
      op (2 * (A.index (.inl ⟨n, g⟩)).val + 1) = [2 * (A.index (.inl ⟨n, g⟩)).val + 1])
    (t : L.Term α) :
    (A.numericTermTokens t).flatMap op = A.numericTermTokens (t.subst f) := by
  induction t with
  | var a =>
    let _ := functionEncoding A
    simpa only [numericTermTokens, Term.listEncode, List.map_cons, List.map_nil,
      Encodable.encode_inl, List.flatMap_cons, List.flatMap_nil, List.append_nil, Term.subst]
      using hvar a
  | @func n g ts ih =>
    rw [Term.subst, A.numericTermTokens_func, A.numericTermTokens_func, List.flatMap_cons, hfunc]
    simp only [List.singleton_append, List.cons.injEq, true_and]
    induction List.finRange n with
    | nil => rfl
    | cons i is hil =>
      simp only [List.flatMap_cons, List.flatMap_append, ih i, hil]

private def instantiateTermToken (replacement : List ℕ) (n : ℕ) : List ℕ :=
  if n = 2 then replacement else if n % 4 = 2 then [n - 4] else [n]

private theorem primrec_instantiateTermToken : Primrec₂ instantiateTermToken := by
  have hn : Primrec (fun p : List ℕ × ℕ => p.2 - 4) :=
    Primrec.nat_sub.comp Primrec.snd (Primrec.const 4)
  have hc : Primrec (fun p : List ℕ × ℕ => p.2 % 4) :=
    Primrec.nat_mod.comp Primrec.snd (Primrec.const 4)
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) Primrec.fst
    (Primrec.ite (Primrec.eq.comp hc (Primrec.const 2))
      (Primrec.list_cons.comp hn (Primrec.const []))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).to₂

private theorem primrec_flatMap_instantiateTermToken :
    Primrec₂ (fun (replacement ts : List ℕ) => ts.flatMap (instantiateTermToken replacement)) :=
  (Primrec.list_flatMap Primrec.snd
    (primrec_instantiateTermToken.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

private theorem numericTermTokens_relabel_inl (A : FiniteAlphabet L) (t : L.Term ℕ)
    (m k : ℕ) :
    A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin m)) =
      A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin k)) := by
  induction t with
  | var a => rfl
  | @func n f ts ih =>
    simp only [Term.relabel, A.numericTermTokens_func]
    congr 1
    exact congrArg (fun g : Fin n → List ℕ => (List.finRange n).flatMap g) (funext ih)

-- For well-scoped terms the only replaced token is bound variable zero; all other bound
-- variables drop by one. The replacement's token list is independent of its ambient scope.
private theorem instantiateTermToken_correct (A : FiniteAlphabet L) (t : L.Term ℕ)
    {m : ℕ} (s : L.Term (ℕ ⊕ Fin (m + 1))) :
    (A.numericTermTokens s).flatMap
      (instantiateTermToken (A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))) =
      A.numericTermTokens (Cslib.Logic.FOL.instantiateTerm t s) := by
  unfold Cslib.Logic.FOL.instantiateTerm
  apply A.numericTermTokens_subst
  · rintro (a | i)
    · change instantiateTermToken _ (2 * (2 * a)) = [2 * (2 * a)]
      have h₁ : 2 * (2 * a) ≠ 2 := by omega
      have h₂ : 2 * (2 * a) % 4 ≠ 2 := by omega
      simp only [instantiateTermToken, h₁, h₂, ite_false]
    · refine Fin.cases ?_ (fun j => ?_) i
      · change instantiateTermToken _ 2 =
          A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin m))
        simp only [instantiateTermToken, ite_true]
        exact A.numericTermTokens_relabel_inl t 0 m
      · change instantiateTermToken _ (2 * (2 * (j.val + 1) + 1)) = [2 * (2 * j.val + 1)]
        have h₁ : 2 * (2 * (j.val + 1) + 1) ≠ 2 := by omega
        have h₂ : 2 * (2 * (j.val + 1) + 1) % 4 = 2 := by omega
        simp only [instantiateTermToken, h₁, ite_false, h₂, ite_true, List.cons.injEq, and_true]
        omega
  · intro n g
    let i := (A.index (.inl ⟨n, g⟩)).val
    have h₁ : 2 * i + 1 ≠ 2 := by omega
    have h₂ : (2 * i + 1) % 4 ≠ 2 := by omega
    change instantiateTermToken _ (2 * i + 1) = [2 * i + 1]
    simp only [instantiateTermToken, h₁, h₂, ite_false]

private def instantiateScopedTermCode (replacement : List ℕ) (n : ℕ) : ℕ :=
  let p := n.div2.unpair
  let ts := (Encodable.decode (α := List ℕ) p.2).getD []
  2 * Nat.pair (p.1 - 1) (Encodable.encode (ts.flatMap (instantiateTermToken replacement)))

private theorem primrec_instantiateScopedTermCode : Primrec₂ instantiateScopedTermCode := by
  let P := List ℕ × ℕ
  let input : Primrec (Prod.snd : P → ℕ) := Primrec.snd
  let unpack := Primrec.unpair.comp (Primrec.nat_div2.comp input)
  have scope := Primrec.nat_sub.comp (Primrec.fst.comp unpack) (Primrec.const 1)
  have tokens := Primrec.option_getD.comp
    (Primrec.decode.comp (Primrec.snd.comp unpack)) (Primrec.const ([] : List ℕ))
  have output := primrec_flatMap_instantiateTermToken.comp Primrec.fst tokens
  exact (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec₂.natPair.comp scope (Primrec.encode.comp output))).to₂

private def scopedTermToken (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    {k : ℕ} (t : L.Term (α ⊕ Fin k)) : ℕ :=
  2 * Nat.pair k (Encodable.encode (A.numericTermTokens t))

private abbrev openTermToken (A : FiniteAlphabet L) {k : ℕ} (t : L.Term (ℕ ⊕ Fin k)) : ℕ :=
  A.scopedTermToken t

private def ExactTermScope (A : FiniteAlphabet L) (α : Type*) [Encodable α]
    (scope : ℕ → Option ℕ) : Prop :=
  ∀ n k, scope n = some k ↔ ∃ t : L.Term (α ⊕ Fin k), A.scopedTermToken t = n

private theorem exactTermScope_closed (A : FiniteAlphabet L) :
    A.ExactTermScope Empty A.termCodeScope := by
  intro n k
  simpa only [scopedTermToken, numericTermTokens, eq_comm] using A.termCodeScope_eq_some_iff n k

private theorem exactTermScope_open (A : FiniteAlphabet L) :
    A.ExactTermScope ℕ A.openTermCodeScope := by
  intro n k
  simpa only [scopedTermToken, numericTermTokens, eq_comm] using
    A.openTermCodeScope_eq_some_iff n k

private theorem instantiateScopedTermCode_correct (A : FiniteAlphabet L) (t : L.Term ℕ)
    {m : ℕ} (s : L.Term (ℕ ⊕ Fin (m + 1))) :
    instantiateScopedTermCode (A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
        (A.openTermToken s) = A.openTermToken (Cslib.Logic.FOL.instantiateTerm t s) := by
  have hd (x : ℕ) : (2 * x).div2 = x := by
    rw [Nat.div2_val]
    exact Nat.mul_div_cancel_left x (by decide)
  simp only [instantiateScopedTermCode, openTermToken, scopedTermToken, hd, Nat.unpair_pair,
    Encodable.encodek, Option.getD_some, Nat.add_sub_cancel, A.instantiateTermToken_correct t s]

private theorem free_mem_numericTermTokens (A : FiniteAlphabet L) {k : ℕ}
    (t : L.Term (ℕ ⊕ Fin k)) (x : ℕ) :
    4 * x ∈ A.numericTermTokens t ↔ x ∈ t.varFinsetLeft := by
  let _ := functionEncoding A
  induction t with
  | var a =>
    rcases a with y | i
    · have hy : (2 * (2 * y) : ℕ) = 4 * y := by omega
      change (4 * x ∈ [2 * (2 * y)]) ↔ x ∈ ({y} : Finset ℕ)
      simp only [hy, List.mem_singleton, Finset.mem_singleton]
      omega
    · have hi : (4 * x : ℕ) ≠ 2 * (2 * i.val + 1) := by omega
      change (4 * x ∈ [2 * (2 * i.val + 1)]) ↔ x ∈ (∅ : Finset ℕ)
      simp [hi]
  | @func n f ts ih =>
    have hne : (4 * x : ℕ) ≠ 2 * (A.index (.inl ⟨n, f⟩)).val + 1 := by omega
    simp only [A.numericTermTokens_func, List.mem_cons, hne, false_or, List.mem_flatMap,
      List.mem_finRange, true_and, Term.varFinsetLeft, Finset.mem_biUnion,
      Finset.mem_univ, ih]

private def termTokenUsesFree (x n : ℕ) : Bool :=
  decide (n % 2 = 0) &&
    ((Encodable.decode (α := List ℕ) n.div2.unpair.2).getD []).any (fun a => decide (a = 4 * x))

private theorem primrec_termTokenUsesFree : Primrec₂ termTokenUsesFree := by
  let P := ℕ × ℕ
  let snd : Primrec (Prod.snd : P → ℕ) := Primrec.snd
  have payload := Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div2.comp snd))
  have tokens := Primrec.option_getD.comp
    (Primrec.decode.comp payload) (Primrec.const ([] : List ℕ))
  have x : Primrec (fun p : P × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have code := Primrec.nat_mul.comp (Primrec.const 4) x
  have hit := Primrec.list_any tokens ((Primrec.eq.comp Primrec.snd code).decide).to₂
  have even := (Primrec.eq.comp (Primrec.nat_mod.comp snd (Primrec.const 2))
    (Primrec.const 0)).decide
  exact (Primrec.and.comp even hit).to₂

private theorem termTokenUsesFree_correct (A : FiniteAlphabet L) {k : ℕ}
    (x : ℕ) (s : L.Term (ℕ ⊕ Fin k)) :
    termTokenUsesFree x (A.openTermToken s) = true ↔ x ∈ s.varFinsetLeft := by
  have hd (n : ℕ) : (2 * n).div2 = n := by
    rw [Nat.div2_val]
    exact Nat.mul_div_cancel_left n (by decide)
  simp only [termTokenUsesFree, openTermToken, scopedTermToken, hd, Nat.unpair_pair,
    Encodable.encodek, Option.getD_some]
  have he (n : ℕ) : 2 * n % 2 = 0 := by omega
  simp only [he, decide_true, Bool.true_and, List.any_eq_true, decide_eq_true_eq]
  rw [← A.free_mem_numericTermTokens s x]
  exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun h => ⟨_, h, rfl⟩⟩

-- A relation marker is followed by a scope numeral; other numerals encode operators
-- (3 and 7) or falsum with the scope (11 and above). The output accumulates in reverse.
private def instantiateFormulaStep (replacement : List ℕ) (state : Bool × List ℕ)
    (n : ℕ) : Bool × List ℕ :=
  (decide (n % 4 = 1), (bif state.1 then n - 4 else
    if n % 2 = 0 then instantiateScopedTermCode replacement n else
      bif decide (n % 4 = 3) && decide (7 < n) then n - 4 else n) :: state.2)

private theorem primrec_instantiateFormulaStep : Primrec₂
    (fun (replacement : List ℕ) (p : (Bool × List ℕ) × ℕ) =>
      instantiateFormulaStep replacement p.1 p.2) := by
  let P := List ℕ × ((Bool × List ℕ) × ℕ)
  have n : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have st : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have r4 := Primrec.nat_mod.comp n (Primrec.const 4)
  have r2 := Primrec.nat_mod.comp n (Primrec.const 2)
  have lower := Primrec.nat_sub.comp n (Primrec.const 4)
  have guard := Primrec.and.comp (Primrec.eq.comp r4 (Primrec.const 3)).decide
    (Primrec.nat_lt.comp (Primrec.const 7) n).decide
  have emit := Primrec.cond (Primrec.fst.comp st) lower
    (Primrec.ite (Primrec.eq.comp r2 (Primrec.const 0))
      (primrec_instantiateScopedTermCode.comp Primrec.fst n)
      (Primrec.cond guard lower n))
  exact (Primrec.pair (Primrec.eq.comp r4 (Primrec.const 1)).decide
    (Primrec.list_cons.comp emit (Primrec.snd.comp st))).to₂

private def instantiateFormulaTokens (replacement ts : List ℕ) : List ℕ :=
  (ts.foldl (instantiateFormulaStep replacement) (false, [])).2.reverse

private theorem primrec_instantiateFormulaTokens : Primrec₂ instantiateFormulaTokens :=
  (Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.list_foldl Primrec.snd
    (Primrec.const (false, [])) (primrec_instantiateFormulaStep.comp
      (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂))).to₂

private theorem instantiateFormulaStep_imp (r acc : List ℕ) :
    instantiateFormulaStep r (false, acc) 3 = (false, 3 :: acc) := rfl

private theorem instantiateFormulaStep_all (r acc : List ℕ) :
    instantiateFormulaStep r (false, acc) 7 = (false, 7 :: acc) := rfl

private theorem instantiateFormulaStep_relation (r acc : List ℕ) (n : ℕ) :
    instantiateFormulaStep r (false, acc) (4 * n + 1) = (true, (4 * n + 1) :: acc) := by
  have h₄ : (4 * n + 1) % 4 = 1 := by omega
  have h₂ : (4 * n + 1) % 2 ≠ 0 := by omega
  have h₁₃ : (1 : ℕ) ≠ 3 := by decide
  simp only [instantiateFormulaStep, h₄, h₂, decide_true, Bool.cond_false, ite_false,
    h₁₃, decide_false, Bool.false_and]

private theorem instantiateFormulaStep_scope (r acc : List ℕ) (k : ℕ) (flag : Bool)
    (h : flag = true ∨ 0 < k) :
    instantiateFormulaStep r (flag, acc) (4 * (k + 1) + 3) = (false, (4 * k + 3) :: acc) := by
  have h₄ : (4 * (k + 1) + 3) % 4 = 3 := by omega
  have h₂ : (4 * (k + 1) + 3) % 2 ≠ 0 := by omega
  have hs : 4 * (k + 1) + 3 - 4 = 4 * k + 3 := by omega
  rcases h with rfl | hk
  · simp [instantiateFormulaStep, h₄, hs]
  · have hn : 7 < 4 * (k + 1) + 3 := by omega
    cases flag <;> simp [instantiateFormulaStep, h₄, h₂, hs, hn]

private theorem instantiateFormulaStep_term (A : FiniteAlphabet L) (t : L.Term ℕ)
    {k : ℕ} (s : L.Term (ℕ ⊕ Fin (k + 1))) (acc : List ℕ) :
    instantiateFormulaStep (A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
        (false, acc) (A.openTermToken s) =
      (false, A.openTermToken (Cslib.Logic.FOL.instantiateTerm t s) :: acc) := by
  have h₄ : A.openTermToken s % 4 ≠ 1 := by unfold openTermToken scopedTermToken; omega
  have h₂ : A.openTermToken s % 2 = 0 := by unfold openTermToken scopedTermToken; omega
  simp only [instantiateFormulaStep, h₄, h₂, decide_false, Bool.cond_false, ite_true,
    A.instantiateScopedTermCode_correct]

private theorem instantiateFold_termList (A : FiniteAlphabet L) (t : L.Term ℕ)
    {k : ℕ} {ι : Type*} (terms : ι → L.Term (ℕ ⊕ Fin (k + 1)))
    (is : List ι) (acc : List ℕ) :
    ((is.map (A.openTermToken ∘ terms)).foldl
      (instantiateFormulaStep (A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))))
      (false, acc)) = (false,
      (is.map (fun i => A.openTermToken (Cslib.Logic.FOL.instantiateTerm t (terms i)))).reverse ++
        acc) := by
  induction is generalizing acc with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, Function.comp_apply, List.foldl_cons,
      A.instantiateFormulaStep_term t, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

@[instance_reducible] private def relationEncoding (A : FiniteAlphabet L) :
    Encodable (Σ n, L.Relations n) :=
  Encodable.ofLeftInjection (fun r => A.index (.inr r))
    (fun i => (A.index.symm i).getRight?) (fun r => by simp)

-- A relation row contains its arity; function rows or out-of-range indices fail.
private def relationArities (A : FiniteAlphabet L) : List (Option ℕ) :=
  (List.finRange A.size).map fun i => (A.index.symm i).getRight?.map Sigma.fst

private def relationDemand (A : FiniteAlphabet L) (n : ℕ) : Option ℕ :=
  A.relationArities[n]?.join

private theorem relationDemand_eq_some_iff (A : FiniteAlphabet L) (n k : ℕ) :
    A.relationDemand n = some k ↔ ∃ r : L.Relations k, (A.index (.inr ⟨k, r⟩)).val = n := by
  by_cases hn : n < A.size
  · have hlook : A.relationDemand n = (A.index.symm ⟨n, hn⟩).getRight?.map Sigma.fst := by
      simp [relationDemand, relationArities, hn]
    rw [hlook]
    constructor
    · intro hr
      obtain ⟨⟨j, r⟩, hrel, rfl⟩ := Option.map_eq_some_iff.mp hr
      have he : A.index.symm ⟨n, hn⟩ = .inr ⟨j, r⟩ := by
        cases hs : A.index.symm ⟨n, hn⟩ <;> simp_all
      refine ⟨r, ?_⟩
      have hh := (A.index.apply_symm_apply _).symm.trans (congrArg A.index he)
      exact (congrArg Fin.val hh).symm
    · rintro ⟨r, hr⟩
      have hi : A.index (.inr ⟨k, r⟩) = (⟨n, hn⟩ : Fin A.size) := Fin.ext hr
      rw [← hi, A.index.symm_apply_apply]
      rfl
  · have hnone : A.relationDemand n = none := by simp [relationDemand, relationArities, hn]
    rw [hnone]
    constructor
    · intro h
      cases h
    · rintro ⟨r, hr⟩
      exact (hn (hr ▸ (A.index (.inr ⟨k, r⟩)).isLt)).elim

private theorem primrec_relationDemand (A : FiniteAlphabet L) : Primrec A.relationDemand := by
  refine (Primrec.list_getElem?₁ A.relationArities).option_bind (Primrec.snd.to₂) |>.of_eq ?_
  intro n
  unfold relationDemand
  cases A.relationArities[n]? <;> rfl

-- Tags 1 modulo 4 carry a relation symbol; tags 3 modulo 4 carry a numeral.
private def relationCodeDemand (A : FiniteAlphabet L) (n : ℕ) : Option ℕ :=
  bif n.bodd then (bif n.div2.bodd then none else A.relationDemand n.div2.div2) else none

private theorem primrec_relationCodeDemand (A : FiniteAlphabet L) : Primrec A.relationCodeDemand :=
  Primrec.cond Primrec.nat_bodd (Primrec.cond (Primrec.nat_bodd.comp Primrec.nat_div2)
    (Primrec.const none) (A.primrec_relationDemand.comp (Primrec.nat_div2.comp Primrec.nat_div2)))
    (Primrec.const none)

private theorem relationCodeDemand_eq_some_iff (A : FiniteAlphabet L) (n k : ℕ) :
    A.relationCodeDemand n = some k ↔
      ∃ r : L.Relations k, n = 4 * (A.index (.inr ⟨k, r⟩)).val + 1 := by
  constructor
  · intro h
    have header : n.bodd = true ∧ n.div2.bodd = false := by
      cases hn : n.bodd <;> cases hd : n.div2.bodd <;> simp_all [relationCodeDemand]
    obtain ⟨hn, hd⟩ := header
    have h' : A.relationDemand n.div2.div2 = some k := by
      simpa only [relationCodeDemand, hn, hd, Bool.cond_true, Bool.cond_false] using h
    obtain ⟨r, hr⟩ := (A.relationDemand_eq_some_iff n.div2.div2 k).mp h'
    refine ⟨r, ?_⟩
    have h₁ := Nat.bodd_add_div2 n
    have h₂ := Nat.bodd_add_div2 n.div2
    simp only [hn, hd, Bool.toNat_true, Bool.toNat_false, Nat.zero_add] at h₁ h₂
    omega
  · rintro ⟨r, rfl⟩
    let q := (A.index (.inr ⟨k, r⟩)).val
    have hq : 4 * q + 1 = Nat.bit true (Nat.bit false q) := by
      simp only [Nat.bit_val, Bool.toNat_true, Bool.toNat_false, Nat.add_zero]
      omega
    change A.relationCodeDemand (4 * q + 1) = some k
    rw [hq]
    simp only [relationCodeDemand, Nat.bodd_bit, Nat.div2_bit, Bool.cond_true, Bool.cond_false]
    exact (A.relationDemand_eq_some_iff q k).mpr ⟨r, rfl⟩

private def numeralCode (n : ℕ) : Option ℕ :=
  bif n.bodd then (bif n.div2.bodd then some n.div2.div2 else none) else none

private theorem primrec_numeralCode : Primrec numeralCode :=
  Primrec.cond Primrec.nat_bodd (Primrec.cond (Primrec.nat_bodd.comp Primrec.nat_div2)
    (Primrec.option_some.comp (Primrec.nat_div2.comp Primrec.nat_div2)) (Primrec.const none))
    (Primrec.const none)

private theorem numeralCode_eq_some_iff (n k : ℕ) : numeralCode n = some k ↔ n = 4 * k + 3 := by
  constructor
  · intro h
    cases hn : n.bodd <;> cases hd : n.div2.bodd <;> simp [numeralCode, hn, hd] at h
    have h₁ := Nat.bodd_add_div2 n
    have h₂ := Nat.bodd_add_div2 n.div2
    simp only [hn, hd, Bool.toNat_true] at h₁ h₂
    omega
  · rintro rfl
    have hk : 4 * k + 3 = Nat.bit true (Nat.bit true k) := by
      simp only [Nat.bit_val, Bool.toNat_true]
      omega
    rw [hk]
    simp only [numeralCode, Nat.bodd_bit, Nat.div2_bit, Bool.cond_true]

private def termToken (A : FiniteAlphabet L) (k : ℕ) (t : L.Term (Empty ⊕ Fin k)) : ℕ :=
  letI := functionEncoding A
  2 * Nat.pair k (Encodable.encode (t.listEncode.map Encodable.encode))

private theorem termCodeScope_termToken (A : FiniteAlphabet L) (k : ℕ)
    (t : L.Term (Empty ⊕ Fin k)) : A.termCodeScope (A.termToken k t) = some k :=
  (A.termCodeScope_eq_some_iff _ k).mpr ⟨t, rfl⟩

private def termCodesAtBy (scope : ℕ → Option ℕ) (k : ℕ) (xs : List ℕ) : Bool :=
  xs.all fun x => decide (scope x = some k)

private theorem primrec_termCodesAtBy {scope : ℕ → Option ℕ} (hs : Primrec scope) :
    Primrec₂ (termCodesAtBy scope) :=
  (Primrec.list_all Primrec.snd
    ((Primrec.eq.comp (hs.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.fst))).decide).to₂).to₂

private def termCodesAt (A : FiniteAlphabet L) : ℕ → List ℕ → Bool :=
  termCodesAtBy A.termCodeScope

private theorem termCodesAtBy_iff {scope : ℕ → Option ℕ} {k : ℕ} {β : Type*}
    (code : β → ℕ) (reader : ∀ n, scope n = some k ↔ ∃ t, code t = n) (xs : List ℕ) :
    termCodesAtBy scope k xs = true ↔ ∃ ts : List β, ts.map code = xs := by
  constructor
  · intro h
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      have h' : scope x = some k ∧ termCodesAtBy scope k xs = true := by
        simpa only [termCodesAtBy, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] using h
      obtain ⟨t, ht⟩ := (reader x).mp h'.1
      obtain ⟨ts, hts⟩ := ih h'.2
      exact ⟨t :: ts, by rw [List.map_cons, ht, hts]⟩
  · rintro ⟨ts, rfl⟩
    have readCode (t : β) : scope (code t) = some k := (reader _).mpr ⟨t, rfl⟩
    simp only [termCodesAtBy, List.all_map, Function.comp_def, readCode,
      decide_true, List.all_eq_true, implies_true]

private theorem termCodesAt_iff (A : FiniteAlphabet L) (k : ℕ) (xs : List ℕ) :
    A.termCodesAt k xs = true ↔ ∃ ts : List (L.Term (Empty ⊕ Fin k)),
      ts.map (A.termToken k) = xs := by
  refine termCodesAtBy_iff (A.termToken k) (fun n => ?_) xs
  simpa only [termToken, eq_comm] using A.termCodeScope_eq_some_iff n k

-- A relation label's arity bounds the block of following term tokens, all of the given scope.
private def relationArgumentsOKBy (scope : ℕ → Option ℕ) (p : ℕ × ℕ) (xs : List ℕ) : Bool :=
  decide (p.2 ≤ xs.length) && termCodesAtBy scope p.1 (xs.take p.2)

private def relationArgumentsOK (A : FiniteAlphabet L) (p : ℕ × ℕ) (xs : List ℕ) : Bool :=
  decide (p.2 ≤ xs.length) && A.termCodesAt p.1 (xs.take p.2)

private theorem primrec_relationArgumentsOKBy {scope : ℕ → Option ℕ} (hs : Primrec scope) :
    Primrec₂ (relationArgumentsOKBy scope) :=
  (Primrec.and.comp (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)).decide
    ((primrec_termCodesAtBy hs).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂

-- Input after a relation symbol: a scope numeral followed by exactly its requested block.
private def readRelationBlockBy (readScope : ℕ → Option ℕ) (arity : ℕ) (xs : List ℕ) :
    Option (ℕ × List ℕ) := do
  let scope ← xs.head?.bind numeralCode
  bif relationArgumentsOKBy readScope (scope, arity) xs.tail then
    some (scope + 2, xs.tail.drop arity)
  else none

private def readRelationBlock (A : FiniteAlphabet L) (arity : ℕ) (xs : List ℕ) :
    Option (ℕ × List ℕ) := do
  let scope ← xs.head?.bind numeralCode
  bif A.relationArgumentsOK (scope, arity) xs.tail then
    some (scope + 2, xs.tail.drop arity)
  else none

private theorem primrec_readRelationBlockBy {readScope : ℕ → Option ℕ} (hs : Primrec readScope) :
    Primrec₂ (readRelationBlockBy readScope) := by
  let X := ℕ × List ℕ
  have arg : Primrec (fun p : X × ℕ => p.1.2.tail) :=
    Primrec.list_tail.comp (Primrec.snd.comp Primrec.fst)
  have ar : Primrec (fun p : X × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have check := (primrec_relationArgumentsOKBy hs).comp (Primrec.pair Primrec.snd ar) arg
  have emit := Primrec.option_some.comp <| Primrec.pair
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)) (Primrec.list_drop.comp ar arg)
  have step : Primrec₂ (fun (p : X) (scope : ℕ) =>
      bif relationArgumentsOKBy readScope (scope, p.1) p.2.tail then
        some (scope + 2, p.2.tail.drop p.1) else none) :=
    (Primrec.cond check emit (Primrec.const none)).to₂
  have header : Primrec (fun p : X => p.2.head?.bind numeralCode) :=
    (Primrec.list_head?.comp Primrec.snd).option_bind (primrec_numeralCode.comp Primrec.snd).to₂
  exact (header.option_bind step).to₂

private theorem primrec_readRelationBlock (A : FiniteAlphabet L) : Primrec₂ A.readRelationBlock :=
  primrec_readRelationBlockBy A.primrec_termCodeScope

-- The equality production is two adjacent scoped terms, with no extra equality tag.
private def readEqualityBlockBy (readScope : ℕ → Option ℕ) (n : ℕ) (xs : List ℕ) :
    Option (ℕ × List ℕ) := do
  let scope ← readScope n
  let m ← xs.head?
  if readScope m = some scope then some (scope + 2, xs.tail) else none

private def readEqualityBlock (A : FiniteAlphabet L) : ℕ → List ℕ → Option (ℕ × List ℕ) :=
  readEqualityBlockBy A.termCodeScope

private theorem primrec_readEqualityBlockBy {readScope : ℕ → Option ℕ} (hs : Primrec readScope) :
    Primrec₂ (readEqualityBlockBy readScope) := by
  let X := ℕ × List ℕ
  have hFirst : Primrec (fun p : X => readScope p.1) := hs.comp Primrec.fst
  have next : Primrec (fun p : X × ℕ => p.1.2.head?) :=
    Primrec.list_head?.comp (Primrec.snd.comp Primrec.fst)
  let scope := Primrec.snd.comp (Primrec.fst : Primrec fun p : (X × ℕ) × ℕ => p.1)
  have check := Primrec.eq.comp (hs.comp Primrec.snd) (Primrec.option_some.comp scope)
  have emit := Primrec.option_some.comp <| Primrec.pair
    (Primrec.nat_add.comp scope (Primrec.const 2))
    (Primrec.list_tail.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact (hFirst.option_bind
    (next.option_bind (Primrec.ite check emit (Primrec.const none)).to₂).to₂).to₂

-- At a formula boundary, normalize one production to an operator (0 or 1) or a leaf
-- carrying its scope (k + 2), and leave the rest of the input unconsumed.
private def normalizeFormulaHeadBy (A : FiniteAlphabet L) (scope : ℕ → Option ℕ) (n : ℕ)
    (xs : List ℕ) : Option (ℕ × List ℕ) :=
  ((numeralCode n).map (·, xs) <|>
    (A.relationCodeDemand n).bind (readRelationBlockBy scope · xs)) <|>
      readEqualityBlockBy scope n xs

private def normalizeFormulaHead (A : FiniteAlphabet L) (n : ℕ) (xs : List ℕ) :
    Option (ℕ × List ℕ) :=
  ((numeralCode n).map (·, xs) <|>
    (A.relationCodeDemand n).bind (A.readRelationBlock · xs)) <|> A.readEqualityBlock n xs

private theorem primrec_normalizeFormulaHeadBy (A : FiniteAlphabet L) {scope : ℕ → Option ℕ}
    (hs : Primrec scope) : Primrec₂ (A.normalizeFormulaHeadBy scope) := by
  let X := ℕ × List ℕ
  have a : Primrec (fun p : X => (numeralCode p.1).map (·, p.2)) :=
    (primrec_numeralCode.comp Primrec.fst).option_map
      (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  have b : Primrec (fun p : X =>
      (A.relationCodeDemand p.1).bind (readRelationBlockBy scope · p.2)) :=
    (A.primrec_relationCodeDemand.comp Primrec.fst).option_bind
      ((primrec_readRelationBlockBy hs).comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  exact (Primrec.option_orElse.comp (Primrec.option_orElse.comp a b)
    ((primrec_readEqualityBlockBy hs).comp Primrec.fst Primrec.snd)).to₂

private theorem primrec_normalizeFormulaHead (A : FiniteAlphabet L) :
    Primrec₂ A.normalizeFormulaHead :=
  A.primrec_normalizeFormulaHeadBy A.primrec_termCodeScope

-- A checked relation block reconstructs the exact typed argument vector, not just a scope.
private theorem relationArgumentsOKBy_exact {scope : ℕ → Option ℕ} {k m : ℕ}
    {xs : List ℕ} {β : Type*} (code : β → ℕ)
    (reader : ∀ n, scope n = some k ↔ ∃ t, code t = n)
    (h : relationArgumentsOKBy scope (k, m) xs = true) :
    ∃ args : Fin m → β, xs = ((List.finRange m).map (code ∘ args)) ++ xs.drop m := by
  have hcheck : m ≤ xs.length ∧ termCodesAtBy scope k (xs.take m) = true := by
    simpa only [relationArgumentsOKBy, Bool.and_eq_true, decide_eq_true_eq] using h
  have hbound := hcheck.1
  obtain ⟨ts, hts⟩ := (termCodesAtBy_iff code reader (xs.take m)).mp hcheck.2
  have hlen : ts.length = m := by
    have he := congrArg List.length hts
    simpa only [List.length_map, List.length_take, Nat.min_eq_left hbound] using he
  let args (i : Fin m) := ts[i.val]'(hlen.symm ▸ i.isLt)
  have hargs : (List.finRange m).map args = ts := by
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_finRange] using hlen.symm
    · intro i hi hj
      simp [args]
  refine ⟨args, ?_⟩
  rw [← List.map_map, hargs, hts, List.take_append_drop]

private theorem relationArgumentsOK_exact (A : FiniteAlphabet L) {k m : ℕ} {xs : List ℕ}
    (h : A.relationArgumentsOK (k, m) xs = true) :
    ∃ args : Fin m → L.Term (Empty ⊕ Fin k),
      xs = ((List.finRange m).map (A.termToken k ∘ args)) ++ xs.drop m := by
  refine relationArgumentsOKBy_exact (A.termToken k) (fun n => ?_) h
  simpa only [termToken, eq_comm] using A.termCodeScope_eq_some_iff n k

private theorem normalizeFormulaHeadBy_numeral (A : FiniteAlphabet L)
    (scope : ℕ → Option ℕ) (k : ℕ) (xs : List ℕ) :
    A.normalizeFormulaHeadBy scope (4 * k + 3) xs = some (k, xs) := by
  have h := (numeralCode_eq_some_iff (4 * k + 3) k).mpr rfl
  simp [normalizeFormulaHeadBy, h]

private theorem numeralCode_eq_none_of_even {n : ℕ} (he : n % 2 = 0) : numeralCode n = none := by
  cases h : numeralCode n with
  | none => rfl
  | some k =>
    have hn := (numeralCode_eq_some_iff n k).mp h
    omega

private theorem relationCodeDemand_eq_none_of_even (A : FiniteAlphabet L) {n : ℕ}
    (he : n % 2 = 0) : A.relationCodeDemand n = none := by
  cases h : A.relationCodeDemand n with
  | none => rfl
  | some k =>
    obtain ⟨_, hn⟩ := (A.relationCodeDemand_eq_some_iff n k).mp h
    omega

private theorem normalizeFormulaHeadBy_equality (A : FiniteAlphabet L) {α : Type*}
    [Encodable α] {scope : ℕ → Option ℕ} (reader : A.ExactTermScope α scope) {k : ℕ}
    (s t : L.Term (α ⊕ Fin k)) (xs : List ℕ) :
    A.normalizeFormulaHeadBy scope (A.scopedTermToken s) (A.scopedTermToken t :: xs) =
      some (k + 2, xs) := by
  have he : A.scopedTermToken s % 2 = 0 := by unfold scopedTermToken; omega
  have hs := (reader (A.scopedTermToken s) k).mpr ⟨s, rfl⟩
  have ht := (reader (A.scopedTermToken t) k).mpr ⟨t, rfl⟩
  simp [normalizeFormulaHeadBy, numeralCode_eq_none_of_even he,
    A.relationCodeDemand_eq_none_of_even he, readEqualityBlockBy, hs, ht]

private theorem normalizeFormulaHeadBy_relation (A : FiniteAlphabet L) {α : Type*}
    [Encodable α] {scope : ℕ → Option ℕ} (reader : A.ExactTermScope α scope) {k m : ℕ}
    (r : L.Relations m) (args : Fin m → L.Term (α ⊕ Fin k)) (xs : List ℕ) :
    A.normalizeFormulaHeadBy scope (4 * (A.index (.inr ⟨m, r⟩)).val + 1)
      ((4 * k + 3) :: ((List.finRange m).map (A.scopedTermToken ∘ args) ++ xs)) =
        some (k + 2, xs) := by
  let n := 4 * (A.index (.inr ⟨m, r⟩)).val + 1
  have hn : numeralCode n = none := by
    cases h : numeralCode n with
    | none => rfl
    | some j =>
      have hj := (numeralCode_eq_some_iff n j).mp h
      dsimp [n] at hj
      omega
  have hr : A.relationCodeDemand n = some m :=
    (A.relationCodeDemand_eq_some_iff n m).mpr ⟨r, rfl⟩
  let ts := (List.finRange m).map args
  let codes := ts.map A.scopedTermToken
  have hlen : codes.length = m := by simp [codes, ts]
  have htake : (codes ++ xs).take m = codes := List.take_left' hlen
  have hdrop : (codes ++ xs).drop m = xs := List.drop_left' hlen
  have halls := (termCodesAtBy_iff A.scopedTermToken (fun y => reader y k) codes).mpr ⟨ts, rfl⟩
  have hcheck : relationArgumentsOKBy scope (k, m) (codes ++ xs) = true := by
    simp [relationArgumentsOKBy, hlen, htake, halls]
  have hk := (numeralCode_eq_some_iff (4 * k + 3) k).mpr rfl
  rw [← List.map_map]
  change A.normalizeFormulaHeadBy scope n ((4 * k + 3) :: (codes ++ xs)) = some (k + 2, xs)
  simp [normalizeFormulaHeadBy, hn, hr, readRelationBlockBy, hk, hcheck, hdrop]

-- A successful head read leaves a suffix of its tail. This bounds the number of steps
-- before the input is exhausted even when some productions consume several tokens.
private theorem normalizeFormulaHeadBy_length_le (A : FiniteAlphabet L)
    {reader : ℕ → Option ℕ} {n k : ℕ} {xs rest : List ℕ}
    (h : A.normalizeFormulaHeadBy reader n xs = some (k, rest)) : rest.length ≤ xs.length := by
  have eqCase (he : readEqualityBlockBy reader n xs = some (k, rest)) :
      rest.length ≤ xs.length := by
    obtain ⟨scope, _, hscope⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨m, _, hm⟩ := Option.bind_eq_some_iff.mp hscope
    split at hm
    · have hh : xs.tail = rest := congrArg Prod.snd (Option.some.inj hm)
      rw [← hh, List.length_tail]
      exact Nat.sub_le ..
    · contradiction
  unfold normalizeFormulaHeadBy at h
  cases hn : numeralCode n with
  | some j =>
    have hr : xs = rest := by simpa [hn] using congrArg (Option.map Prod.snd) h
    exact hr ▸ Nat.le_refl _
  | none =>
    cases hr : A.relationCodeDemand n with
    | none => exact eqCase (by simpa [hn, hr] using h)
    | some arity =>
      cases hb : readRelationBlockBy reader arity xs with
      | none => exact eqCase (by simpa [hn, hr, hb] using h)
      | some p =>
        have hp : p = (k, rest) := by simpa [hn, hr, hb] using h
        subst p
        obtain ⟨scope, _, hs⟩ := Option.bind_eq_some_iff.mp hb
        cases ha : relationArgumentsOKBy reader (scope, arity) xs.tail with
        | false => simp [ha] at hs
        | true =>
          have hdrop : xs.tail.drop arity = rest := by
            simpa [ha] using congrArg (Option.map Prod.snd) hs
          rw [← hdrop, List.length_drop, List.length_tail]
          omega

private theorem normalizeFormulaHead_length_le (A : FiniteAlphabet L) {n k : ℕ}
    {xs rest : List ℕ} (h : A.normalizeFormulaHead n xs = some (k, rest)) :
    rest.length ≤ xs.length := A.normalizeFormulaHeadBy_length_le (reader := A.termCodeScope) h

-- Accumulate normalized productions in reverse order so leaves are later read before parents.
private def normalizeStepBy (head : ℕ → List ℕ → Option (ℕ × List ℕ))
    (p : List ℕ × List ℕ) : Option (List ℕ × List ℕ) :=
  match p.1 with
  | [] => some p
  | n :: xs => (head n xs).map fun q => (q.2, q.1 :: p.2)

private def normalizeStep (A : FiniteAlphabet L) : List ℕ × List ℕ → Option (List ℕ × List ℕ) :=
  normalizeStepBy A.normalizeFormulaHead

private theorem primrec_normalizeStepBy {head : ℕ → List ℕ → Option (ℕ × List ℕ)}
    (hhead : Primrec₂ head) : Primrec (normalizeStepBy head) := by
  let X := List ℕ × List ℕ
  have readHead : Primrec (fun p : X × (ℕ × List ℕ) => head p.2.1 p.2.2) :=
    hhead.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have rest : Primrec (fun p : (X × (ℕ × List ℕ)) × (ℕ × List ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have output : Primrec (fun p : (X × (ℕ × List ℕ)) × (ℕ × List ℕ) => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have step := readHead.option_map (Primrec.pair rest
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) output)).to₂
  refine (Primrec.list_casesOn Primrec.fst Primrec.option_some step.to₂).of_eq ?_
  rintro ⟨xs, out⟩
  cases xs <;> rfl

private def normalizeRunBy (head : ℕ → List ℕ → Option (ℕ × List ℕ)) (xs : List ℕ) :
    ℕ → Option (List ℕ × List ℕ)
  | 0 => some (xs, [])
  | fuel + 1 => (normalizeRunBy head xs fuel).bind (normalizeStepBy head)

private def normalizeRun (A : FiniteAlphabet L) (xs : List ℕ) : ℕ → Option (List ℕ × List ℕ)
  | 0 => some (xs, [])
  | fuel + 1 => (A.normalizeRun xs fuel).bind A.normalizeStep

private theorem normalizeRun_eq_normalizeRunBy (A : FiniteAlphabet L) (xs : List ℕ) (fuel : ℕ) :
    A.normalizeRun xs fuel = normalizeRunBy A.normalizeFormulaHead xs fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [normalizeRun, normalizeRunBy, ih]; rfl

private theorem primrec_normalizeRunBy {head : ℕ → List ℕ → Option (ℕ × List ℕ)}
    (hhead : Primrec₂ head) : Primrec₂ (normalizeRunBy head) := by
  have hstep : Primrec (fun p : List ℕ × (ℕ × Option (List ℕ × List ℕ)) =>
      p.2.2.bind (normalizeStepBy head)) :=
    (Primrec.option_bind₁ (primrec_normalizeStepBy hhead)).comp (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec (Primrec.option_some.comp (Primrec.pair Primrec.id (Primrec.const [])))
    hstep.to₂).of_eq ?_
  intro xs fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [normalizeRunBy]
    exact congrArg (fun p => p.bind (normalizeStepBy head)) ih

-- Each successful nonempty step consumes a token, so the raw input length bounds the scan.
private def normalizeTokensBy (head : ℕ → List ℕ → Option (ℕ × List ℕ))
    (xs : List ℕ) : Option (List ℕ) :=
  (normalizeRunBy head xs xs.length).bind fun p => if p.1 = [] then some p.2 else none

private def normalizeTokens (A : FiniteAlphabet L) (xs : List ℕ) : Option (List ℕ) :=
  (A.normalizeRun xs xs.length).bind fun p => if p.1 = [] then some p.2 else none

private theorem primrec_normalizeTokensBy {head : ℕ → List ℕ → Option (ℕ × List ℕ)}
    (hhead : Primrec₂ head) : Primrec (normalizeTokensBy head) :=
  ((primrec_normalizeRunBy hhead).comp Primrec.id Primrec.list_length).option_bind
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const none)).to₂

private theorem primrec_normalizeTokens (A : FiniteAlphabet L) : Primrec A.normalizeTokens := by
  refine (primrec_normalizeTokensBy A.primrec_normalizeFormulaHead).of_eq fun xs => ?_
  simp only [normalizeTokens, normalizeTokensBy, A.normalizeRun_eq_normalizeRunBy]

private abbrev FormulaHeadReader := ℕ → List ℕ → Option (ℕ × List ℕ)

-- A lexical trace consumes entire productions and records the normalized tags in input order.
private inductive LexesPrefixBy (readHead : FormulaHeadReader) :
    List ℕ → List ℕ → List ℕ → Prop where
  | nil (raw : List ℕ) : LexesPrefixBy readHead raw [] raw
  | cons {n k : ℕ} {tail middle tags rest : List ℕ}
      (read : readHead n tail = some (k, middle))
      (more : LexesPrefixBy readHead middle tags rest) :
        LexesPrefixBy readHead (n :: tail) (k :: tags) rest

private abbrev LexesPrefix (A : FiniteAlphabet L) := LexesPrefixBy A.normalizeFormulaHead

private theorem LexesPrefixBy.tags_length_le {readHead : FormulaHeadReader}
    (short : ∀ {n k : ℕ} {xs rs : List ℕ}, readHead n xs = some (k, rs) → rs.length ≤ xs.length)
    {raw tags rest : List ℕ} (h : LexesPrefixBy readHead raw tags rest) :
    tags.length ≤ raw.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons read _ ih => exact Nat.succ_le_succ (ih.trans (short read))

private def advanceLexer (readHead : FormulaHeadReader) (s : Option (List ℕ × List ℕ)) :
    Option (List ℕ × List ℕ) := s.bind (normalizeStepBy readHead)

private theorem LexesPrefixBy.iterate {readHead : FormulaHeadReader} {raw tags rest : List ℕ}
    (h : LexesPrefixBy readHead raw tags rest) (acc : List ℕ) :
    (advanceLexer readHead)^[tags.length] (some (raw, acc)) = some (rest, tags.reverse ++ acc) := by
  induction h generalizing acc with
  | nil => rfl
  | cons read _ ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [advanceLexer, Option.bind_some, normalizeStepBy, read, Option.map_some]
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem normalizeRunBy_eq_iterate (readHead : FormulaHeadReader) (raw : List ℕ)
    (fuel : ℕ) : normalizeRunBy readHead raw fuel =
      (advanceLexer readHead)^[fuel] (some (raw, [])) := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [normalizeRunBy, Function.iterate_succ_apply', ← ih]
    rfl

private theorem normalizeTokensBy_of_lexes {readHead : FormulaHeadReader}
    (short : ∀ {n k : ℕ} {xs rs : List ℕ}, readHead n xs = some (k, rs) → rs.length ≤ xs.length)
    {raw tags : List ℕ} (h : LexesPrefixBy readHead raw tags []) :
    normalizeTokensBy readHead raw = some tags.reverse := by
  have hlen := h.tags_length_le short
  have hp : raw.length = (raw.length - tags.length) + tags.length := by omega
  unfold normalizeTokensBy
  rw [normalizeRunBy_eq_iterate, hp, Function.iterate_add_apply, h.iterate [], List.append_nil]
  have hf : advanceLexer readHead (some ([], tags.reverse)) = some ([], tags.reverse) := rfl
  rw [Function.iterate_fixed hf]
  rfl

private theorem normalizeTokens_of_lexes {A : FiniteAlphabet L} {raw tags : List ℕ}
    (h : LexesPrefix A raw tags []) : A.normalizeTokens raw = some tags.reverse := by
  rw [normalizeTokens, A.normalizeRun_eq_normalizeRunBy, ← normalizeTokensBy]
  exact normalizeTokensBy_of_lexes A.normalizeFormulaHead_length_le h

private theorem LexesPrefixBy.trans {readHead : FormulaHeadReader}
    {raw tags middle next rest : List ℕ}
    (h₁ : LexesPrefixBy readHead raw tags middle) (h₂ : LexesPrefixBy readHead middle next rest) :
    LexesPrefixBy readHead raw (tags ++ next) rest := by
  induction h₁ with
  | nil => exact h₂
  | cons read _ ih => exact LexesPrefixBy.cons read (ih h₂)

private theorem lexesPrefixBy_of_normalizeRunBy {readHead : FormulaHeadReader}
    {raw rest rev : List ℕ} {fuel : ℕ} (h : normalizeRunBy readHead raw fuel = some (rest, rev)) :
    LexesPrefixBy readHead raw rev.reverse rest := by
  induction fuel generalizing rest rev with
  | zero =>
    change some (raw, ([] : List ℕ)) = some (rest, rev) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact LexesPrefixBy.nil raw
  | succ fuel ih =>
    rw [normalizeRunBy] at h
    obtain ⟨⟨mid, acc⟩, hp, hq⟩ := Option.bind_eq_some_iff.mp h
    have trace := ih hp
    cases mid with
    | nil =>
      change some ([], acc) = some (rest, rev) at hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq)
      exact trace
    | cons n tail =>
      change (readHead n tail).map (fun q => (q.2, q.1 :: acc)) = some (rest, rev) at hq
      obtain ⟨⟨k, suffix⟩, hr, heq⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [List.reverse_cons]
      exact trace.trans (LexesPrefixBy.cons hr (LexesPrefixBy.nil _))

private theorem lexesPrefixBy_of_normalizeTokensBy {readHead : FormulaHeadReader}
    {raw rev : List ℕ} (h : normalizeTokensBy readHead raw = some rev) :
    LexesPrefixBy readHead raw rev.reverse [] := by
  obtain ⟨⟨rest, acc⟩, hp, hq⟩ := Option.bind_eq_some_iff.mp h
  change (if rest = [] then some acc else none) = some rev at hq
  split at hq
  · rename_i hrest
    subst rest
    have heq := Option.some.inj hq
    subst rev
    exact lexesPrefixBy_of_normalizeRunBy hp
  · contradiction

private theorem lexesPrefix_of_normalizeTokens {A : FiniteAlphabet L} {raw rev : List ℕ}
    (h : A.normalizeTokens raw = some rev) : LexesPrefix A raw rev.reverse [] := by
  rw [normalizeTokens, A.normalizeRun_eq_normalizeRunBy, ← normalizeTokensBy] at h
  exact lexesPrefixBy_of_normalizeTokensBy h

-- Implication takes two operands at the same scope. Keep their common scope.
private def reduceImpScope (stack : List ℕ) : Option (List ℕ) := do
  let k ← stack.head?
  let j ← stack.tail.head?
  if k = j then some (k :: stack.tail.tail) else none

private theorem primrec_reduceImpScope : Primrec reduceImpScope := by
  let X := List ℕ × ℕ
  have hr : Primrec (fun p : X => p.1.tail.head?) :=
    Primrec.list_head?.comp (Primrec.list_tail.comp Primrec.fst)
  have hl : Primrec (fun p : X × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hs : Primrec (fun p : X × ℕ => p.1.1.tail.tail) :=
    Primrec.list_tail.comp (Primrec.list_tail.comp (Primrec.fst.comp Primrec.fst))
  have step := Primrec.ite (Primrec.eq.comp hl Primrec.snd)
    (Primrec.option_some.comp (Primrec.list_cons.comp hl hs)) (Primrec.const none)
  exact Primrec.list_head?.option_bind (hr.option_bind step.to₂).to₂

-- A quantified formula's body has one more bound variable than the formula itself.
private def reduceAllScope (stack : List ℕ) : Option (List ℕ) := do
  let k ← stack.head?
  if k = 0 then none else some ((k - 1) :: stack.tail)

private theorem primrec_reduceAllScope : Primrec reduceAllScope := by
  have hp : Primrec (fun p : List ℕ × ℕ => p.2 - 1) :=
    Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
  have step := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.const none)
    (Primrec.option_some.comp (Primrec.list_cons.comp hp (Primrec.list_tail.comp Primrec.fst)))
  exact Primrec.list_head?.option_bind step.to₂

private def reduceFormulaScope (stack : List ℕ) (tok : ℕ) : Option (List ℕ) :=
  if tok = 0 then reduceImpScope stack else
    if tok = 1 then reduceAllScope stack else some ((tok - 2) :: stack)

private theorem primrec_reduceFormulaScope : Primrec₂ reduceFormulaScope :=
  (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (primrec_reduceImpScope.comp Primrec.fst)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1))
      (primrec_reduceAllScope.comp Primrec.fst)
      (Primrec.option_some.comp (Primrec.list_cons.comp
        (Primrec.nat_sub.comp Primrec.snd (Primrec.const 2)) Primrec.fst)))).to₂

-- Each emitted token is consumed once, from the last production back to the first.
private def formulaScopes (tokens : List ℕ) : Option (List ℕ) :=
  tokens.foldl (fun acc n => acc.bind (reduceFormulaScope · n)) (some [])

private theorem primrec_formulaScopes : Primrec formulaScopes := by
  let X := List ℕ × (Option (List ℕ) × ℕ)
  have state : Primrec (fun p : X => p.2.1) := Primrec.fst.comp Primrec.snd
  have tok : Primrec (fun p : X × List ℕ => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have step := state.option_bind (primrec_reduceFormulaScope.comp Primrec.snd tok).to₂
  exact Primrec.list_foldl Primrec.id (Primrec.const (some [])) step.to₂

-- Accept exactly a complete reduction to one scope-zero formula.
private def parsesSentenceCode (A : FiniteAlphabet L) (n : ℕ) : Bool :=
  decide (((Encodable.decode₂ (List ℕ) n).bind A.normalizeTokens).bind formulaScopes = some [0])

private theorem primrec_parsesSentenceCode (A : FiniteAlphabet L) :
    Primrec A.parsesSentenceCode := by
  have normalized := (Primrec.decode₂ : Primrec (Encodable.decode₂ (List ℕ))).option_bind
    (A.primrec_normalizeTokens.comp Primrec.snd).to₂
  have closedScopes := normalized.option_bind (primrec_formulaScopes.comp Primrec.snd).to₂
  exact (Primrec.eq.comp closedScopes (Primrec.const (some [0]))).decide

-- Using the same alphabet coding for every scope and choice of free variables lets proof
-- certificates compare formulas by their numeric codes, not by a caller-supplied equality.
@[instance_reducible] private def formulaEncoding (A : FiniteAlphabet L) (α : Type*)
    [Encodable α] : Encodable (Σ n, L.BoundedFormula α n) :=
  letI := functionEncoding A
  letI := relationEncoding A
  Encodable.ofLeftInjection (fun φ => φ.2.listEncode)
    (fun l => (BoundedFormula.listDecode l)[0]?) (fun φ => by
      rw [← List.flatMap_singleton (fun ψ : Σ n, L.BoundedFormula α n => ψ.2.listEncode) φ,
        BoundedFormula.listDecode_encode_list]
      rfl)

@[instance_reducible] private def sentenceEncoding (A : FiniteAlphabet L) : Encodable L.Sentence :=
  letI := formulaEncoding A Empty
  Encodable.ofLeftInjection (fun φ => (⟨0, φ⟩ : Σ n, L.BoundedFormula Empty n))
    (fun s => match s with | ⟨0, φ⟩ => some φ | ⟨_ + 1, _⟩ => none) (fun _ => rfl)

/-- The fixed code of a sentence uses Mathlib's prefix list encoding of terms and formulas.
Only the numbering of the finitely many language symbols is supplied. -/
def codeSentence (A : FiniteAlphabet L) (φ : L.Sentence) : ℕ :=
  @Encodable.encode _ (sentenceEncoding A) φ

/-- Decode the fixed sentence numbering, rejecting codes not in its image. -/
def decodeSentence (A : FiniteAlphabet L) (n : ℕ) : Option L.Sentence :=
  @Encodable.decode₂ _ (sentenceEncoding A) n

/-- Decoding the code of a sentence returns that sentence. -/
theorem decodeSentence_codeSentence (A : FiniteAlphabet L) (φ : L.Sentence) :
    A.decodeSentence (A.codeSentence φ) = some φ := by
  exact @Encodable.encodek₂ L.Sentence (sentenceEncoding A) φ

/-- No two distinct sentences have the same code. -/
theorem codeSentence_injective (A : FiniteAlphabet L) : Function.Injective A.codeSentence := by
  intro φ ψ h
  exact Option.some.inj ((A.decodeSentence_codeSentence φ).symm.trans
    ((congrArg A.decodeSentence h).trans (A.decodeSentence_codeSentence ψ)))

/-- A decoder result always certifies the exact original input code. -/
theorem decodeSentence_eq_some_iff (A : FiniteAlphabet L) {n : ℕ} {φ : L.Sentence} :
    A.decodeSentence n = some φ ↔ A.codeSentence φ = n := by
  exact @Encodable.decode₂_eq_some L.Sentence (sentenceEncoding A) n φ

private theorem encode_list_map_codes {α : Type*} [Encodable α] (xs : List α) :
    Encodable.encode xs = Encodable.encode (xs.map Encodable.encode) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Encodable.encode_list_cons, ih]
    rfl

private abbrev FormulaLetter (L : Language.{u, v}) (α : Type*) :=
  (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ m, L.Relations m) ⊕ ℕ)

private theorem encode_scopedTermLetter (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    {k : ℕ} (t : L.Term (α ⊕ Fin k)) :
    letI := functionEncoding A
    letI := relationEncoding A
    Encodable.encode (.inl ⟨k, t⟩ : FormulaLetter L α) = A.scopedTermToken t := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  change 2 * Nat.pair k (Encodable.encode t.listEncode) = A.scopedTermToken t
  rw [encode_list_map_codes]
  rfl

private theorem encode_openTermLetter (A : FiniteAlphabet L) {k : ℕ}
    (t : L.Term (ℕ ⊕ Fin k)) :
    letI := functionEncoding A
    letI := relationEncoding A
    Encodable.encode (.inl ⟨k, t⟩ : FormulaLetter L ℕ) = A.openTermToken t :=
  A.encode_scopedTermLetter t

private theorem encode_termLetter (A : FiniteAlphabet L) {k : ℕ}
    (t : L.Term (Empty ⊕ Fin k)) :
    letI := functionEncoding A
    letI := relationEncoding A
    Encodable.encode (.inl ⟨k, t⟩ : FormulaLetter L Empty) = A.termToken k t := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  change 2 * Nat.pair k (Encodable.encode t.listEncode) = A.termToken k t
  rw [encode_list_map_codes]
  rfl

private theorem encode_relationLetter (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    {m : ℕ} (r : L.Relations m) :
    letI := functionEncoding A
    letI := relationEncoding A
    Encodable.encode (.inr (.inl ⟨m, r⟩) : FormulaLetter L α) =
      4 * (A.index (.inr ⟨m, r⟩)).val + 1 := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  change 2 * (2 * (A.index (.inr ⟨m, r⟩)).val) + 1 = _
  omega

private theorem encode_numeralLetter (A : FiniteAlphabet L) {α : Type*} [Encodable α] (k : ℕ) :
    letI := functionEncoding A
    letI := relationEncoding A
    Encodable.encode (.inr (.inr k) : FormulaLetter L α) = 4 * k + 3 := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  change 2 * (2 * k + 1) + 1 = 4 * k + 3
  omega

private def boundedFormulaTokens (A : FiniteAlphabet L) {α : Type*} [Encodable α] {k : ℕ}
    (φ : L.BoundedFormula α k) : List ℕ :=
  letI := functionEncoding A
  letI := relationEncoding A
  φ.listEncode.map Encodable.encode

private def codeFormula (A : FiniteAlphabet L) {k : ℕ} (φ : L.BoundedFormula ℕ k) : ℕ :=
  Encodable.encode (A.boundedFormulaTokens φ)

private theorem codeFormula_eq_encode (A : FiniteAlphabet L) {k : ℕ}
    (φ : L.BoundedFormula ℕ k) :
    A.codeFormula φ = @Encodable.encode _ (formulaEncoding A ℕ) ⟨k, φ⟩ := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  exact (encode_list_map_codes φ.listEncode).symm

private theorem codeFormula_injective (A : FiniteAlphabet L) (k : ℕ) :
    Function.Injective (A.codeFormula (k := k)) := by
  let _ := formulaEncoding A ℕ
  intro φ ψ h
  rw [A.codeFormula_eq_encode, A.codeFormula_eq_encode] at h
  exact eq_of_heq (Sigma.mk.inj (Encodable.encode_injective h)).2

private def formulaTokensUseFree (x : ℕ) (ts : List ℕ) : Bool := ts.any (termTokenUsesFree x)

private theorem primrec_formulaTokensUseFree : Primrec₂ formulaTokensUseFree :=
  (Primrec.list_any Primrec.snd (primrec_termTokenUsesFree.comp
    (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

private theorem termTokenUsesFree_odd (x n : ℕ) (h : n % 2 ≠ 0) :
    termTokenUsesFree x n = false := by
  simp [termTokenUsesFree, h]

private theorem formulaTokensUseFree_correct (A : FiniteAlphabet L) {k : ℕ}
    (φ : L.BoundedFormula ℕ k) (x : ℕ) :
    formulaTokensUseFree x (A.boundedFormulaTokens φ) = true ↔ x ∈ φ.freeVarFinset := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  have hnum (i : ℕ) : termTokenUsesFree x (4 * i + 3) = false :=
    termTokenUsesFree_odd x _ (by omega)
  have hrel (i : ℕ) : termTokenUsesFree x (4 * i + 1) = false :=
    termTokenUsesFree_odd x _ (by omega)
  induction φ with
  | falsum =>
    simp [formulaTokensUseFree, boundedFormulaTokens, BoundedFormula.listEncode,
      A.encode_numeralLetter, hnum]
  | equal s t =>
    simp only [formulaTokensUseFree, boundedFormulaTokens, BoundedFormula.listEncode,
      List.map_cons, List.map_nil, A.encode_openTermLetter, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, A.termTokenUsesFree_correct, BoundedFormula.freeVarFinset,
      Finset.mem_union]
  | rel r ts =>
    simp only [formulaTokensUseFree, boundedFormulaTokens, BoundedFormula.listEncode,
      List.cons_append, List.nil_append, List.map_cons, List.map_map, Function.comp_def,
      A.encode_relationLetter, A.encode_numeralLetter, A.encode_openTermLetter,
      List.any_cons, hrel, hnum, Bool.false_or, List.any_map, List.any_eq_true,
      List.mem_finRange, true_and, A.termTokenUsesFree_correct, BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ]
  | imp φ ψ hφ hψ =>
    simp only [formulaTokensUseFree] at hφ hψ
    simp only [formulaTokensUseFree, boundedFormulaTokens, BoundedFormula.listEncode,
      List.map_append, List.map_cons, A.encode_numeralLetter, List.any_append, List.any_cons,
      hnum, Bool.false_or, Bool.or_eq_true, BoundedFormula.freeVarFinset, Finset.mem_union]
    exact or_congr hφ hψ
  | all φ hφ =>
    simpa only [formulaTokensUseFree, boundedFormulaTokens, BoundedFormula.listEncode,
      List.map_cons, A.encode_numeralLetter, List.any_cons, hnum, Bool.false_or,
      BoundedFormula.freeVarFinset] using hφ

-- The parser starts at a formula boundary and returns there. Only relation headers
-- temporarily set the scope flag. Bound variables are levels, so the rewrite also works
-- in an inner quantified body without moving the substituted index.
private theorem instantiateFold_formula (A : FiniteAlphabet L) (t : L.Term ℕ) :
    ∀ {k : ℕ} (φ : L.BoundedFormula ℕ (k + 1)) (acc : List ℕ),
      (A.boundedFormulaTokens φ).foldl
        (instantiateFormulaStep (A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))))
        (false, acc) =
        (false, (A.boundedFormulaTokens (Cslib.Logic.FOL.instantiate t φ)).reverse ++ acc)
  | k, .falsum, acc => by
    let _ := functionEncoding A
    let _ := relationEncoding A
    simp only [boundedFormulaTokens, BoundedFormula.listEncode,
      Cslib.Logic.FOL.instantiate_falsum, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, List.reverse_cons, List.reverse_nil, List.nil_append, A.encode_numeralLetter]
    exact instantiateFormulaStep_scope _ acc (k + 2) false (Or.inr (by omega))
  | _, .equal s r, acc => by
    let _ := functionEncoding A
    let _ := relationEncoding A
    simp only [Cslib.Logic.FOL.instantiate_equal, boundedFormulaTokens, BoundedFormula.listEncode,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append,
      A.encode_openTermLetter, A.instantiateFormulaStep_term t]
    rfl
  | k, .rel r ts, acc => by
    let _ := functionEncoding A
    let _ := relationEncoding A
    simp only [Cslib.Logic.FOL.instantiate_rel, boundedFormulaTokens, BoundedFormula.listEncode,
      List.map_cons, List.map_map, Function.comp_def,
      A.encode_openTermLetter, A.encode_relationLetter, A.encode_numeralLetter,
      List.cons_append, List.nil_append, List.foldl_cons,
      instantiateFormulaStep_relation, instantiateFormulaStep_scope _ _ k true (Or.inl rfl),
      List.reverse_cons, List.append_assoc]
    exact A.instantiateFold_termList t ts _ _
  | _, .imp φ ψ, acc => by
    let _ := functionEncoding A
    let _ := relationEncoding A
    simp only [Cslib.Logic.FOL.instantiate_imp, boundedFormulaTokens, BoundedFormula.listEncode,
      List.map_cons, List.map_append, List.foldl_append, List.foldl_cons,
      A.encode_numeralLetter, Nat.mul_zero, Nat.zero_add, instantiateFormulaStep_imp,
      List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    change ((A.boundedFormulaTokens ψ).foldl _ ((A.boundedFormulaTokens φ).foldl _ _)) = _
    rw [instantiateFold_formula A t φ, instantiateFold_formula A t ψ]
    simp only [boundedFormulaTokens]
  | _, .all φ, acc => by
    let _ := functionEncoding A
    let _ := relationEncoding A
    simp only [Cslib.Logic.FOL.instantiate_all, boundedFormulaTokens, BoundedFormula.listEncode,
      List.map_cons, List.foldl_cons, A.encode_numeralLetter,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact instantiateFold_formula A t φ (7 :: acc)

private theorem instantiateFormulaTokens_correct (A : FiniteAlphabet L) (t : L.Term ℕ)
    {k : ℕ} (φ : L.BoundedFormula ℕ (k + 1)) :
    instantiateFormulaTokens (A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
        (A.boundedFormulaTokens φ) = A.boundedFormulaTokens (Cslib.Logic.FOL.instantiate t φ) := by
  simp only [instantiateFormulaTokens, A.instantiateFold_formula t φ,
    List.append_nil, List.reverse_reverse]

private def prefixScopeTags {α : Type*} : {k : ℕ} → L.BoundedFormula α k → List ℕ
  | k, .falsum => [k + 2]
  | k, .equal _ _ => [k + 2]
  | k, .rel _ _ => [k + 2]
  | _, .imp φ ψ => 0 :: (prefixScopeTags φ ++ prefixScopeTags ψ)
  | _, .all φ => 1 :: prefixScopeTags φ

-- The lexer either reads an operator marker or the exact numeric tokens for one typed leaf.
private inductive FormulaProduction (A : FiniteAlphabet L) (α : Type*) [Encodable α] :
    ℕ → List ℕ → Prop where
  | imp : FormulaProduction A α 0 [3]
  | all : FormulaProduction A α 1 [7]
  | atom {k : ℕ} (φ : L.BoundedFormula α k) (h : prefixScopeTags φ = [k + 2]) :
      FormulaProduction A α (k + 2) (A.boundedFormulaTokens φ)

private theorem normalizeFormulaHeadBy_exact (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    {readScope : ℕ → Option ℕ} (reader : A.ExactTermScope α readScope) {n tag : ℕ}
    {xs rest : List ℕ} (h : A.normalizeFormulaHeadBy readScope n xs = some (tag, rest)) :
    ∃ ts, n :: xs = ts ++ rest ∧ FormulaProduction A α tag ts := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  have hEq (he : readEqualityBlockBy readScope n xs = some (tag, rest)) :
      ∃ ts, n :: xs = ts ++ rest ∧ FormulaProduction A α tag ts := by
    obtain ⟨k, hk, hop⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨m, hm, hrest⟩ := Option.bind_eq_some_iff.mp hop
    split at hrest
    · rename_i hmScope
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrest)
      obtain ⟨s, hs⟩ := (reader n k).mp hk
      obtain ⟨t, ht⟩ := (reader m k).mp hmScope
      cases xs with
      | nil => cases hm
      | cons a as =>
        have : a = m := Option.some.inj hm
        subst a
        refine ⟨_, ?_, FormulaProduction.atom (.equal s t) rfl⟩
        simp only [boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append, A.encode_scopedTermLetter]
        rw [hs, ht]
        rfl
    · contradiction
  unfold normalizeFormulaHeadBy at h
  cases hk : numeralCode n with
  | some j =>
    have hp : (j, xs) = (tag, rest) := by simpa [hk] using h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    have he := (numeralCode_eq_some_iff n j).mp hk
    cases j with
    | zero => exact ⟨[3], by simp [he], FormulaProduction.imp⟩
    | succ j =>
      cases j with
      | zero => exact ⟨[7], by simp [he], FormulaProduction.all⟩
      | succ k =>
        refine ⟨_, ?_, FormulaProduction.atom (.falsum (L := L) (α := α) (n := k)) rfl⟩
        simp [boundedFormulaTokens, BoundedFormula.listEncode, A.encode_numeralLetter, he,
          Nat.add_assoc]
  | none =>
    cases hr : A.relationCodeDemand n with
    | none => exact hEq (by simpa [hk, hr] using h)
    | some m =>
      cases hb : readRelationBlockBy readScope m xs with
      | none => exact hEq (by simpa [hk, hr, hb] using h)
      | some p =>
        have hp : p = (tag, rest) := by simpa [hk, hr, hb] using h
        subst p
        obtain ⟨r, hrn⟩ := (A.relationCodeDemand_eq_some_iff n m).mp hr
        obtain ⟨k, hNum, hArgs⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨j, hj, hNumCode⟩ := Option.bind_eq_some_iff.mp hNum
        cases hOK : relationArgumentsOKBy readScope (k, m) xs.tail with
        | false => simp [hOK] at hArgs
        | true =>
          simp only [hOK, Bool.cond_true] at hArgs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hArgs)
          have hcode := (numeralCode_eq_some_iff j k).mp hNumCode
          cases xs with
          | nil => cases hj
          | cons a tail =>
            have : a = j := Option.some.inj hj
            subst a
            obtain ⟨args, htail⟩ := relationArgumentsOKBy_exact
              (A.scopedTermToken (α := α)) (fun y => reader y k) hOK
            refine ⟨_, ?_, FormulaProduction.atom (.rel r args) rfl⟩
            simp only [boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons,
              List.map_map, Function.comp_def, List.cons_append, List.nil_append,
              A.encode_scopedTermLetter, A.encode_relationLetter, A.encode_numeralLetter,
              hrn, hcode]
            exact congrArg (fun l => _ :: _ :: l) htail

private theorem normalizeFormulaHead_exact (A : FiniteAlphabet L) {n tag : ℕ}
    {xs rest : List ℕ} (h : A.normalizeFormulaHead n xs = some (tag, rest)) :
    ∃ ts, n :: xs = ts ++ rest ∧ FormulaProduction A Empty tag ts :=
  A.normalizeFormulaHeadBy_exact A.exactTermScope_closed h

private theorem LexesPrefixBy.productions {A : FiniteAlphabet L} {α : Type*} [Encodable α]
    {readScope : ℕ → Option ℕ} (reader : A.ExactTermScope α readScope)
    {raw tags rest : List ℕ}
    (h : LexesPrefixBy (A.normalizeFormulaHeadBy readScope) raw tags rest) :
    ∃ ps : List (ℕ × List ℕ), ps.map Prod.fst = tags ∧
      raw = ps.flatMap Prod.snd ++ rest ∧ ∀ p ∈ ps, FormulaProduction A α p.1 p.2 := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons n k tail middle tags rest hhead _ ih =>
    obtain ⟨ps, htags, hraw, hps⟩ := ih
    obtain ⟨part, hpart, hkey⟩ := A.normalizeFormulaHeadBy_exact reader hhead
    refine ⟨(k, part) :: ps, ?_, ?_, ?_⟩
    · rw [List.map_cons, htags]
    · rw [List.flatMap_cons, List.append_assoc, ← hraw, hpart]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hkey
      · exact hps _ hp

private theorem LexesPrefix.productions {A : FiniteAlphabet L} {raw tags rest : List ℕ}
    (h : LexesPrefix A raw tags rest) :
    ∃ ps : List (ℕ × List ℕ), ps.map Prod.fst = tags ∧
      raw = ps.flatMap Prod.snd ++ rest ∧ ∀ p ∈ ps, FormulaProduction A Empty p.1 p.2 :=
  LexesPrefixBy.productions A.exactTermScope_closed h

private abbrev FormulaStack (L : Language.{u, v}) (α : Type*) :=
  List (Σ k, L.BoundedFormula α k)

private def stackScopes {α : Type*} (stack : FormulaStack L α) : List ℕ := stack.map Sigma.fst

private def stackTokens (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    (stack : FormulaStack L α) : List ℕ := stack.flatMap fun φ => A.boundedFormulaTokens φ.2

-- The scope-only reducer simulates a reducer on typed formulas without storing proofs or terms.
private theorem reduceFormulaScope_exact (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    {tag : ℕ} {raw : List ℕ} (p : FormulaProduction A α tag raw)
    {stack : FormulaStack L α} {scopes : List ℕ}
    (h : reduceFormulaScope (stackScopes stack) tag = some scopes) :
    ∃ next : FormulaStack L α, stackScopes next = scopes ∧
      A.stackTokens next = raw ++ A.stackTokens stack := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  cases p with
  | imp =>
    rcases stack with _ | ⟨⟨k, φ⟩, _ | ⟨⟨j, ψ⟩, tail⟩⟩
    · simp [stackScopes, reduceFormulaScope, reduceImpScope] at h
    · simp [stackScopes, reduceFormulaScope, reduceImpScope] at h
    · change (if k = j then some (k :: stackScopes tail) else none) = some scopes at h
      split at h
      · rename_i heq
        subst j
        refine ⟨⟨k, φ.imp ψ⟩ :: tail, Option.some.inj h, ?_⟩
        simp only [stackTokens, List.flatMap_cons, boundedFormulaTokens,
          BoundedFormula.listEncode, List.map_append, List.map_cons, List.cons_append,
          List.nil_append, List.append_assoc, A.encode_numeralLetter]
      · contradiction
  | all =>
    rcases stack with _ | ⟨⟨k, φ⟩, tail⟩
    · simp [stackScopes, reduceFormulaScope, reduceAllScope] at h
    · cases k with
      | zero => simp [stackScopes, reduceFormulaScope, reduceAllScope] at h
      | succ k =>
        have hh : k :: stackScopes tail = scopes := by
          simpa [stackScopes, reduceFormulaScope, reduceAllScope] using h
        refine ⟨⟨k, φ.all⟩ :: tail, hh, ?_⟩
        simp only [stackTokens, List.flatMap_cons, boundedFormulaTokens,
          BoundedFormula.listEncode, List.map_cons, List.cons_append, List.nil_append,
          A.encode_numeralLetter]
  | @atom k φ _ =>
    have hh : k :: stackScopes stack = scopes := by simpa [reduceFormulaScope] using h
    exact ⟨⟨k, φ⟩ :: stack, hh, rfl⟩

private theorem foldr_formulaScope_exact (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    (ps : List (ℕ × List ℕ)) (valid : ∀ p ∈ ps, FormulaProduction A α p.1 p.2)
    {scopes : List ℕ} (h : (ps.map Prod.fst).foldr
      (fun tag acc => acc.bind (reduceFormulaScope · tag)) (some []) = some scopes) :
    ∃ stack : FormulaStack L α, stackScopes stack = scopes ∧
      A.stackTokens stack = ps.flatMap Prod.snd := by
  induction ps generalizing scopes with
  | nil => exact ⟨[], Option.some.inj h, rfl⟩
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons] at h
    obtain ⟨mid, hmid, hstep⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨stack, hs, ht⟩ := ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)) hmid
    rw [← hs] at hstep
    obtain ⟨next, hn, he⟩ := A.reduceFormulaScope_exact (valid p (List.mem_cons_self ..)) hstep
    exact ⟨next, hn, by rw [he, ht, List.flatMap_cons]⟩

private theorem LexesPrefixBy.prependFormula (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    {scope : ℕ → Option ℕ} (reader : A.ExactTermScope α scope) {k : ℕ}
    (φ : L.BoundedFormula α k) {raw tags rest : List ℕ}
    (h : LexesPrefixBy (A.normalizeFormulaHeadBy scope) raw tags rest) :
    LexesPrefixBy (A.normalizeFormulaHeadBy scope) (A.boundedFormulaTokens φ ++ raw)
      (prefixScopeTags φ ++ tags) rest := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  induction φ generalizing raw tags rest with
  | @falsum k =>
    simpa only [boundedFormulaTokens, BoundedFormula.listEncode, prefixScopeTags, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, A.encode_numeralLetter] using
      LexesPrefixBy.cons (A.normalizeFormulaHeadBy_numeral scope (k + 2) raw) h
  | @equal k s t =>
    simpa only [boundedFormulaTokens, BoundedFormula.listEncode, prefixScopeTags, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, A.encode_scopedTermLetter] using
      LexesPrefixBy.cons (A.normalizeFormulaHeadBy_equality reader s t raw) h
  | @rel k m r args =>
    simp only [boundedFormulaTokens, BoundedFormula.listEncode, prefixScopeTags, List.map_cons,
      List.map_map, Function.comp_def, List.cons_append, List.nil_append, A.encode_scopedTermLetter,
      A.encode_relationLetter, A.encode_numeralLetter]
    exact LexesPrefixBy.cons (A.normalizeFormulaHeadBy_relation reader r args raw) h
  | imp φ ψ ihφ ihψ =>
    have hs := ihφ (ihψ h)
    simpa only [boundedFormulaTokens, BoundedFormula.listEncode, prefixScopeTags, List.map_cons,
      List.map_append, List.cons_append, List.append_assoc, A.encode_numeralLetter] using
      LexesPrefixBy.cons (A.normalizeFormulaHeadBy_numeral scope 0 _) hs
  | all φ ih =>
    simpa only [boundedFormulaTokens, BoundedFormula.listEncode, prefixScopeTags, List.map_cons,
      List.cons_append, A.encode_numeralLetter] using
      LexesPrefixBy.cons (A.normalizeFormulaHeadBy_numeral scope 1 _) (ih h)

private theorem LexesPrefix.prependFormula (A : FiniteAlphabet L) {k : ℕ}
    (φ : L.BoundedFormula Empty k) {raw tags rest : List ℕ} (h : LexesPrefix A raw tags rest) :
    LexesPrefix A (A.boundedFormulaTokens φ ++ raw) (prefixScopeTags φ ++ tags) rest :=
  LexesPrefixBy.prependFormula A A.exactTermScope_closed φ h

private def sentenceTokens (A : FiniteAlphabet L) (φ : L.Sentence) : List ℕ :=
  letI := functionEncoding A
  letI := relationEncoding A
  φ.listEncode.map Encodable.encode

private theorem codeSentence_tokens (A : FiniteAlphabet L) (φ : L.Sentence) :
    A.codeSentence φ = Encodable.encode (sentenceTokens A φ) := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  exact encode_list_map_codes φ.listEncode

-- Running the scope stack on the productions of a formula pushes exactly its scope.
private theorem foldl_scopeTags {α : Type*} {k : ℕ} (φ : L.BoundedFormula α k)
    (stack : List ℕ) :
    (prefixScopeTags φ).reverse.foldl
        (fun acc n => acc.bind (reduceFormulaScope · n)) (some stack) = some (k :: stack) := by
  induction φ generalizing stack with
  | falsum => simp [prefixScopeTags, reduceFormulaScope]
  | equal => simp [prefixScopeTags, reduceFormulaScope]
  | rel => simp [prefixScopeTags, reduceFormulaScope]
  | imp φ ψ ihφ ihψ =>
    simp only [prefixScopeTags, List.reverse_cons, List.reverse_append, List.foldl_append, ihψ, ihφ,
      List.foldl_cons, List.foldl_nil, Option.bind_some]
    simp [reduceFormulaScope, reduceImpScope]
  | all φ ih =>
    simp only [prefixScopeTags, List.reverse_cons, List.foldl_append, ih, List.foldl_cons,
      List.foldl_nil, Option.bind_some]
    simp [reduceFormulaScope, reduceAllScope]

private theorem parsesSentenceCode_codeSentence (A : FiniteAlphabet L) (φ : L.Sentence) :
    A.parsesSentenceCode (A.codeSentence φ) = true := by
  have h := LexesPrefix.prependFormula A φ (LexesPrefixBy.nil [])
  simp only [List.append_nil] at h
  have hn : A.normalizeTokens (sentenceTokens A φ) = some (prefixScopeTags φ).reverse :=
    normalizeTokens_of_lexes h
  have hs : formulaScopes (prefixScopeTags φ).reverse = some [0] := foldl_scopeTags φ []
  rw [parsesSentenceCode, codeSentence_tokens, Encodable.encodek₂]
  simp only [Option.bind_some, hn, hs, decide_true]

private def formulaCodeScopesBy (head : FormulaHeadReader) (n : ℕ) : Option (List ℕ) :=
  ((Encodable.decode₂ (List ℕ) n).bind (normalizeTokensBy head)).bind formulaScopes

private theorem primrec_formulaCodeScopesBy {head : FormulaHeadReader} (hh : Primrec₂ head) :
    Primrec (formulaCodeScopesBy head) := by
  have normalized := (Primrec.decode₂ : Primrec (Encodable.decode₂ (List ℕ))).option_bind
    ((primrec_normalizeTokensBy hh).comp Primrec.snd).to₂
  exact normalized.option_bind (primrec_formulaScopes.comp Primrec.snd).to₂

private theorem formulaCodeScopesBy_sound (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    {readScope : ℕ → Option ℕ} (reader : A.ExactTermScope α readScope) {n k : ℕ}
    (h : formulaCodeScopesBy (A.normalizeFormulaHeadBy readScope) n = some [k]) :
    ∃ φ : L.BoundedFormula α k, Encodable.encode (A.boundedFormulaTokens φ) = n := by
  obtain ⟨raw, hraw, hnorm⟩ := Option.bind_eq_some_iff.mp
    (show (Encodable.decode₂ (List ℕ) n).bind
      (fun xs => (normalizeTokensBy (A.normalizeFormulaHeadBy readScope) xs).bind formulaScopes) =
        some [k] by simpa only [formulaCodeScopesBy, Option.bind_assoc] using h)
  obtain ⟨rev, hrev, hscope⟩ := Option.bind_eq_some_iff.mp hnorm
  obtain ⟨ps, htags, htoks, hvalid⟩ :=
    (lexesPrefixBy_of_normalizeTokensBy hrev).productions reader
  have he : (ps.map Prod.fst).reverse = rev := by rw [htags, List.reverse_reverse]
  rw [← he, formulaScopes, List.foldl_reverse] at hscope
  obtain ⟨stack, hs, hb⟩ := A.foldr_formulaScope_exact ps hvalid hscope
  rcases stack with _ | ⟨⟨j, φ⟩, _ | ⟨x, more⟩⟩
  · simp [stackScopes] at hs
  · have hj : j = k := by simpa [stackScopes] using hs
    subst j
    refine ⟨φ, ?_⟩
    have ht : A.boundedFormulaTokens φ = raw := by
      simpa only [stackTokens, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        hb.trans (by simpa only [List.append_nil] using htoks.symm)
    rw [ht]
    exact Encodable.decode₂_eq_some.mp hraw
  · simp [stackScopes] at hs

private theorem formulaCodeScopesBy_complete (A : FiniteAlphabet L) {α : Type*} [Encodable α]
    {scope : ℕ → Option ℕ} (reader : A.ExactTermScope α scope) {k : ℕ}
    (φ : L.BoundedFormula α k) :
    formulaCodeScopesBy (A.normalizeFormulaHeadBy scope)
      (Encodable.encode (A.boundedFormulaTokens φ)) = some [k] := by
  have h := LexesPrefixBy.prependFormula A reader φ (LexesPrefixBy.nil [])
  simp only [List.append_nil] at h
  have hn := normalizeTokensBy_of_lexes A.normalizeFormulaHeadBy_length_le h
  have hs : formulaScopes (prefixScopeTags φ).reverse = some [k] := foldl_scopeTags φ []
  rw [formulaCodeScopesBy, Encodable.encodek₂]
  simp only [Option.bind_some, hn, hs]

private def openFormulaCodeScopes (A : FiniteAlphabet L) : ℕ → Option (List ℕ) :=
  formulaCodeScopesBy (A.normalizeFormulaHeadBy A.openTermCodeScope)

private theorem primrec_openFormulaCodeScopes (A : FiniteAlphabet L) :
    Primrec A.openFormulaCodeScopes :=
  primrec_formulaCodeScopesBy (A.primrec_normalizeFormulaHeadBy A.primrec_openTermCodeScope)

private theorem openFormulaCodeScopes_eq_some_iff (A : FiniteAlphabet L) (n k : ℕ) :
    A.openFormulaCodeScopes n = some [k] ↔
      ∃ φ : L.BoundedFormula ℕ k, Encodable.encode (A.boundedFormulaTokens φ) = n :=
  ⟨A.formulaCodeScopesBy_sound A.exactTermScope_open,
    by rintro ⟨φ, rfl⟩; exact A.formulaCodeScopesBy_complete A.exactTermScope_open φ⟩

private theorem parsesSentenceCode_sound (A : FiniteAlphabet L) {n : ℕ}
    (h : A.parsesSentenceCode n = true) : ∃ φ : L.Sentence, A.codeSentence φ = n := by
  have h' := of_decide_eq_true h
  obtain ⟨raw, hraw, hnorm⟩ := Option.bind_eq_some_iff.mp
    (show (Encodable.decode₂ (List ℕ) n).bind
      (fun xs => (A.normalizeTokens xs).bind formulaScopes) = some [0] by
      simpa only [Option.bind_assoc] using h')
  obtain ⟨rev, hrev, hscope⟩ := Option.bind_eq_some_iff.mp hnorm
  obtain ⟨ps, htags, hbytes, hvalid⟩ := (lexesPrefix_of_normalizeTokens hrev).productions
  have he : (ps.map Prod.fst).reverse = rev := by rw [htags, List.reverse_reverse]
  rw [← he, formulaScopes, List.foldl_reverse] at hscope
  obtain ⟨stack, hs, hb⟩ := A.foldr_formulaScope_exact ps hvalid hscope
  rcases stack with _ | ⟨⟨k, φ⟩, _ | ⟨x, more⟩⟩
  · simp [stackScopes] at hs
  · have hk : k = 0 := by simpa [stackScopes] using hs
    subst k
    refine ⟨φ, ?_⟩
    have ht : sentenceTokens A φ = raw := by
      change A.boundedFormulaTokens φ = raw
      simpa only [stackTokens, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        hb.trans (by simpa only [List.append_nil] using hbytes.symm)
    rw [A.codeSentence_tokens, ht]
    exact Encodable.decode₂_eq_some.mp hraw
  · simp [stackScopes] at hs

/-- The range of the fixed structural sentence numbering is computable. -/
theorem computablePred_range_codeSentence (A : FiniteAlphabet L) :
    ComputablePred (· ∈ Set.range A.codeSentence) := by
  let b : ℕ → Prop := fun n => A.parsesSentenceCode n = true
  let _ : DecidablePred b := fun _ => inferInstanceAs (Decidable (_ = true))
  have hc : Computable (fun n => decide (b n)) :=
    A.primrec_parsesSentenceCode.to_comp.of_eq (fun n => by
      cases hb : A.parsesSentenceCode n <;> simp [b, hb])
  refine hc.computablePred.of_eq (fun n => ?_)
  exact ⟨A.parsesSentenceCode_sound, by rintro ⟨φ, rfl⟩; exact A.parsesSentenceCode_codeSentence φ⟩

/-- Zero encodes the empty token list, which is not the code of a sentence. -/
theorem codeSentence_ne_zero (A : FiniteAlphabet L) (φ : L.Sentence) : A.codeSentence φ ≠ 0 := by
  rw [codeSentence_tokens]
  have hne : sentenceTokens A φ ≠ [] := by
    cases φ <;> simp [sentenceTokens, BoundedFormula.listEncode]
  intro h
  exact hne (Encodable.encode_injective (h.trans Encodable.encode_list_nil.symm))

/-- The decoder rejects the empty token list. -/
theorem decodeSentence_zero (A : FiniteAlphabet L) : A.decodeSentence 0 = none := by
  cases h : A.decodeSentence 0 with
  | none => rfl
  | some φ => exact (A.codeSentence_ne_zero φ (A.decodeSentence_eq_some_iff.mp h)).elim

private def implicationToken (A : FiniteAlphabet L) : ℕ :=
  (sentenceTokens A (⊥ : L.Sentence).not).headD 0

private def numericTokens (n : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) n).getD []

private theorem primrec_numericTokens : Primrec numericTokens :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private theorem numericTokens_codeFormula (A : FiniteAlphabet L) {k : ℕ}
    (φ : L.BoundedFormula ℕ k) : numericTokens (A.codeFormula φ) = A.boundedFormulaTokens φ := by
  simp only [numericTokens, codeFormula, Encodable.encodek, Option.getD_some]

private def codeImp (p q : ℕ) : ℕ :=
  Encodable.encode ((3 : ℕ) :: (numericTokens p ++ numericTokens q))

private def codeAll (p : ℕ) : ℕ := Encodable.encode ((7 : ℕ) :: numericTokens p)

private def codeBottom : ℕ := Encodable.encode ([11] : List ℕ)

private theorem primrec_codeImp : Primrec₂ codeImp :=
  (Primrec.encode.comp (Primrec.list_cons.comp (Primrec.const 3)
    (Primrec.list_append.comp (primrec_numericTokens.comp Primrec.fst)
      (primrec_numericTokens.comp Primrec.snd)))).to₂

private theorem primrec_codeAll : Primrec codeAll :=
  Primrec.encode.comp (Primrec.list_cons.comp (Primrec.const 7) primrec_numericTokens)

private theorem codeImp_correct (A : FiniteAlphabet L) {k : ℕ}
    (φ ψ : L.BoundedFormula ℕ k) : codeImp (A.codeFormula φ) (A.codeFormula ψ) =
      A.codeFormula (φ.imp ψ) := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  simp only [codeImp, numericTokens_codeFormula]
  simp only [codeFormula, boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons,
    List.map_append, A.encode_numeralLetter]
  rfl

private theorem codeAll_correct (A : FiniteAlphabet L) {k : ℕ}
    (φ : L.BoundedFormula ℕ (k + 1)) : codeAll (A.codeFormula φ) = A.codeFormula φ.all := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  simp only [codeAll, numericTokens_codeFormula]
  simp only [codeFormula, boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons,
    A.encode_numeralLetter]

private theorem codeBottom_correct (A : FiniteAlphabet L) :
    codeBottom = A.codeFormula (⊥ : L.Formula ℕ) := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  change codeBottom = A.codeFormula (.falsum : L.Formula ℕ)
  simp only [codeBottom, codeFormula, boundedFormulaTokens, BoundedFormula.listEncode,
    List.map_cons, List.map_nil, A.encode_numeralLetter]

private def codeInstantiate (term body : ℕ) : ℕ :=
  Encodable.encode (instantiateFormulaTokens (numericTokens term) (numericTokens body))

private theorem primrec_codeInstantiate : Primrec₂ codeInstantiate :=
  (Primrec.encode.comp (primrec_instantiateFormulaTokens.comp
    (primrec_numericTokens.comp Primrec.fst) (primrec_numericTokens.comp Primrec.snd))).to₂

private def codeOpenTerm (A : FiniteAlphabet L) (t : L.Term ℕ) : ℕ :=
  Encodable.encode (A.numericTermTokens (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))

private theorem codeInstantiate_correct (A : FiniteAlphabet L) (t : L.Term ℕ) {k : ℕ}
    (φ : L.BoundedFormula ℕ (k + 1)) : codeInstantiate (A.codeOpenTerm t) (A.codeFormula φ) =
      A.codeFormula (Cslib.Logic.FOL.instantiate t φ) := by
  simp only [codeInstantiate, codeOpenTerm, numericTokens, Encodable.encodek, Option.getD_some,
    A.instantiateFormulaTokens_correct, codeFormula]

private theorem codeOpenTerm_var (A : FiniteAlphabet L) (x : ℕ) :
    A.codeOpenTerm (Term.var x) = Encodable.encode ([4 * x] : List ℕ) := by
  change Encodable.encode ([2 * (2 * x)] : List ℕ) = Encodable.encode ([4 * x] : List ℕ)
  rw [show 2 * (2 * x) = 4 * x by omega]

-- An equality atom at scope zero consists of two even, scope-tagged term tokens.
private def scopedOpenTermCode (n : ℕ) : ℕ := 2 * Nat.pair 0 n

private theorem primrec_scopedOpenTermCode : Primrec scopedOpenTermCode :=
  Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)

private theorem scopedOpenTermCode_correct (A : FiniteAlphabet L) (t : L.Term ℕ) :
    scopedOpenTermCode (A.codeOpenTerm t) =
      A.openTermToken (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) := rfl

private theorem exists_relabel_inl (t : L.Term (ℕ ⊕ Fin 0)) :
    ∃ s : L.Term ℕ, s.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0) = t := by
  induction t with
  | var x =>
    rcases x with x | i
    · exact ⟨.var x, rfl⟩
    · exact Fin.elim0 i
  | func f ts ih =>
    choose ss hs using ih
    exact ⟨.func f ss, congrArg (Term.func f) (funext hs)⟩

private theorem openTermCodeScope_scope_zero (A : FiniteAlphabet L) (n : ℕ) :
    A.openTermCodeScope (scopedOpenTermCode n) = some 0 ↔ ∃ t, A.codeOpenTerm t = n := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (A.exactTermScope_open (scopedOpenTermCode n) 0).mp h
    obtain ⟨t, rfl⟩ := exists_relabel_inl s
    refine ⟨t, ?_⟩
    change A.openTermToken (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) = scopedOpenTermCode n at hs
    rw [← A.scopedOpenTermCode_correct t] at hs
    unfold scopedOpenTermCode at hs
    have ht : Nat.pair 0 (A.codeOpenTerm t) = Nat.pair 0 n := by omega
    simpa only [Nat.unpair_pair] using congrArg (fun v : ℕ => v.unpair.2) ht
  · rintro ⟨t, rfl⟩
    exact (A.exactTermScope_open _ _).mpr ⟨_, (A.scopedOpenTermCode_correct t).symm⟩

private def codeEqual (s t : ℕ) : ℕ :=
  Encodable.encode [scopedOpenTermCode s, scopedOpenTermCode t]

private theorem primrec_codeEqual : Primrec₂ codeEqual :=
  (Primrec.encode.comp (Primrec.list_cons.comp (primrec_scopedOpenTermCode.comp Primrec.fst)
    (Primrec.list_cons.comp (primrec_scopedOpenTermCode.comp Primrec.snd) (Primrec.const [])))).to₂

private theorem codeEqual_correct (A : FiniteAlphabet L) (s t : L.Term ℕ) :
    codeEqual (A.codeOpenTerm s) (A.codeOpenTerm t) = A.codeFormula (s.equal t) := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  change codeEqual (A.codeOpenTerm s) (A.codeOpenTerm t) = A.codeFormula
    (.equal (s.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
  simp only [codeEqual, codeFormula, boundedFormulaTokens, BoundedFormula.listEncode,
    List.map_cons, List.map_nil, A.encode_scopedTermLetter, A.scopedOpenTermCode_correct]

private def codeUsesFree (x n : ℕ) : Bool := formulaTokensUseFree x (numericTokens n)

private theorem primrec_codeUsesFree : Primrec₂ codeUsesFree :=
  (primrec_formulaTokensUseFree.comp Primrec.fst (primrec_numericTokens.comp Primrec.snd)).to₂

private theorem codeUsesFree_correct (A : FiniteAlphabet L) {k : ℕ}
    (φ : L.BoundedFormula ℕ k) (x : ℕ) :
    codeUsesFree x (A.codeFormula φ) = true ↔ x ∈ φ.freeVarFinset := by
  rw [codeUsesFree, numericTokens_codeFormula, A.formulaTokensUseFree_correct]

-- A certificate line concludes a scope-zero formula under a finite list of scope-zero formulas.
private abbrev NumericJudgment := List ℕ × ℕ

private def checkFormulaCode (A : FiniteAlphabet L) (scope code : ℕ) : Bool :=
  decide (A.openFormulaCodeScopes code = some [scope])

private theorem primrec_checkFormulaCode (A : FiniteAlphabet L) : Primrec₂ A.checkFormulaCode :=
  (Primrec.eq.comp (A.primrec_openFormulaCodeScopes.comp Primrec.snd)
    (Primrec.option_some.comp (Primrec.list_cons.comp Primrec.fst (Primrec.const [])))).decide.to₂

private theorem checkFormulaCode_correct (A : FiniteAlphabet L) (n k : ℕ) :
    A.checkFormulaCode k n = true ↔ ∃ φ : L.BoundedFormula ℕ k, A.codeFormula φ = n := by
  rw [checkFormulaCode, decide_eq_true_eq]; exact A.openFormulaCodeScopes_eq_some_iff n k

private def checkJudgment (A : FiniteAlphabet L) (j : NumericJudgment) : Bool :=
  j.1.all (A.checkFormulaCode 0) && A.checkFormulaCode 0 j.2

private theorem primrec_checkJudgment (A : FiniteAlphabet L) : Primrec A.checkJudgment :=
  Primrec.and.comp
    (Primrec.list_all Primrec.fst ((A.primrec_checkFormulaCode.comp (Primrec.const 0)
      Primrec.snd).to₂))
    (A.primrec_checkFormulaCode.comp (Primrec.const 0) Primrec.snd)

private def codeJudgment (A : FiniteAlphabet L) (Γ : List (L.Formula ℕ))
    (φ : L.Formula ℕ) : NumericJudgment := (Γ.map A.codeFormula, A.codeFormula φ)

private theorem checkContext_correct (A : FiniteAlphabet L) (ctx : List ℕ) :
    ctx.all (A.checkFormulaCode 0) = true ↔
      ∃ Γ : List (L.Formula ℕ), Γ.map A.codeFormula = ctx := by
  induction ctx with
  | nil => simp
  | cons n ns ih =>
    simp only [List.all_cons, Bool.and_eq_true, A.checkFormulaCode_correct, ih]
    constructor
    · rintro ⟨⟨φ, rfl⟩, ⟨Γ, rfl⟩⟩
      exact ⟨φ :: Γ, rfl⟩
    · rintro ⟨Γ, h⟩
      cases Γ with
      | nil => simp at h
      | cons φ Γ =>
        obtain ⟨hφ, hΓ⟩ := List.cons.inj h
        exact ⟨⟨φ, hφ⟩, ⟨Γ, hΓ⟩⟩

private theorem checkJudgment_correct (A : FiniteAlphabet L) (j : NumericJudgment) :
    A.checkJudgment j = true ↔ ∃ (Γ : List (L.Formula ℕ)) (φ : L.Formula ℕ),
      A.codeJudgment Γ φ = j := by
  rw [checkJudgment, Bool.and_eq_true, A.checkContext_correct, A.checkFormulaCode_correct]
  constructor
  · rintro ⟨⟨Γ, hΓ⟩, ⟨φ, hφ⟩⟩
    exact ⟨Γ, φ, Prod.ext hΓ hφ⟩
  · rintro ⟨Γ, φ, rfl⟩
    exact ⟨⟨Γ, rfl⟩, ⟨φ, rfl⟩⟩

private theorem codeJudgment_inj (A : FiniteAlphabet L) {Γ Δ : List (L.Formula ℕ)}
    {φ ψ : L.Formula ℕ} (h : A.codeJudgment Γ φ = A.codeJudgment Δ ψ) : Γ = Δ ∧ φ = ψ := by
  have hm := (Prod.mk.inj h).1
  have hf := A.codeFormula_injective 0
  exact ⟨List.map_injective_iff.mpr hf hm, hf (Prod.mk.inj h).2⟩

-- A proof is a finite list of instructions in dependency order. Each instruction supplies
-- its conclusion and the data of one natural-deduction rule. Premises must be earlier lines.
private abbrev NumericInstruction := NumericJudgment × ℕ × ℕ × ℕ × ℕ

private def codeTermOK (A : FiniteAlphabet L) (n : ℕ) : Bool :=
  decide (A.openTermCodeScope (scopedOpenTermCode n) = some 0)

private theorem primrec_codeTermOK (A : FiniteAlphabet L) : Primrec A.codeTermOK :=
  (Primrec.eq.comp (A.primrec_openTermCodeScope.comp primrec_scopedOpenTermCode)
    (Primrec.const (some 0))).decide

private theorem codeTermOK_correct (A : FiniteAlphabet L) (n : ℕ) :
    A.codeTermOK n = true ↔ ∃ t, A.codeOpenTerm t = n := by
  rw [codeTermOK, decide_eq_true_eq, A.openTermCodeScope_scope_zero]

private def allFresh (x : ℕ) (ctx : List ℕ) : Bool := ctx.all (fun code => !codeUsesFree x code)

private theorem primrec_allFresh : Primrec₂ allFresh :=
  (Primrec.list_all Primrec.snd (Primrec.not.comp (primrec_codeUsesFree.comp
    (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).to₂

private theorem allFresh_correct (A : FiniteAlphabet L) (x : ℕ) (Γ : List (L.Formula ℕ)) :
    allFresh x (Γ.map A.codeFormula) = true ↔ ∀ ψ ∈ Γ, x ∉ ψ.freeVarFinset := by
  simp only [allFresh, List.all_map, List.all_eq_true, Function.comp_apply,
    Bool.not_eq_true', ← Bool.not_eq_true, A.codeUsesFree_correct]

private def codeVariable (x : ℕ) : ℕ := Encodable.encode ([4 * x] : List ℕ)

private theorem primrec_codeVariable : Primrec codeVariable :=
  Primrec.encode.comp (Primrec.list_cons.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const []))

private def seenJudgment (seen : List NumericJudgment) (ctx : List ℕ) (φ : ℕ) : Bool :=
  seen.any (fun j => decide (j = (ctx, φ)))

private theorem seenJudgment_eq_true_iff (seen : List NumericJudgment) (ctx : List ℕ) (φ : ℕ) :
    seenJudgment seen ctx φ = true ↔ (ctx, φ) ∈ seen := by
  simp [seenJudgment, List.any_eq_true]

-- Each tag is checked against the corresponding constructor of `FOL.Derivable`.
-- `p`, `q`, and `r` carry formulas, term codes or an eigenvariable as required by the rule.
private def checkInference (A : FiniteAlphabet L) (seen : List NumericJudgment)
    (line : NumericInstruction) : Bool :=
  let ⟨⟨ctx, φ⟩, rule, p, q, r⟩ := line
  if rule = 0 then ctx.any (fun n => decide (n = φ))
  else if rule = 1 then
    decide (φ = codeImp p q) && seenJudgment seen (p :: ctx) q
  else if rule = 2 then
    seenJudgment seen ctx (codeImp p φ) && seenJudgment seen ctx p
  else if rule = 3 then
    seenJudgment seen (codeImp φ codeBottom :: ctx) codeBottom
  else if rule = 4 then
    A.checkFormulaCode 1 p && decide (φ = codeAll p) && allFresh q ctx && !codeUsesFree q p &&
      seenJudgment seen ctx (codeInstantiate (codeVariable q) p)
  else if rule = 5 then
    A.checkFormulaCode 1 p && A.codeTermOK q && seenJudgment seen ctx (codeAll p) &&
      decide (φ = codeInstantiate q p)
  else if rule = 6 then
    A.codeTermOK p && decide (φ = codeEqual p p)
  else if rule = 7 then
    A.checkFormulaCode 1 p && A.codeTermOK q && A.codeTermOK r &&
      seenJudgment seen ctx (codeEqual q r) && seenJudgment seen ctx (codeInstantiate q p) &&
      decide (φ = codeInstantiate r p)
  else false

private theorem primrec_list_has {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (xs : List α) (x : α) => xs.any (fun y => decide (y = x))) :=
  (Primrec.list_any Primrec.fst
    ((Primrec.eq.comp (Primrec.snd : Primrec (fun p : (List α × α) × α => p.2))
      (Primrec.snd.comp Primrec.fst)).decide).to₂).to₂

private theorem primrec_seenJudgment :
    Primrec₂ (fun (seen : List NumericJudgment) (j : NumericJudgment) =>
      seenJudgment seen j.1 j.2) := by
  refine (primrec_list_has (α := NumericJudgment)).of_eq ?_
  intro seen j
  rcases j with ⟨ctx, φ⟩
  rfl

private theorem primrec_checkInference (A : FiniteAlphabet L) : Primrec₂ A.checkInference := by
  let I := List NumericJudgment × NumericInstruction
  have hseen : Primrec (fun x : I => x.1) := Primrec.fst
  have hline : Primrec (fun x : I => x.2) := Primrec.snd
  have hΓ : Primrec (fun x : I => x.2.1.1) := Primrec.fst.comp (Primrec.fst.comp hline)
  have hφ : Primrec (fun x : I => x.2.1.2) := Primrec.snd.comp (Primrec.fst.comp hline)
  have ht := Primrec.snd.comp hline
  have htag := Primrec.fst.comp ht
  have hp := Primrec.fst.comp (Primrec.snd.comp ht)
  have hq := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hr := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  let seen {Γ : I → List ℕ} {φ : I → ℕ} (hΓ : Primrec Γ) (hφ : Primrec φ) :=
    primrec_seenJudgment.comp hseen (Primrec.pair hΓ hφ)
  have hzero := primrec_list_has.comp hΓ hφ
  have hone := Primrec.and.comp (Primrec.eq.comp hφ (primrec_codeImp.comp hp hq)).decide
    (seen (Primrec.list_cons.comp hp hΓ) hq)
  have htwo := Primrec.and.comp (seen hΓ (primrec_codeImp.comp hp hφ)) (seen hΓ hp)
  have hthree := seen (Primrec.list_cons.comp
    (primrec_codeImp.comp hφ (Primrec.const codeBottom)) hΓ) (Primrec.const codeBottom)
  have hbody := A.primrec_checkFormulaCode.comp (Primrec.const 1) hp
  have hfour := Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp hbody (Primrec.eq.comp hφ (primrec_codeAll.comp hp)).decide)
        (primrec_allFresh.comp hq hΓ))
      (Primrec.not.comp (primrec_codeUsesFree.comp hq hp)))
    (seen hΓ (primrec_codeInstantiate.comp (primrec_codeVariable.comp hq) hp))
  have hfive := Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp hbody (A.primrec_codeTermOK.comp hq))
      (seen hΓ (primrec_codeAll.comp hp)))
    (Primrec.eq.comp hφ (primrec_codeInstantiate.comp hq hp)).decide
  have hsix := Primrec.and.comp (A.primrec_codeTermOK.comp hp)
    (Primrec.eq.comp hφ (primrec_codeEqual.comp hp hp)).decide
  have hseven := Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hbody (A.primrec_codeTermOK.comp hq))
        (A.primrec_codeTermOK.comp hr)) (seen hΓ (primrec_codeEqual.comp hq hr)))
      (seen hΓ (primrec_codeInstantiate.comp hq hp)))
    (Primrec.eq.comp hφ (primrec_codeInstantiate.comp hr hp)).decide
  let rule (n : ℕ) {f g : I → Bool} (hf : Primrec f) (hg : Primrec g) :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const n)) hf hg
  refine (rule 0 hzero (rule 1 hone (rule 2 htwo (rule 3 hthree
    (rule 4 hfour (rule 5 hfive (rule 6 hsix
      (rule 7 hseven (Primrec.const false))))))))).to₂.of_eq ?_
  rintro seen ⟨⟨Γ, φ⟩, tag, p, q, r⟩
  rfl

private def SoundJudgment (A : FiniteAlphabet L) (j : NumericJudgment) : Prop :=
  ∃ (Γ : List (L.Formula ℕ)) (φ : L.Formula ℕ),
    A.codeJudgment Γ φ = j ∧ Cslib.Logic.FOL.Derivable Γ φ

private theorem derivable_of_seen (A : FiniteAlphabet L) {seen : List NumericJudgment}
    (hs : ∀ j ∈ seen, A.SoundJudgment j) {Γ : List (L.Formula ℕ)} {φ : L.Formula ℕ}
    (h : seenJudgment seen (Γ.map A.codeFormula) (A.codeFormula φ) = true) :
    Cslib.Logic.FOL.Derivable Γ φ := by
  obtain ⟨Δ, ψ, hcode, hd⟩ := hs _ ((seenJudgment_eq_true_iff ..).mp h)
  obtain ⟨rfl, rfl⟩ := A.codeJudgment_inj (show A.codeJudgment Δ ψ = A.codeJudgment Γ φ from hcode)
  exact hd

private theorem split_seen_context (A : FiniteAlphabet L) {seen : List NumericJudgment}
    (hs : ∀ j ∈ seen, A.SoundJudgment j) {Γ : List (L.Formula ℕ)} {p q : ℕ}
    (h : seenJudgment seen (p :: Γ.map A.codeFormula) q = true) :
    ∃ (φ ψ : L.Formula ℕ), A.codeFormula φ = p ∧ A.codeFormula ψ = q ∧
      Cslib.Logic.FOL.Derivable (φ :: Γ) ψ := by
  obtain ⟨Δ, ψ, hcode, hd⟩ := hs _ ((seenJudgment_eq_true_iff ..).mp h)
  have hctx := congrArg Prod.fst hcode
  have hq := congrArg Prod.snd hcode
  cases Δ with
  | nil => simp [codeJudgment] at hctx
  | cons φ Δ =>
    change A.codeFormula φ :: Δ.map A.codeFormula = p :: Γ.map A.codeFormula at hctx
    obtain ⟨hp, hm⟩ := List.cons.inj hctx
    have hΔ : Δ = Γ := List.map_injective_iff.mpr (A.codeFormula_injective 0) hm
    subst Δ
    exact ⟨φ, ψ, hp, hq, hd⟩

open Cslib.Logic.FOL in
private theorem checkInference_sound (A : FiniteAlphabet L) {seen : List NumericJudgment}
    (hs : ∀ j ∈ seen, A.SoundJudgment j) (Γ : List (L.Formula ℕ)) (φ : L.Formula ℕ)
    (rule p q r : ℕ) (h : A.checkInference seen (A.codeJudgment Γ φ, rule, p, q, r) = true) :
    Derivable Γ φ := by
  simp only [checkInference, codeJudgment] at h
  split at h
  · simp only [List.any_eq_true] at h
    obtain ⟨n, hn, he⟩ := h
    obtain ⟨ψ, hψ, hcode⟩ := List.mem_map.mp hn
    have hEq := A.codeFormula_injective 0 (hcode.trans (of_decide_eq_true he))
    exact .ax (hEq ▸ hψ)
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨χ, ψ, hp, hq, hd⟩ := A.split_seen_context hs h.2
    have he : φ = χ.imp ψ := A.codeFormula_injective 0 (by
      rw [← A.codeImp_correct χ ψ, hp, hq]; exact of_decide_eq_true h.1)
    exact he ▸ (.impI hd : Derivable Γ (χ.imp ψ))
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨Δ, χ, he, hp⟩ := hs _ ((seenJudgment_eq_true_iff ..).mp h.2)
    have hm : Δ.map A.codeFormula = Γ.map A.codeFormula := congrArg Prod.fst he
    have hΔ : Δ = Γ := List.map_injective_iff.mpr (A.codeFormula_injective 0) hm
    have hcode : A.codeFormula χ = p := congrArg Prod.snd he
    subst Δ
    have hi : seenJudgment seen (Γ.map A.codeFormula) (A.codeFormula (χ.imp φ)) = true := by
      rw [← A.codeImp_correct, hcode]; exact h.1
    exact .impE (A.derivable_of_seen hs hi) hp
  split at h
  · have hi : seenJudgment seen ((φ.not :: Γ).map A.codeFormula)
        (A.codeFormula (⊥ : L.Formula ℕ)) = true := by
      change seenJudgment seen (A.codeFormula (φ.imp ⊥) :: Γ.map A.codeFormula)
        (A.codeFormula (⊥ : L.Formula ℕ)) = true
      rw [← A.codeImp_correct, ← A.codeBottom_correct]
      exact h
    exact .byContra (A.derivable_of_seen hs hi)
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hp, hall⟩, hctx⟩, hfresh⟩, hprev⟩ := h
    obtain ⟨ψ, rfl⟩ := (A.checkFormulaCode_correct p 1).mp hp
    have hEq : φ = ψ.all := A.codeFormula_injective 0 (by
      rw [← A.codeAll_correct]; exact of_decide_eq_true hall)
    subst φ
    have hv : q ∉ ψ.freeVarFinset := by
      intro hmem
      rw [(A.codeUsesFree_correct ψ q).mpr hmem] at hfresh
      contradiction
    have hi : seenJudgment seen (Γ.map A.codeFormula)
        (A.codeFormula (instantiate (Term.var q) ψ)) = true := by
      rw [← A.codeInstantiate_correct, A.codeOpenTerm_var]
      exact hprev
    exact .allI ((A.allFresh_correct q Γ).mp hctx) hv (A.derivable_of_seen hs hi)
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp, hq⟩, hprev⟩, heq⟩ := h
    obtain ⟨ψ, rfl⟩ := (A.checkFormulaCode_correct p 1).mp hp
    obtain ⟨t, rfl⟩ := (A.codeTermOK_correct q).mp hq
    have hEq : φ = instantiate t ψ := A.codeFormula_injective 0 (by
      rw [← A.codeInstantiate_correct]; exact of_decide_eq_true heq)
    subst φ
    rw [A.codeAll_correct] at hprev
    exact .allE t (A.derivable_of_seen hs hprev)
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨t, rfl⟩ := (A.codeTermOK_correct p).mp h.1
    rw [A.codeEqual_correct] at h
    have he : φ = t.equal t := A.codeFormula_injective 0 (of_decide_eq_true h.2)
    exact he ▸ (.refl t : Derivable Γ (t.equal t))
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, heq⟩, hleft⟩, hout⟩ := h
    obtain ⟨ψ, rfl⟩ := (A.checkFormulaCode_correct p 1).mp hp
    obtain ⟨s, rfl⟩ := (A.codeTermOK_correct q).mp hq
    obtain ⟨t, rfl⟩ := (A.codeTermOK_correct r).mp hr
    rw [A.codeEqual_correct] at heq
    rw [A.codeInstantiate_correct] at hleft hout
    have he : φ = instantiate t ψ := A.codeFormula_injective 0 (of_decide_eq_true hout)
    subst φ
    exact .subst (A.derivable_of_seen hs heq) (A.derivable_of_seen hs hleft)
  · contradiction

private def checkProofStep (A : FiniteAlphabet L) (line : NumericInstruction)
    (seen : List NumericJudgment) : Option (List NumericJudgment) :=
  bif A.checkJudgment line.1 && A.checkInference seen line then some (line.1 :: seen) else none

private theorem primrec_checkProofStep (A : FiniteAlphabet L) : Primrec₂ A.checkProofStep :=
  (Primrec.cond (Primrec.and.comp (A.primrec_checkJudgment.comp (Primrec.fst.comp Primrec.fst))
      (A.primrec_checkInference.comp Primrec.snd Primrec.fst))
    (Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec.const none)).to₂

private def checkProofFrom (A : FiniteAlphabet L) (seen : List NumericJudgment)
    (proof : List NumericInstruction) : Option (List NumericJudgment) :=
  proof.foldl (fun acc line => acc.bind (A.checkProofStep line)) (some seen)

private def checkProof (A : FiniteAlphabet L) (proof : List NumericInstruction) :
    Option (List NumericJudgment) := A.checkProofFrom [] proof

private theorem primrec_checkProof (A : FiniteAlphabet L) : Primrec A.checkProof := by
  let X := List NumericInstruction × (Option (List NumericJudgment) × NumericInstruction)
  have state : Primrec (fun p : X => p.2.1) := Primrec.fst.comp Primrec.snd
  have line : Primrec (fun p : X × List NumericJudgment => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have step := state.option_bind (A.primrec_checkProofStep.comp line Primrec.snd).to₂
  exact Primrec.list_foldl Primrec.id (Primrec.const (some [])) step.to₂

private theorem checkProofStep_sound (A : FiniteAlphabet L) {line : NumericInstruction}
    {seen out : List NumericJudgment} (hs : ∀ j ∈ seen, A.SoundJudgment j)
    (h : A.checkProofStep line seen = some out) : ∀ j ∈ out, A.SoundJudgment j := by
  rcases line with ⟨j, tag, p, q, r⟩
  cases hc : A.checkJudgment j && A.checkInference seen (j, tag, p, q, r) with
  | false => simp [checkProofStep, hc] at h
  | true =>
    have he : j :: seen = out := by simpa [checkProofStep, hc] using h
    subst out
    have hs' : A.checkJudgment j = true ∧ A.checkInference seen (j, tag, p, q, r) = true := by
      simpa only [Bool.and_eq_true] using hc
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨Γ, φ, rfl⟩ := (A.checkJudgment_correct _).mp hs'.1
      exact ⟨Γ, φ, rfl, A.checkInference_sound hs Γ φ tag p q r hs'.2⟩
    · exact hs k hk

private theorem checkProof_sound (A : FiniteAlphabet L) {proof : List NumericInstruction}
    {out : List NumericJudgment} (h : A.checkProof proof = some out) :
    ∀ j ∈ out, A.SoundJudgment j := by
  let step := fun (acc : Option (List NumericJudgment)) line => acc.bind (A.checkProofStep line)
  have run (lines : List NumericInstruction) (acc : Option (List NumericJudgment))
      (ha : ∀ js, acc = some js → ∀ j ∈ js, A.SoundJudgment j)
      (hr : lines.foldl step acc = some out) : ∀ j ∈ out, A.SoundJudgment j := by
    induction lines generalizing acc with
    | nil => exact ha out hr
    | cons line rest ih =>
      apply ih (step acc line) _ hr
      intro js hj
      obtain ⟨prev, hap, hstep⟩ := Option.bind_eq_some_iff.mp hj
      exact A.checkProofStep_sound (ha prev hap) hstep
  exact run proof (some []) (by rintro _ ⟨rfl⟩ _ h; cases h) h

private theorem checkProofFrom_append (A : FiniteAlphabet L) {seen mid out : List NumericJudgment}
    {p q : List NumericInstruction} (hp : A.checkProofFrom seen p = some mid)
    (hq : A.checkProofFrom mid q = some out) : A.checkProofFrom seen (p ++ q) = some out := by
  unfold checkProofFrom at hp hq ⊢
  simpa only [List.foldl_append, hp] using hq

-- A trace can be appended to any earlier accumulator, without losing earlier judgments.
private def CanCheck (A : FiniteAlphabet L) (j : NumericJudgment) : Prop :=
  ∀ seen, ∃ proof out, A.checkProofFrom seen proof = some out ∧ j ∈ out ∧ seen ⊆ out

private theorem canCheck_list (A : FiniteAlphabet L) {goals : List NumericJudgment}
    (hg : ∀ j ∈ goals, A.CanCheck j) (seen : List NumericJudgment) :
    ∃ proof out, A.checkProofFrom seen proof = some out ∧ goals ⊆ out ∧ seen ⊆ out := by
  induction goals generalizing seen with
  | nil => exact ⟨[], seen, rfl, List.nil_subset _, fun _ h => h⟩
  | cons j js ih =>
    obtain ⟨p, mid, hp, hj, hmid⟩ := hg j (List.mem_cons_self ..) seen
    obtain ⟨q, out, hq, hjs, hout⟩ := ih (fun k hk => hg k (List.mem_cons_of_mem _ hk)) mid
    refine ⟨p ++ q, out, A.checkProofFrom_append hp hq, ?_, fun k hk => hout (hmid hk)⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hout hj
    · exact hjs hk

private theorem canCheck_of_rule (A : FiniteAlphabet L) (j : NumericJudgment)
    (tag p q r : ℕ) (premises : List NumericJudgment) (hj : A.checkJudgment j = true)
    (hprior : ∀ k ∈ premises, A.CanCheck k)
    (hstep : ∀ seen, premises ⊆ seen → A.checkInference seen (j, tag, p, q, r) = true) :
    A.CanCheck j := by
  intro seen
  obtain ⟨trace, mid, htrace, hprem, hseen⟩ := A.canCheck_list hprior seen
  refine ⟨trace ++ [(j, tag, p, q, r)], j :: mid, A.checkProofFrom_append htrace ?_,
    List.mem_cons_self .., fun k hk => List.mem_cons_of_mem _ (hseen hk)⟩
  have he := hstep mid hprem
  simp [checkProofFrom, checkProofStep, hj, he]

private theorem checkJudgment_codeJudgment (A : FiniteAlphabet L) (Γ : List (L.Formula ℕ))
    (φ : L.Formula ℕ) : A.checkJudgment (A.codeJudgment Γ φ) = true :=
  (A.checkJudgment_correct _).mpr ⟨Γ, φ, rfl⟩

open Cslib.Logic.FOL in
private theorem canCheck_of_derivable (A : FiniteAlphabet L) {Γ : List (L.Formula ℕ)}
    {φ : L.Formula ℕ} (h : Derivable Γ φ) : A.CanCheck (A.codeJudgment Γ φ) := by
  induction h with
  | @ax Γ φ hf =>
    refine A.canCheck_of_rule _ 0 0 0 0 [] (A.checkJudgment_codeJudgment Γ φ)
      (by simp) fun _ _ => ?_
    change (Γ.map A.codeFormula).any (fun n => decide (n = A.codeFormula φ)) = true
    rw [List.any_eq_true]
    exact ⟨A.codeFormula φ, List.mem_map_of_mem hf, by simp⟩
  | @impI Γ χ ψ h ih =>
    refine A.canCheck_of_rule _ 1 (A.codeFormula χ) (A.codeFormula ψ) 0
      [A.codeJudgment (χ :: Γ) ψ] (A.checkJudgment_codeJudgment Γ _) (by simpa using ih) ?_
    intro seen hp
    have hm := hp (List.mem_cons_self ..)
    simpa [checkInference, codeJudgment, A.codeImp_correct, seenJudgment_eq_true_iff] using hm
  | @impE Γ χ ψ h₁ h₂ ih₁ ih₂ =>
    refine A.canCheck_of_rule _ 2 (A.codeFormula χ) 0 0
      [A.codeJudgment Γ (χ.imp ψ), A.codeJudgment Γ χ] (A.checkJudgment_codeJudgment Γ _)
      (by simp [ih₁, ih₂]) ?_
    intro seen hp
    have hm₁ : A.codeJudgment Γ (χ.imp ψ) ∈ seen := hp (by simp)
    have hm₂ : A.codeJudgment Γ χ ∈ seen := hp (by simp)
    simpa [checkInference, codeJudgment, A.codeImp_correct, seenJudgment_eq_true_iff]
      using And.intro hm₁ hm₂
  | @byContra Γ φ h ih =>
    refine A.canCheck_of_rule _ 3 0 0 0 [A.codeJudgment (φ.not :: Γ) ⊥]
      (A.checkJudgment_codeJudgment Γ _) (by simpa using ih) ?_
    intro seen hp
    have hm := hp (List.mem_cons_self ..)
    have hnot : codeImp (A.codeFormula φ) codeBottom = A.codeFormula φ.not := by
      rw [A.codeBottom_correct, A.codeImp_correct]; rfl
    change seenJudgment seen (codeImp (A.codeFormula φ) codeBottom :: Γ.map A.codeFormula)
      codeBottom = true
    rw [hnot, A.codeBottom_correct, seenJudgment_eq_true_iff]
    exact hm
  | @allI Γ body x hx hbody h ih =>
    refine A.canCheck_of_rule _ 4 (A.codeFormula body) x 0
      [A.codeJudgment Γ (instantiate (Term.var x) body)]
      (A.checkJudgment_codeJudgment Γ _) (by simpa using ih) ?_
    intro seen hp
    have hm := hp (List.mem_cons_self ..)
    have hf := (A.checkFormulaCode_correct (A.codeFormula body) 1).mpr ⟨body, rfl⟩
    have hctx := (A.allFresh_correct x Γ).mpr hx
    have hn : codeUsesFree x (A.codeFormula body) = false := by
      cases he : codeUsesFree x (A.codeFormula body)
      · rfl
      · exact (hbody ((A.codeUsesFree_correct body x).mp he)).elim
    have hv : codeVariable x = A.codeOpenTerm (Term.var x) := (A.codeOpenTerm_var x).symm
    simpa [checkInference, codeJudgment, hf, hctx, hn, hv, A.codeAll_correct,
      A.codeInstantiate_correct, seenJudgment_eq_true_iff] using hm
  | @allE Γ body t h ih =>
    refine A.canCheck_of_rule _ 5 (A.codeFormula body) (A.codeOpenTerm t) 0
      [A.codeJudgment Γ body.all] (A.checkJudgment_codeJudgment Γ _)
      (by simpa using ih) ?_
    intro seen hp
    have hm := hp (List.mem_cons_self ..)
    have hf := (A.checkFormulaCode_correct (A.codeFormula body) 1).mpr ⟨body, rfl⟩
    have ht := (A.codeTermOK_correct (A.codeOpenTerm t)).mpr ⟨t, rfl⟩
    simpa [checkInference, codeJudgment, hf, ht, A.codeAll_correct, A.codeInstantiate_correct,
      seenJudgment_eq_true_iff] using hm
  | @refl Γ t =>
    refine A.canCheck_of_rule _ 6 (A.codeOpenTerm t) 0 0 []
      (A.checkJudgment_codeJudgment Γ _) (by simp) fun _ _ => ?_
    have ht := (A.codeTermOK_correct (A.codeOpenTerm t)).mpr ⟨t, rfl⟩
    simp [checkInference, codeJudgment, ht, A.codeEqual_correct]
  | @subst Γ body s t h₁ h₂ ih₁ ih₂ =>
    refine A.canCheck_of_rule _ 7 (A.codeFormula body) (A.codeOpenTerm s) (A.codeOpenTerm t)
      [A.codeJudgment Γ (s.equal t), A.codeJudgment Γ (instantiate s body)]
      (A.checkJudgment_codeJudgment Γ _) (by simp [ih₁, ih₂]) ?_
    intro seen hp
    have hm₁ : A.codeJudgment Γ (s.equal t) ∈ seen := hp (by simp)
    have hm₂ : A.codeJudgment Γ (instantiate s body) ∈ seen := hp (by simp)
    have hf := (A.checkFormulaCode_correct (A.codeFormula body) 1).mpr ⟨body, rfl⟩
    have hs := (A.codeTermOK_correct (A.codeOpenTerm s)).mpr ⟨s, rfl⟩
    have ht := (A.codeTermOK_correct (A.codeOpenTerm t)).mpr ⟨t, rfl⟩
    simpa [checkInference, codeJudgment, hf, hs, ht, A.codeEqual_correct,
      A.codeInstantiate_correct, seenJudgment_eq_true_iff] using And.intro hm₁ hm₂

private def checkDerivationCode (A : FiniteAlphabet L) (j : NumericJudgment) (n : ℕ) : Bool :=
  let checked := (Encodable.decode₂ (List NumericInstruction) n).bind A.checkProof
  seenJudgment (checked.getD []) j.1 j.2

private theorem primrec_checkDerivationCode (A : FiniteAlphabet L) :
    Primrec₂ A.checkDerivationCode :=
  let dec : Primrec (fun p : NumericJudgment × ℕ =>
      Encodable.decode₂ (List NumericInstruction) p.2) := Primrec.decode₂.comp Primrec.snd
  let scan := dec.option_bind (A.primrec_checkProof.comp Primrec.snd).to₂
  (primrec_seenJudgment.comp (Primrec.option_getD.comp scan (Primrec.const [])) Primrec.fst).to₂

private theorem exists_checkDerivationCode (A : FiniteAlphabet L) (j : NumericJudgment) :
    (∃ n, A.checkDerivationCode j n = true) ↔ A.SoundJudgment j := by
  constructor
  · rintro ⟨n, h⟩
    unfold checkDerivationCode at h
    cases hc : (Encodable.decode₂ (List NumericInstruction) n).bind A.checkProof with
    | none => simp [hc, seenJudgment] at h
    | some seen =>
      obtain ⟨trace, _, he⟩ := Option.bind_eq_some_iff.mp hc
      exact A.checkProof_sound (proof := trace) he _
        ((seenJudgment_eq_true_iff ..).mp (by simpa only [hc, Option.getD_some] using h))
  · rintro ⟨Γ, φ, rfl, hp⟩
    obtain ⟨trace, seen, htrace, hmem, _⟩ := A.canCheck_of_derivable hp []
    refine ⟨Encodable.encode trace, ?_⟩
    simp only [checkDerivationCode, Encodable.encodek₂, Option.bind_some,
      checkProof, htrace, Option.getD_some, seenJudgment_eq_true_iff]
    exact hmem

private theorem re_soundJudgment (A : FiniteAlphabet L) : REPred A.SoundJudgment := by
  have hr : Partrec (fun j => Nat.rfind fun n => Part.some (A.checkDerivationCode j n)) :=
    Partrec.rfind A.primrec_checkDerivationCode.to_comp.partrec
  refine hr.dom_re.of_eq fun j => ?_
  let test : ℕ →. Bool := fun n => Part.some (A.checkDerivationCode j n)
  change (Nat.rfind test).Dom ↔ A.SoundJudgment j
  refine (Nat.rfind_dom (p := test)).trans ?_
  rw [← A.exists_checkDerivationCode]
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨n, (Part.mem_some_iff.mp hn).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Part.mem_some_iff.mpr hn.symm, fun {_} _ => Part.some_dom _⟩

private theorem numericTermTokens_rename_empty (A : FiniteAlphabet L) {k : ℕ}
    (t : L.Term (Empty ⊕ Fin k)) :
    A.numericTermTokens (Cslib.Logic.FOL.renameTerm (Empty.elim : Empty → ℕ) t) =
      A.numericTermTokens t := by
  induction t with
  | var a =>
    rcases a with a | i
    · exact a.elim
    · rfl
  | @func m f ts ih =>
    simp only [Cslib.Logic.FOL.renameTerm] at ih
    simp only [Cslib.Logic.FOL.renameTerm, Term.relabel, A.numericTermTokens_func]
    congr 1
    exact congrArg (fun g : Fin m → List ℕ => (List.finRange m).flatMap g) (funext ih)

open Cslib.Logic.FOL in
private theorem boundedFormulaTokens_rename_empty (A : FiniteAlphabet L) {k : ℕ}
    (φ : L.BoundedFormula Empty k) :
    A.boundedFormulaTokens (rename (Empty.elim : Empty → ℕ) φ) = A.boundedFormulaTokens φ := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  have hterm {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
      A.scopedTermToken (renameTerm (Empty.elim : Empty → ℕ) t) = A.scopedTermToken t := by
    rw [scopedTermToken, scopedTermToken, A.numericTermTokens_rename_empty]
  induction φ with
  | falsum => rfl
  | equal s t =>
    simp only [rename_equal, boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons,
      List.map_nil, A.encode_scopedTermLetter, hterm]
  | @rel k m R ts =>
    simp only [rename_rel, boundedFormulaTokens, BoundedFormula.listEncode, List.map_append,
      List.map_cons, List.map_nil, List.map_map, Function.comp_def, A.encode_relationLetter,
      A.encode_numeralLetter, A.encode_scopedTermLetter, hterm]
  | imp φ ψ hφ hψ =>
    simp only [rename_imp, boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons,
      List.map_append, A.encode_numeralLetter]
    change _ :: (A.boundedFormulaTokens (rename Empty.elim φ) ++
      A.boundedFormulaTokens (rename Empty.elim ψ)) =
      _ :: (A.boundedFormulaTokens φ ++ A.boundedFormulaTokens ψ)
    rw [hφ, hψ]
  | all φ hφ =>
    simp only [rename_all, boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons,
      A.encode_numeralLetter]
    change _ :: A.boundedFormulaTokens (rename Empty.elim φ) = _ :: A.boundedFormulaTokens φ
    rw [hφ]

private theorem codeFormula_relabel_empty (A : FiniteAlphabet L) (φ : L.Sentence) :
    A.codeFormula (φ.relabel (Empty.elim : Empty → ℕ)) = A.codeSentence φ := by
  rw [Cslib.Logic.FOL.formula_relabel_eq_rename, codeFormula,
    A.boundedFormulaTokens_rename_empty, A.codeSentence_tokens]
  rfl

/-- Prefix the implication marker to the concatenated token lists of two sentence codes. -/
def implicationCode (A : FiniteAlphabet L) (l r : ℕ) : ℕ :=
  Encodable.encode (implicationToken A :: (numericTokens l ++ numericTokens r))

/-- On sentence codes the numeric implication operation encodes precisely syntactic implication. -/
theorem implicationCode_codeSentence (A : FiniteAlphabet L) (φ ψ : L.Sentence) :
    A.implicationCode (A.codeSentence φ) (A.codeSentence ψ) = A.codeSentence (φ.imp ψ) := by
  rw [codeSentence_tokens A φ, codeSentence_tokens A ψ, codeSentence_tokens A (φ.imp ψ)]
  simp only [implicationCode, numericTokens, Encodable.encodek, Option.getD_some]
  unfold implicationToken sentenceTokens
  let _ := functionEncoding A
  let _ := relationEncoding A
  change _ = Encodable.encode (((φ.imp ψ).listEncode).map Encodable.encode)
  simp only [BoundedFormula.listEncode, List.map_append, List.map_cons, List.cons_append,
    List.headD_cons]

/-- Forming implication from two fixed numeric syntax codes is computable. -/
theorem computable_implicationCode (A : FiniteAlphabet L) : Computable₂ A.implicationCode := by
  have ht : Computable numericTokens := Computable.decode.option_getD (Computable.const [])
  have hu : Computable (fun p : ℕ × ℕ => numericTokens p.1 ++ numericTokens p.2) :=
    Computable.list_append.comp (ht.comp Computable.fst) (ht.comp Computable.snd)
  exact Computable.encode.comp
    (Computable.list_cons.comp (Computable.const (implicationToken A)) hu)

/-- Form a negation by appending the falsity code as the consequent of an implication. -/
def negateCode (A : FiniteAlphabet L) (n : ℕ) : ℕ := A.implicationCode n (A.codeSentence ⊥)

/-- Negating the code of a sentence yields exactly the code of its negation. -/
theorem negateCode_codeSentence (A : FiniteAlphabet L) (φ : L.Sentence) :
    A.negateCode (A.codeSentence φ) = A.codeSentence φ.not :=
  A.implicationCode_codeSentence φ ⊥

/-- Forming a negation is computable on the fixed numeric syntax codes. -/
theorem computable_negateCode (A : FiniteAlphabet L) : Computable A.negateCode :=
  A.computable_implicationCode.comp Computable.id (Computable.const (A.codeSentence ⊥))

/-- The numeric operation of discharging a fixed list of premises. -/
def withPremiseCodes (A : FiniteAlphabet L) (ps : List L.Sentence) (n : ℕ) : ℕ :=
  ps.foldr (fun ψ k => A.implicationCode (A.codeSentence ψ) k) n

/-- The numeric transformation discharges exactly the indicated sentence premises. -/
theorem withPremiseCodes_codeSentence (A : FiniteAlphabet L) (ps : List L.Sentence)
    (φ : L.Sentence) :
    A.withPremiseCodes ps (A.codeSentence φ) = A.codeSentence (withPremises ps φ) := by
  induction ps with
  | nil => rfl
  | cons ψ ps ih =>
    change A.implicationCode (A.codeSentence ψ) (A.withPremiseCodes ps (A.codeSentence φ)) = _
    rw [ih, A.implicationCode_codeSentence]
    rfl

/-- Discharging a fixed finite list uses a computable operation on numeric sentence codes. -/
theorem computable_withPremiseCodes (A : FiniteAlphabet L) (ps : List L.Sentence) :
    Computable (A.withPremiseCodes ps) := by
  induction ps with
  | nil => exact Computable.id
  | cons ψ ps ih =>
    exact A.computable_implicationCode.comp (Computable.const (A.codeSentence ψ)) ih

end FiniteAlphabet

section Computability

variable {alphabet : FiniteAlphabet L}

/-- A multi-stack machine decides the consequences of `T` if it classifies every input in the
fixed sentence numbering correctly. Its answer on inputs that do not encode a sentence is not
specified. The finite alphabet convention is the one in Tyrrell's definitions. -/
@[expose] def DecidableConsequences (T : L.Theory) (alphabet : FiniteAlphabet L) : Prop :=
  ∃ accepts : ℕ → Prop, TM2Decidable accepts ∧
    ∀ φ : L.Sentence, accepts (alphabet.codeSentence φ) ↔ φ ∈ T.consequences

/-- The set of numeric codes of the semantic consequences of `T`. -/
@[expose] def consequenceCodes (T : L.Theory) (alphabet : FiniteAlphabet L) : Set ℕ :=
  alphabet.codeSentence '' T.consequences

/-- A sentence code belongs to the consequence language exactly for a consequence of `T`. -/
theorem codeSentence_mem_consequenceCodes (φ : L.Sentence) :
    alphabet.codeSentence φ ∈ T.consequenceCodes alphabet ↔ φ ∈ T.consequences := by
  constructor
  · rintro ⟨ψ, hψ, heq⟩
    exact alphabet.codeSentence_injective heq ▸ hψ
  · intro hφ
    exact ⟨φ, hφ, rfl⟩

open Cslib.Logic.FOL in
private theorem validity_iff_derivable (A : FiniteAlphabet L) (φ : L.Sentence) :
    (∅ : L.Theory) ⊨ᵇ φ ↔ Derivable [] (φ.relabel (Empty.elim : Empty → ℕ)) := by
  classical
  let _ : Countable L.Symbols := Function.Injective.countable A.index.injective
  constructor
  · intro h
    have hrel : (∅ : L.Theory) ⊨ᵇ (φ.relabel (Empty.elim : Empty → ℕ)) := by
      intro M assign bound
      have he : bound = default := Subsingleton.elim _ _
      subst he
      change (φ.relabel Empty.elim).Realize assign
      rw [Formula.realize_relabel, Subsingleton.elim (assign ∘ Empty.elim) default]
      exact h.realize_sentence M
    obtain ⟨Γ, hΓ, hd⟩ := provable_of_models hrel
    cases Γ with
    | nil => exact hd
    | cons ψ rest =>
      obtain ⟨_, hσ, _⟩ := hΓ ψ (List.mem_cons_self ..)
      exact (Set.notMem_empty _ hσ).elim
  · intro hd
    apply models_sentence_iff.mpr
    intro M
    let assign : ℕ → M := fun _ => Classical.choice (inferInstance : Nonempty M)
    have hr := hd.sound assign (by simp)
    rw [Formula.realize_relabel, Subsingleton.elim (assign ∘ Empty.elim) default] at hr
    exact hr

/-- The canonical codes of the logically valid sentences of a finite language are recursively
 enumerable. The recognizer rejects malformed codes and searches finite certificates in
 the first-order natural-deduction calculus. -/
theorem re_logicalValidityCodes (alphabet : FiniteAlphabet L) :
    REPred (· ∈ (∅ : L.Theory).consequenceCodes alphabet) := by
  classical
  have hp : REPred (fun n : ℕ => alphabet.SoundJudgment ([], n)) :=
    alphabet.re_soundJudgment.comp (Computable.pair (Computable.const []) Computable.id)
  have hsyntax := alphabet.computablePred_range_codeSentence
  unfold REPred at hp ⊢
  refine (Partrec.cond hsyntax.decide hp Partrec.none).of_eq fun n => ?_
  by_cases hn : n ∈ Set.range alphabet.codeSentence
  · obtain ⟨φ, rfl⟩ := hn
    have hk : alphabet.codeSentence φ ∈ Set.range alphabet.codeSentence := ⟨φ, rfl⟩
    simp only [hk, decide_true, Bool.cond_true]
    apply Part.ext
    intro x
    simp only [Part.mem_assert_iff, exists_prop, codeSentence_mem_consequenceCodes]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨Γ, ψ, hcode, hd⟩
      have h' : alphabet.codeJudgment Γ ψ =
          alphabet.codeJudgment [] (φ.relabel (Empty.elim : Empty → ℕ)) := by
        simpa only [FiniteAlphabet.codeJudgment, List.map_nil, alphabet.codeFormula_relabel_empty]
          using hcode
      obtain ⟨rfl, rfl⟩ := alphabet.codeJudgment_inj h'
      exact (validity_iff_derivable alphabet φ).mpr hd
    · intro h
      refine ⟨[], φ.relabel (Empty.elim : Empty → ℕ), ?_,
        (validity_iff_derivable alphabet φ).mp h⟩
      simp only [FiniteAlphabet.codeJudgment, List.map_nil, alphabet.codeFormula_relabel_empty]
  · have hk : n ∉ (∅ : L.Theory).consequenceCodes alphabet :=
      fun ⟨φ, _, h⟩ => hn ⟨φ, h⟩
    apply Part.ext
    intro x
    simp [hn, hk, Part.mem_assert_iff]

/-- The canonical codes of consequences of a finite list of axioms are recursively enumerable.
The recognizer rejects malformed inputs, then tests validity of the nested implication. -/
theorem re_consequenceCodes_of_list (alphabet : FiniteAlphabet L) (ps : List L.Sentence) :
    REPred (· ∈ consequenceCodes ({ψ | ψ ∈ ps} : L.Theory) alphabet) := by
  classical
  have hre := re_logicalValidityCodes alphabet
  have hsyntax := alphabet.computablePred_range_codeSentence
  unfold REPred at hre ⊢
  refine (Partrec.cond hsyntax.decide (hre.comp (alphabet.computable_withPremiseCodes ps))
    Partrec.none).of_eq fun n => ?_
  by_cases hv : n ∈ Set.range alphabet.codeSentence
  · obtain ⟨φ, rfl⟩ := hv
    have hv' : alphabet.codeSentence φ ∈ Set.range alphabet.codeSentence := ⟨φ, rfl⟩
    simp only [hv', decide_true, Bool.cond_true]
    apply Part.ext
    intro x
    simp only [Part.mem_assert_iff, exists_prop, alphabet.withPremiseCodes_codeSentence,
      codeSentence_mem_consequenceCodes]
    exact and_congr (models_premises_iff ps φ).symm Iff.rfl
  · have hn : n ∉ consequenceCodes ({ψ | ψ ∈ ps} : L.Theory) alphabet :=
      fun ⟨ψ, _, hψ⟩ => hv ⟨ψ, hψ⟩
    apply Part.ext
    intro x
    simp [hv, hn, Part.mem_assert_iff]

/-- For a complete theory, recognizability of its consequence codes suffices for decidability.
On a sentence code, the recognizer for nonconsequences recognizes the negated sentence instead.
On a malformed input it accepts. -/
theorem IsComplete.decidableConsequences_of_re (hT : T.IsComplete)
    (hre : REPred (· ∈ T.consequenceCodes alphabet)) : T.DecidableConsequences alphabet := by
  classical
  have hsyntax := alphabet.computablePred_range_codeSentence
  have hnegative : REPred (· ∉ T.consequenceCodes alphabet) := by
    unfold REPred at hre ⊢
    refine (Partrec.cond hsyntax.decide (hre.comp alphabet.computable_negateCode)
      (Decidable.Partrec.const' (Part.some ()))).of_eq fun n => ?_
    by_cases hv : n ∈ Set.range alphabet.codeSentence
    · obtain ⟨φ, rfl⟩ := hv
      have hv' : alphabet.codeSentence φ ∈ Set.range alphabet.codeSentence := ⟨φ, rfl⟩
      simp only [hv', decide_true, Bool.cond_true]
      apply Part.ext
      intro x
      simp only [Part.mem_assert_iff, exists_prop, alphabet.negateCode_codeSentence,
        codeSentence_mem_consequenceCodes]
      exact and_congr (hT.models_not_iff φ) Iff.rfl
    · have hn : n ∉ T.consequenceCodes alphabet := fun ⟨φ, _, hφ⟩ => hv ⟨φ, hφ⟩
      apply Part.ext
      intro x
      simp [hv, hn, Part.mem_assert_iff]
  have hc := ComputablePred.computable_iff_re_compl_re'.mpr ⟨hre, hnegative⟩
  exact ⟨(· ∈ T.consequenceCodes alphabet), tm2Decidable_iff_computablePred.mpr hc,
    codeSentence_mem_consequenceCodes⟩

/-- Equivalent presentations of a theory have the same decidability of consequences. -/
theorem decidableConsequences_congr (h : T.consequences = U.consequences) :
    T.DecidableConsequences alphabet ↔ U.DecidableConsequences alphabet := by
  unfold DecidableConsequences
  rw [h]

/-- Finite undecidability in the sense of Tyrrell: every finitely axiomatizable subtheory has
undecidable semantic consequences in the same finite language, with the same sentence codes. -/
@[expose] def FinitelyUndecidable (T : L.Theory) (alphabet : FiniteAlphabet L) : Prop :=
  ∀ U : L.Theory, U ⊆ T → U.IsFinitelyAxiomatizable → ¬ U.DecidableConsequences alphabet

/-- Finite undecidability can be tested on just the finite subsets of the original axiom set. -/
theorem finitelyUndecidable_iff_finset : T.FinitelyUndecidable alphabet ↔
    ∀ A : Finset L.Sentence, (A : L.Theory) ⊆ T →
      ¬ DecidableConsequences (A : L.Theory) alphabet := by
  constructor
  · intro h A hA
    exact h (A : L.Theory) hA (isFinitelyAxiomatizable_coe_finset A)
  · intro h U hUT hU hu
    obtain ⟨A, hA, hc⟩ := hU.exists_finset_subset
    exact h A (hA.trans hUT) ((decidableConsequences_congr hc).mpr hu)

/-- Passing to a subtheory preserves finite undecidability. -/
theorem FinitelyUndecidable.of_subset (h : T.FinitelyUndecidable alphabet) (hUT : U ⊆ T) :
    U.FinitelyUndecidable alphabet := fun A hAU hA => h A (hAU.trans hUT) hA

/-- A finitely undecidable theory with decidable consequences is not finitely axiomatizable. -/
theorem FinitelyUndecidable.not_isFinitelyAxiomatizable (h : T.FinitelyUndecidable alphabet)
    (hd : T.DecidableConsequences alphabet) : ¬ T.IsFinitelyAxiomatizable :=
  fun hT => h T Set.Subset.rfl hT hd

/-- A complete finitely undecidable theory cannot have a finite axiomatization. A finite
axiomatization would give recursive enumerability of its consequences; completeness makes
nonconsequence recognizable as well, yielding a decision procedure by Post's theorem. -/
theorem FinitelyUndecidable.not_isFinitelyAxiomatizable_of_complete
    (h : T.FinitelyUndecidable alphabet) (hc : T.IsComplete) : ¬T.IsFinitelyAxiomatizable := by
  intro hfin
  obtain ⟨F, hF⟩ := hfin
  have hset : ({ψ | ψ ∈ F.toList} : L.Theory) = (F : L.Theory) := by
    ext φ
    exact Finset.mem_toList
  have hrec := re_consequenceCodes_of_list alphabet F.toList
  rw [hset] at hrec
  have hrecT : REPred (· ∈ T.consequenceCodes alphabet) := by
    simpa only [consequenceCodes, hF] using hrec
  exact h.not_isFinitelyAxiomatizable (hc.decidableConsequences_of_re hrecT) ⟨F, hF⟩

/-- With no models, a machine that always accepts decides the consequences on sentence codes. -/
theorem decidableConsequences_of_not_isSatisfiable (h : ¬ T.IsSatisfiable) :
    T.DecidableConsequences alphabet := by
  refine ⟨fun _ => True, tm2Decidable_iff_computablePred.mpr ?_, fun φ => ?_⟩
  · refine ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, ?_⟩
    funext n
    simp
  · refine ⟨fun _ => models_sentence_iff.mpr fun M => (h ⟨M⟩).elim, fun _ => trivial⟩

/-- Finite undecidability implies satisfiability: otherwise compactness gives an inconsistent
finite subtheory, whose consequences are decidable by always accepting. -/
theorem FinitelyUndecidable.isSatisfiable (h : T.FinitelyUndecidable alphabet) :
    T.IsSatisfiable := by
  by_contra hn
  have hf : ¬ T.IsFinitelySatisfiable := hn ∘ isSatisfiable_iff_isFinitelySatisfiable.mpr
  simp only [IsFinitelySatisfiable, not_forall] at hf
  obtain ⟨A, hA, hnA⟩ := hf
  exact finitelyUndecidable_iff_finset.mp h A hA (decidableConsequences_of_not_isSatisfiable hnA)

end Computability

end FirstOrder.Language.Theory

namespace FirstOrder.Language

universe u v w

/-- In Tyrrell's definition, a nonempty structure is finitely undecidable if its complete
theory in the given finite language is finitely undecidable in the fixed sentence numbering. -/
@[expose] def StructureFinitelyUndecidable (L : Language.{u, v})
    (alphabet : Theory.FiniteAlphabet L) (M : Type w) [L.Structure M] [Nonempty M] : Prop :=
  (L.completeTheory M).FinitelyUndecidable alphabet

end FirstOrder.Language
