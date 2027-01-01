/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.BPPSubsetEXP
import CSLibExt.Computability.Machines.Turing.MultiTape.CodeCompleteness

/-!
# Tests for `Cslib.Complexity.Classes.bpp_subset_exp`

We verify `bpp_subset_exp : BPP ⊆ EXP` with:
1. A positive nonzero test showing that the constant-`true` decision problem lies in `BPP`
   (via an explicit polynomial-time `FinTM2` verifier) and therefore in `EXP`, with nonzero
   witness `constTrue [true] = true`.
2. A genuine negative boundary test showing that dropping the `IsPolyTime R` hypothesis from
   `BPP` breaks the inclusion: `EXP` is countable (every `L ∈ EXP` is uniquely determined by a
   `MultiTapeTM k Bool (Fin n)`), whereas `DecisionProblem` is uncountable, so there exists
   `L ∉ EXP` satisfying the exact same polynomial-length $2/3$–$1/3$ counting condition with
   $p = 0$ and uncomputable verifier $R(x, r) = L(x)$.
-/

namespace Cslib.Complexity.Classes.Test

open _root_.Turing Cslib.Turing MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory

/-! ### Positive nonzero test -/

/-- The constant-`true` decision problem. -/
@[expose] public def constTrue : DecisionProblem := fun _ => true

/-- A 1-label `FinTM2` that empties stack `0`, pushes `true` onto stack `1`, and halts. -/
private def constTrueTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m _ :=
    .pop (0 : Fin 2) (fun _ opt => opt)
      (.branch (fun opt => opt.isSome)
        (.goto fun _ => ())
        (.push (1 : Fin 2) (fun _ => true) .halt))

private def constTrueStk (l : List Bool) : ∀ _ : Fin 2, List Bool :=
  fun k => if k = 0 then l else []

private lemma constTrueTM_eval (l : List Bool) (v : Option Bool) :
    Nat.iterate (Option.bind · (TM2.step constTrueTM.m)) (l.length + 1)
      (some ⟨some (), v, constTrueStk l⟩) =
      some (haltList constTrueTM [true]) := by
  induction l generalizing v with
  | nil =>
    change Option.bind (some ⟨some (), v, constTrueStk []⟩) (TM2.step constTrueTM.m) =
      some (haltList constTrueTM [true])
    simp only [Option.bind_some, TM2.step, constTrueTM, TM2.stepAux, constTrueStk, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false]
    congr 1
    unfold haltList
    congr 1
    funext k
    rcases k with ⟨k, hklt⟩
    interval_cases k <;> rfl
  | cons b t ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep : Option.bind (some ⟨some (), v, constTrueStk (b :: t)⟩)
        (TM2.step constTrueTM.m) =
        some ⟨some (), some b, constTrueStk t⟩ := by
      simp only [Option.bind_some, TM2.step, constTrueTM, TM2.stepAux, constTrueStk, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
      congr 2
      funext k
      have h' : k = (0 : Fin 2) ∨ k = (1 : Fin 2) := by
        rcases k with ⟨k, hklt⟩
        interval_cases k
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h' with rfl | rfl <;> rfl
    rw [hstep]
    exact ih (some b)

private noncomputable def constTrueVerifier :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode
      (fun _ : List Bool × List Bool => true) where
  tm := constTrueTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a := by
    let enc := (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode a
    refine ⟨⟨enc.length + 1, ?_⟩, ?_⟩
    · have hinit : initList constTrueTM (enc.map (Equiv.refl Bool).invFun) =
          ⟨some (), none, constTrueStk enc⟩ := by
        unfold initList
        congr 1
        funext k
        rcases k with ⟨k, hklt⟩
        interval_cases k
        · change (if h : (0 : Fin 2) = 0 then enc.map id else []) = enc
          simp
        · rfl
      have hev := constTrueTM_eval enc none
      rw [← hinit] at hev
      exact hev
    · simp only [enc, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, le_refl]

/-- Positive nonzero test: `constTrue ∈ BPP`, hence `constTrue ∈ EXP`, with `constTrue [true]`. -/
public theorem constTrue_mem_exp_and_nonzero :
    constTrue ∈ EXP ∧ constTrue [true] = true := by
  refine ⟨bpp_subset_exp ?_, rfl⟩
  refine ⟨0, fun _ => true, ⟨constTrueVerifier⟩, fun x => ?_⟩
  constructor
  · intro _
    have hset : {r : Fin ((0 : Polynomial ℕ).eval x.length) → Bool | true = true} = Set.univ := by
      ext r; simp
    rw [hset, Set.ncard_univ]
    simp
  · intro h
    simp [constTrue] at h

/-! ### Genuine negative boundary test: dropping `IsPolyTime R` breaks `BPP ⊆ EXP` -/

private lemma countable_exp : Set.Countable EXP := by
  have hex : ∀ x : EXP, ∃ (k : ℕ) (c : MultiTapeTM.Code k),
      MultiTapeTM.Decides c.toTM (langOf x.1) := by
    rintro ⟨L, D, hDT⟩
    obtain ⟨_, _, k, c, hdec, _, _⟩ := MultiTapeTM.mem_DTIME_iff_exists_code.mp hDT
    exact ⟨k, c, hdec⟩
  let f : EXP → Σ k : ℕ, MultiTapeTM.Code k := fun x =>
    ⟨(hex x).choose, (hex x).choose_spec.choose⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ hEq
    have h₁ : MultiTapeTM.Decides (f ⟨L₁, hL₁⟩).2.toTM (langOf L₁) :=
      (hex ⟨L₁, hL₁⟩).choose_spec.choose_spec
    have h₂ : MultiTapeTM.Decides (f ⟨L₂, hL₂⟩).2.toTM (langOf L₂) :=
      (hex ⟨L₂, hL₂⟩).choose_spec.choose_spec
    rw [hEq] at h₁
    apply Subtype.ext
    funext w
    dsimp only
    have huniq := MultiTapeTM.computes_unique (h₁ w) (h₂ w)
    have hind : MultiTapeTM.indicator (langOf L₁) w = MultiTapeTM.indicator (langOf L₂) w :=
      (List.cons.inj huniq).1
    by_cases hw₁ : L₁ w = true <;> by_cases hw₂ : L₂ w = true
    · rw [hw₁, hw₂]
    · simp only [Bool.not_eq_true] at hw₂
      have hm₁ : w ∈ langOf L₁ := by simp [langOf, hw₁]
      have hm₂ : w ∉ langOf L₂ := by simp [langOf, hw₂]
      simp [MultiTapeTM.indicator, hm₁, hm₂] at hind
    · simp only [Bool.not_eq_true] at hw₁
      have hm₁ : w ∉ langOf L₁ := by simp [langOf, hw₁]
      have hm₂ : w ∈ langOf L₂ := by simp [langOf, hw₂]
      simp [MultiTapeTM.indicator, hm₁, hm₂] at hind
    · simp only [Bool.not_eq_true] at hw₁ hw₂
      rw [hw₁, hw₂]
  have : Countable EXP := Function.Injective.countable hf_inj
  exact Set.to_countable EXP

/-- Genuine negative boundary test: dropping `IsPolyTime R` from `BPP` makes the inclusion in
`EXP` fail. There exists a language `L ∉ EXP` that still satisfies the exact polynomial-length
$2/3$–$1/3$ counting condition (with $p = 0$ and $R(x, r) = L(x)$). -/
public theorem exists_not_mem_exp_when_polytime_dropped :
    ∃ L : DecisionProblem,
      (∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
        ∀ x,
          (L x = true →
            3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≥
              2 * 2 ^ (p.eval x.length)) ∧
          (L x = false →
            3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≤
              2 ^ (p.eval x.length))) ∧
      L ∉ EXP := by
  have hex : ∃ L : DecisionProblem, L ∉ EXP := by
    by_contra hall
    push Not at hall
    have hcnt : Countable DecisionProblem := by
      have huniv : EXP = Set.univ := Set.eq_univ_of_forall hall
      have hcu : Set.Countable (Set.univ : Set DecisionProblem) := huniv ▸ countable_exp
      exact Set.countable_univ_iff.mp hcu
    have hsurj : Function.Surjective (fun (L : DecisionProblem) (n : ℕ) =>
        L (List.replicate n false)) := by
      intro g
      refine ⟨fun w => g w.length, ?_⟩
      funext n
      simp
    have hcntNat : Countable (ℕ → Bool) := hsurj.countable
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    let diag : ℕ → Bool := fun n => !(e n n)
    obtain ⟨k, hk⟩ := he diag
    have hcontra := congrFun hk k
    cases hek : e k k <;> simp [diag, hek] at hcontra
  obtain ⟨L, hL⟩ := hex
  refine ⟨L, ⟨0, fun p => L p.1, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩, hL⟩
  · have hset : {r : Fin ((0 : Polynomial ℕ).eval x.length) → Bool | L x = true} = Set.univ := by
      ext r; simp [hx]
    rw [hset, Set.ncard_univ]
    simp
  · have hset : {r : Fin ((0 : Polynomial ℕ).eval x.length) → Bool | L x = true} = ∅ := by
      ext r; simp [hx]
    rw [hset, Set.ncard_empty]
    simp

end Cslib.Complexity.Classes.Test
