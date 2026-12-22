/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF
public import CSLibExt.Computability.RandomAccess

/-!
# Locally samplable distributions on truth tables

This module defines the predicates of local samplability over the random-access machines of
`CSLibExt.Computability.RandomAccess` and proves the properties that the record
`LocalSamplingTheory` requires of them. A family of samplers is a `t`-local sampler when one
finite random-access machine evaluates every output bit from the binary-encoded pair `(N, i)`
within `t N` primitive steps, with random access to the seed, and a distribution family is
`t`-locally samplable when it is the image of the uniform seed distribution under such a sampler.

## Main definitions

* `LocalSamplingTheory`: the record of the two predicates and the properties they must have.
* `locallySamplableDistributions`: the two predicates, defined by the record's two
  characterizations.

## Implementation notes

* Each primitive step reads at most one seed address, and it depends on the seed only through
  the address it reads (`step_oracle_congr`). By induction on the fuel, this gives the read bound
  and the locality of the read transcript for every machine (`length_le_of_run_eq_some`,
  `run_oracle_congr`).
* The identity sampler is a two-stack machine whose input stack is also its address stack. It
  pops the self-delimiting block that encodes `N`, which leaves the binary encoding of `i` on
  that stack, reads the seed bit at address `i` and pushes it to the output stack. On input
  `(N, i)` it halts after `4 * N.size + 7` primitive steps, within the bound `7 * (N.size + 1)`
  (`exists_eval_identity`).
* `LocalSamplingTheory` and `locallySamplableDistributions` keep the names, statements and
  docstrings under which their pages are linked; the two predicate fields of the record carry no
  docstrings.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Computability.RandomAccess

variable {M : RandomAccessMachine}

theorem run_succ_of_code_eq_some {r : ℕ → Bool} {fuel : ℕ} {c : Configuration M}
    {s : M.tm.Stmt} (h : c.code = some s) :
    run M r (fuel + 1) c =
      (run M r fuel (step M r c).1).map fun p => (p.1, (step M r c).2.toList ++ p.2) := by
  rw [run.eq_def]
  simp only [h]

theorem run_succ_of_code_ne_none {r : ℕ → Bool} {fuel : ℕ} {c : Configuration M}
    (h : c.code ≠ none) :
    run M r (fuel + 1) c =
      (run M r fuel (step M r c).1).map fun p => (p.1, (step M r c).2.toList ++ p.2) := by
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp h
  exact run_succ_of_code_eq_some hs

theorem run_succ_of_step_eq {r : ℕ → Bool} {fuel : ℕ} {c c' : Configuration M}
    (hc : c.code ≠ none) (h : step M r c = (c', none)) :
    run M r (fuel + 1) c = run M r fuel c' := by
  rw [run_succ_of_code_ne_none hc, h]
  simp

theorem run_of_code_eq_none {r : ℕ → Bool} {fuel : ℕ} {c : Configuration M}
    (h : c.code = none) :
    run M r fuel c =
      match (c.stk M.tm.k₁).map M.outputAlphabet with
      | [b] => some (b, [])
      | _ => none := by
  rw [run.eq_def]
  simp only [h]
  rfl

theorem length_le_of_run_eq_some {r : ℕ → Bool} {fuel : ℕ} {c : Configuration M} {b : Bool}
    {qs : List ℕ} (h : run M r fuel c = some (b, qs)) : qs.length ≤ fuel := by
  induction fuel generalizing c b qs with
  | zero =>
    rcases hc : c.code with _ | s
    · rw [run_of_code_eq_none hc] at h
      split at h <;> simp_all
    · simp [run, hc] at h
  | succ fuel ih =>
    rcases hc : c.code with _ | s
    · rw [run_of_code_eq_none hc] at h
      split at h <;> simp_all
    · rw [run_succ_of_code_eq_some hc, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', qs'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have h3 := ih h1
      have h4 : (step M r c).2.toList.length ≤ 1 := by
        cases (step M r c).2 <;> simp
      simp only [List.length_append]
      omega

theorem step_oracle_congr {r r' : ℕ → Bool} {c : Configuration M}
    (h : ∀ j ∈ (step M r c).2, r j = r' j) : step M r' c = step M r c := by
  rcases hc : c.code with _ | s
  · simp [step, hc]
  · cases s with
    | goto f =>
      rcases hl : M.readLabel (f c.state) with _ | receive
      · simp [step, hc, hl]
      · have hj := h (Computability.decodeNat ((c.stk M.addressStack).map M.addressAlphabet))
          (by simp [step, hc, hl])
        simp [step, hc, hl, hj]
    | _ => simp [step, hc]

theorem run_oracle_congr {r r' : ℕ → Bool} {fuel : ℕ} {c : Configuration M} {b : Bool}
    {qs : List ℕ} (h : run M r fuel c = some (b, qs)) (hr : ∀ j ∈ qs, r j = r' j) :
    run M r' fuel c = some (b, qs) := by
  induction fuel generalizing c b qs with
  | zero =>
    rcases hc : c.code with _ | s
    · rw [run_of_code_eq_none hc] at h ⊢
      exact h
    · simp [run, hc] at h
  | succ fuel ih =>
    rcases hc : c.code with _ | s
    · rw [run_of_code_eq_none hc] at h ⊢
      exact h
    · rw [run_succ_of_code_eq_some hc, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', qs'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have hstep : step M r' c = step M r c :=
        step_oracle_congr fun j hj => hr j (by simp_all)
      rw [run_succ_of_code_eq_some hc, hstep, ih h1 fun j hj => hr j (by simp [hj])]
      rfl

theorem length_le_of_eval_eq_some {m : ℕ} {r : Fin m → Bool} {N i t : ℕ} {b : Bool}
    {qs : List ℕ} (h : eval M m r N i t = some (b, qs)) : qs.length ≤ t :=
  length_le_of_run_eq_some h

theorem eval_seed_congr {m : ℕ} {r r' : Fin m → Bool} {N i t : ℕ} {b : Bool} {qs : List ℕ}
    (h : eval M m r N i t = some (b, qs))
    (hr : ∀ j ∈ qs, seedOracle m r j = seedOracle m r' j) :
    eval M m r' N i t = some (b, qs) :=
  run_oracle_congr h hr

-- The identity sampler's program: label `0` pops one marker bit of the self-delimiting block;
-- after a `1` it pops and discards the payload bit and loops, and after the closing `0` it jumps
-- to label `1`. Label `1` is the read label, and label `2` pushes the state to the output stack
-- and halts.
private abbrev identityTM : Turing.FinTM2 where
  K := Fin 2
  kDecidableEq := inferInstanceAs (DecidableEq (Fin 2))
  Γ := fun _ => Bool
  k₀ := 0
  k₁ := 1
  Λ := Fin 3
  σ := Bool
  main := 0
  initialState := false
  m := fun l =>
    if l = 0 then
      .pop 0 (fun _ o => o.getD false)
        (.branch id (.pop 0 (fun s _ => s) (.goto fun _ => 0)) (.goto fun _ => 1))
    else if l = 2 then .push 1 id .halt
    else .halt
  Γk₀Fin := inferInstanceAs (Fintype Bool)

-- The input stack is also the address stack; label `1` reads the seed bit at the address it
-- holds into the state and continues at label `2`. Proofs only unfold the machine, so no code
-- is generated for it (`noncomputable`).
private noncomputable abbrev identityMachine : RandomAccessMachine where
  tm := identityTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  addressStack := 0
  addressAlphabet := Equiv.refl Bool
  readLabel := fun l => if l = 1 then some (fun _ b => (b, 2)) else none

private theorem run_identity_loop (r : ℕ → Bool) (s b : Bool) (rest : List Bool)
    (stk : (k : Fin 2) → List Bool) (h0 : stk 0 = true :: b :: rest) (fuel : ℕ) :
    run identityMachine r (fuel + 4) ⟨some (identityTM.m 0), s, stk⟩ =
      run identityMachine r fuel ⟨some (identityTM.m 0), true, Function.update stk 0 rest⟩ := by
  rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 from rfl]
  simp only [run_succ_of_code_ne_none, ne_eq, reduceCtorEq, not_false_eq_true, step,
    ↓reduceIte, h0, Option.toList_none, List.nil_append, List.head?_cons, Option.getD_some,
    List.tail_cons, Prod.mk.eta, Option.map_id', id, Function.update_self, Function.update_idem,
    Fin.reduceEq, Fin.isValue]

private theorem run_identity_close (r : ℕ → Bool) (s : Bool) (rest : List Bool)
    (stk : (k : Fin 2) → List Bool) (h0 : stk 0 = false :: rest) (fuel : ℕ) :
    run identityMachine r (fuel + 3) ⟨some (identityTM.m 0), s, stk⟩ =
      (run identityMachine r fuel
        ⟨some (.goto fun _ => 2), r (Computability.decodeNat rest), Function.update stk 0 rest⟩).map
        fun p => (p.1, Computability.decodeNat rest :: p.2) := by
  rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl]
  simp only [run_succ_of_code_ne_none, ne_eq, reduceCtorEq, not_false_eq_true, step,
    ↓reduceIte, h0, Option.toList_none, Option.toList_some, List.nil_append, List.head?_cons,
    Option.getD_some, List.tail_cons, Prod.mk.eta, Option.map_id', id, Function.update_self,
    Fin.isValue, Equiv.coe_refl, List.map_id_fun, List.singleton_append]

private theorem run_identity_output (r : ℕ → Bool) (b : Bool) (stk : (k : Fin 2) → List Bool)
    (h1 : stk 1 = []) (fuel : ℕ) :
    run identityMachine r (fuel + 3) ⟨some (.goto fun _ => 2), b, stk⟩ = some (b, []) := by
  rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl]
  simp only [run_succ_of_code_ne_none, run_of_code_eq_none, ne_eq, reduceCtorEq,
    not_false_eq_true, step, ↓reduceIte, h1, Option.toList_none, List.nil_append, Prod.mk.eta,
    Option.map_id', id, Function.update_self, Fin.reduceEq, Fin.isValue, Equiv.coe_refl,
    List.map_id_fun]

private theorem run_identity_skip (r : ℕ → Bool) (rest : List Bool) :
    ∀ (l : List Bool) (s : Bool) (stk : (k : Fin 2) → List Bool),
      stk 0 = MetaMathlibExt.BitstringEncoding.delimit l ++ rest → ∀ fuel : ℕ,
      run identityMachine r (fuel + (4 * l.length + 3)) ⟨some (identityTM.m 0), s, stk⟩ =
        (run identityMachine r fuel
          ⟨some (.goto fun _ => 2), r (Computability.decodeNat rest),
            Function.update stk 0 rest⟩).map
          fun p => (p.1, Computability.decodeNat rest :: p.2)
  | [], s, stk, h0, fuel =>
    run_identity_close r s rest stk (by simpa [MetaMathlibExt.BitstringEncoding.delimit] using h0)
      fuel
  | b :: l, s, stk, h0, fuel => by
    have h0' : stk 0 = true :: b :: (MetaMathlibExt.BitstringEncoding.delimit l ++ rest) := by
      simpa [MetaMathlibExt.BitstringEncoding.delimit] using h0
    rw [show fuel + (4 * (b :: l).length + 3) = fuel + (4 * l.length + 3) + 4 by
      simp only [List.length_cons]; omega, run_identity_loop r s b _ stk h0',
      run_identity_skip r rest l true _ (by simp) fuel, Function.update_idem]

private theorem eval_identity (N : ℕ) (r : Fin N → Bool) (i : Fin N) :
    eval identityMachine N r N i.val (7 * (N.size + 1)) = some (r i, [i.val]) := by
  set stk : (k : Fin 2) → List Bool := (Turing.initList identityMachine.tm
    ((MetaMathlibExt.BitstringEncoding.bitEncode (N, i.val)).map
      identityMachine.inputAlphabet.symm)).stk
  have h0 : stk 0 = MetaMathlibExt.BitstringEncoding.delimit (Computability.encodeNat N) ++
      Computability.encodeNat i.val := by
    change List.map (⇑(Equiv.refl Bool).symm)
      (MetaMathlibExt.BitstringEncoding.bitEncode (N, i.val)) = _
    rw [Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    rfl
  have h1 : stk 1 = [] := rfl
  have hfuel : 7 * (N.size + 1) =
      3 * N.size + 3 + (4 * (Computability.encodeNat N).length + 3) + 1 := by
    rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
    ring
  have hstep : step identityMachine (seedOracle N r)
      ⟨some (.goto fun _ => identityMachine.tm.main), identityMachine.tm.initialState, stk⟩ =
      (⟨some (identityTM.m 0), false, stk⟩, none) := rfl
  rw [eval, hfuel, run_succ_of_step_eq (by simp) hstep, run_identity_skip _ _ _ _ _ h0,
    run_identity_output _ _ _ (by rw [Function.update_of_ne (by decide)]; exact h1)]
  simp [seedOracle]

theorem exists_eval_identity : ∃ M : RandomAccessMachine, ∀ (N : ℕ) (r : Fin N → Bool) (i : Fin N),
    eval M N r N i.val (7 * (N.size + 1)) = some (r i, [i.val]) :=
  ⟨identityMachine, eval_identity⟩

end Cslib.Computability.RandomAccess

namespace Cslib.LocallySamplableDistributionsWanted

open Cslib.Computability.RandomAccess

/-- A record of the predicates `localSampler m t S` and `locallySamplable t D`, required to
satisfy these fields: `sampler_iff`, a family `S` is a local sampler exactly when one finite
random-access machine evaluates every output bit `S N r i` from the encoded pair `(N, i)` within
`t N` primitive steps with random access to the seed `r`; `distribution_iff`, a distribution family
is locally samplable exactly when it is the uniform-seed image of a local sampler; `read_bound`, a
successful evaluation within `t` steps reads at most `t` addresses; `read_locality`, a seed of the
same length agreeing at the read addresses gives the same bit and the same address transcript;
`uniform`, for some `C > 0` the identity sampler is a local sampler and the uniform distribution
is locally samplable within `C * (N.size + 1)` steps; and `keyed`, a keyed family with one such
`t N`-step evaluator is a local sampler and induces a locally samplable distribution under a
uniform key. These are requirements of the record, not proved results. -/
structure LocalSamplingTheory where
  localSampler : (m : ℕ → ℕ) → (ℕ → ℕ) →
    ((N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)) → Prop
  locallySamplable : (ℕ → ℕ) → ((N : ℕ) → PMF (Fin N → Bool)) → Prop
  sampler_iff : ∀ (m t : ℕ → ℕ)
    (S : (N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)),
    localSampler m t S ↔
      ∃ M : RandomAccessMachine, ∀ N : ℕ,
        ∀ (r : Fin (m N) → Bool) (i : Fin N), ∃ qs : List ℕ,
          eval M (m N) r N i.val (t N) = some (S N r i, qs)
  distribution_iff : ∀ (t : ℕ → ℕ) (D : (N : ℕ) → PMF (Fin N → Bool)),
    locallySamplable t D ↔
      ∃ (m : ℕ → ℕ) (S : (N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)),
        localSampler m t S ∧ ∀ N : ℕ,
          D N = (Cslib.Probability.PMF.uniformOfFintype (Fin (m N) → Bool)).map (S N)
  read_bound : ∀ (M : RandomAccessMachine) (m : ℕ) (r : Fin m → Bool)
    (N i t : ℕ) (b : Bool) (qs : List ℕ),
    eval M m r N i t = some (b, qs) → qs.length ≤ t
  read_locality : ∀ (M : RandomAccessMachine) (m : ℕ) (r r' : Fin m → Bool)
    (N i t : ℕ) (b : Bool) (qs : List ℕ),
    eval M m r N i t = some (b, qs) →
      (∀ j ∈ qs, seedOracle m r j = seedOracle m r' j) →
        eval M m r' N i t = some (b, qs)
  uniform : ∃ C : ℕ, 0 < C ∧
    localSampler (fun N => N) (fun N => C * (N.size + 1)) (fun _ r => r) ∧
      locallySamplable (fun N => C * (N.size + 1))
        (fun N => Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool))
  keyed : ∀ (m t : ℕ → ℕ)
    (F : (N : ℕ) → (Fin (m N) → Bool) → Fin N → Bool),
    (∃ M : RandomAccessMachine, ∀ N : ℕ,
      ∀ (k : Fin (m N) → Bool) (i : Fin N), ∃ qs : List ℕ,
        eval M (m N) k N i.val (t N) = some (F N k i, qs)) →
      localSampler m t F ∧ locallySamplable t
        (fun N => (Cslib.Probability.PMF.uniformOfFintype (Fin (m N) → Bool)).map (F N))

attribute [nolint docBlame] LocalSamplingTheory.localSampler LocalSamplingTheory.locallySamplable

/-- **Locally samplable distributions on truth tables.** Construct the local-sampling
predicates specified by `LocalSamplingTheory`: a sampler family outputs exactly `N` bits,
each evaluated from the encoded pair `(N, i)` in at most `t N` primitive steps with random
access to a uniform seed of arbitrary finite length `m N`. One finite machine evaluates
all output lengths, seeds and indices. The induced distribution is its pushforward of the
uniform seed distribution. Every execution reads at most `t N` seed coordinates, and its
output depends only on the coordinates in that execution's adaptive transcript.

The identity sampler induces the uniform distribution in `O(log N)` time, expressed by
the bound `C * (N.size + 1)` with one global constant `C`. A keyed Boolean
function family with one `t N`-time random-access evaluator shared across all lengths,
keys and indices induces a `t`-locally samplable distribution when its key is uniform;
this includes pseudorandom function families and does not require pseudorandomness for
the sampling conclusion.

Taking `N = 2^n` gives truth tables of `n`-variable Boolean functions. The time function
is unrestricted; typical bounds use the integer part of `N^δ`, for a real exponent `δ`,
or a smaller bound. Local work uses Mathlib's finite multi-stack instructions, counted
individually; a seed read from the binary address stack is one additional primitive.
Outside the finite seed, reads return zero. No one-way-function assumption is needed
for these definitions or examples.

Source: Rahul Ilango, Hanlin Ren and Rahul Santhanam, "Robustness of Average-Case
Meta-Complexity via Pseudorandomness", STOC 2022, doi:10.1145/3519935.3520051. -/
def locallySamplableDistributions : LocalSamplingTheory where
  localSampler m t S := ∃ M : RandomAccessMachine, ∀ N : ℕ,
    ∀ (r : Fin (m N) → Bool) (i : Fin N), ∃ qs : List ℕ,
      eval M (m N) r N i.val (t N) = some (S N r i, qs)
  locallySamplable t D :=
    ∃ (m : ℕ → ℕ) (S : (N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)),
      (∃ M : RandomAccessMachine, ∀ N : ℕ,
        ∀ (r : Fin (m N) → Bool) (i : Fin N), ∃ qs : List ℕ,
          eval M (m N) r N i.val (t N) = some (S N r i, qs)) ∧ ∀ N : ℕ,
        D N = (Cslib.Probability.PMF.uniformOfFintype (Fin (m N) → Bool)).map (S N)
  sampler_iff _ _ _ := Iff.rfl
  distribution_iff _ _ := Iff.rfl
  read_bound _ _ _ _ _ _ _ _ h := length_le_of_eval_eq_some h
  read_locality _ _ _ _ _ _ _ _ _ h hr := eval_seed_congr h hr
  uniform :=
    have ⟨M, hM⟩ := exists_eval_identity
    ⟨7, by norm_num, ⟨M, fun N r i => ⟨[i.val], hM N r i⟩⟩, fun N => N, fun _ r => r,
      ⟨M, fun N r i => ⟨[i.val], hM N r i⟩⟩, fun _ => (PMF.map_id _).symm⟩
  keyed m t F h := ⟨h, m, F, h, fun _ => rfl⟩

end Cslib.LocallySamplableDistributionsWanted
