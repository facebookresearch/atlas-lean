/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# On Zagier-Hoffman's conjectures in positive characteristic

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.NumberTheory.ZagierHoffmanPositiveChar` —
annals_zagier_hoffman_positive_char (manifest
`manifests/problems/annals_zagier_hoffman_positive_char.toml`, rev 1,
submitter Katerina Hristova, status active) — distributed under the
Apache License, Version 2.0. lean-eval ships no `NOTICE` file. Changes
made: converted each `@[eval_problem]` theorem into a Batteries
`theorem_wanted` (data/instance holes into `def_wanted`), replaced
`EvalTools.Markers` with `Batteries.Util.ProofWanted`, inlined any
`LeanEval` helper modules, placed the declarations in the
`MathlibExt.NumberTheory.ZagierHoffmanPositiveCharWanted` namespace,
and proved `theorem_A`. Mathematical statements are unchanged.
Source: T. N. Dac, `On Zagier-Hoffman's conjectures in positive
characteristic`, Annals of Math, 194 (1) 2021. Statement taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0,
e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2021-194-1-ZagierHoffmanPositiveChar.lean
-/

module

public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.NumberTheory.ZagierHoffmanPositiveCharTheoremB
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Brown's theorem in positive characteristic

For a finite field of size `q` and a positive weight `w`, `theorem_A` proves that the
multiple zeta values with indices at most `q` and final index strictly below `q` span
the space of all weight-`w` values over the rational function field. Counting these
restricted compositions gives the rank bound `d F w`.

We first truncate the sums by degree. Interpolation gives a recurrence for the sum of
reciprocals of monic polynomials of each degree. It lets us reduce the indices modulo
the polynomial `X - X ^ q`, up to a term that tends to zero. Nakayama's lemma then
gives a nonzero polynomial multiplier that we can cancel over the rational function field.

Source: T. N. Dac, *On Zagier-Hoffman's conjectures in positive characteristic*,
Annals of Mathematics 194 (2021), no. 1, 361-392, Theorem A (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ZagierHoffmanPositiveCharWanted

set_option autoImplicit false

namespace ZagierHoffmanPositiveChar

open NNReal Polynomial RatFunc

variable (F : Type*) [Field F] [Finite F] [DecidableEq (RatFunc F)]

/-- **Restricted multiple zeta values of given depth.** Let $F$ be a finite field with $q$
elements, $w$ a natural number and $r$ a positive integer. This is the set of multiple zeta
values $\zeta_A(s_1, \dots, s_r)$ over $F$ with positive integers $s_1, \dots, s_r$ such that
$s_1 + \dots + s_r = w$, $s_i \le q$ for $1 \le i \le r - 1$, and $s_r < q$. -/
noncomputable def 𝒯_aux (w : ℕ) (r : ℕ+) : Set (CompletionAtInfty F) :=
  let q := Nat.card F
  let 𝔖'_w := {𝔰 ∈ 𝔖_w w r | (∀ i : Fin r, i < (r - 1 : ℕ) → 𝔰 i ≤ q) ∧ 𝔰 ⟨r - 1, by simp⟩ < q}
  {ζ_A F s | s ∈ 𝔖'_w}

/-- **The set $\mathcal{T}_w$ of restricted multiple zeta values.** Let $q$ be the number of
elements of the finite field $F$. For $w \in \mathbb{N}$, $\mathcal{T}_w$ is the set of multiple
zeta values $\zeta_A(s_1, \dots, s_r)$, over all $r \ge 1$ and all positive integers
$s_1, \dots, s_r$ with $s_1 + \dots + s_r = w$, $s_i \le q$ for $1 \le i \le r - 1$,
and $s_r < q$. -/
noncomputable def 𝒯 (w : ℕ) : Set (CompletionAtInfty F) := ⋃ r : ℕ+, 𝒯_aux F w r

/-- **Dimension sequence for multiple zeta values.** Let $F$ be a finite field with $q$ elements.
The sequence $d(w)$, for natural numbers $w$, is defined by $d(0) = 1$, $d(w) = 2^{w-1}$ for
$1 \le w \le q - 1$, $d(q) = 2^{q-1} - 1$, and
$d(w) = d(w - 1) + d(w - 2) + \dots + d(w - q)$ for $w > q$.

This is the sequence of Conjecture 1.5 and Theorems A and D of T. N. Dac, On Zagier-Hoffman's
conjectures in positive characteristic. -/
noncomputable def d (w : ℕ) : ℕ :=
  let q := Nat.card F
  if w = 0 then 1
  else if w ≤ q - 1 then 2 ^ (w - 1)
  else if w = q then 2 ^ (w - 1) - 1
  else ∑ i ∈ Finset.range q, d (w - (i + 1))

private def weight (l : List ℕ+) := (l.map PNat.val).sum

private def short (q : ℕ) : List ℕ+ → Prop
  | [] => True
  | a :: l => a.val ≤ q ∧ (l = [] → a.val < q) ∧ short q l

private lemma weight_cons (a : ℕ+) (l : List ℕ+) :
    weight (a :: l) = a.val + weight l := by simp [weight]

private lemma weight_pos (l : List ℕ+) : 0 < weight l ↔ l ≠ [] := by
  cases l with
  | nil => simp [weight]
  | cons a l => rw [weight_cons]; simp [a.pos]

private lemma weight_ofFn {r : ℕ} (s : Fin r → ℕ+) :
    weight (List.ofFn s) = ∑ i, (s i).val := by
  simp [weight, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private lemma short_of_lt {q : ℕ} {l : List ℕ+} (h : weight l < q) : short q l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [weight_cons] at h
    exact ⟨by omega, fun _ => by omega, ih (by omega)⟩

-- At weight n + 1 the singleton is allowed precisely when n + 1 < q.
private def choices (q n : ℕ) := if n + 1 < q then n + 1 else min q n

private def words (q : ℕ) : ℕ → Finset (List ℕ+)
  | 0 => {[]}
  | n + 1 => (Finset.range (choices q n)).biUnion fun i =>
      (words q (n - i)).image (List.cons ⟨i + 1, by omega⟩)

private lemma mem_words {q : ℕ} {l : List ℕ+} (h : short q l) :
    l ∈ words q (weight l) := by
  induction l with
  | nil => simp [weight, words]
  | cons a l ih =>
    obtain ⟨ha, he, hl⟩ := h
    let i := a.val - 1
    have hi : a.val = i + 1 := by have := a.pos; unfold i; omega
    rw [weight_cons, hi, Nat.succ_add, words]
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr ?_, ?_⟩
    · unfold choices
      by_cases e : l = []
      · have := he e
        have : weight l = 0 := by simp [e, weight]
        split <;> omega
      · have := (weight_pos l).mpr e
        split <;> omega
    · refine Finset.mem_image.mpr ⟨l, by simpa using ih hl, ?_⟩
      congr 1
      exact Subtype.ext hi.symm

omit [Field F] [Finite F] [DecidableEq (RatFunc F)] in
private lemma d_zero : d F 0 = 1 := by rw [d]; simp

omit [Field F] [Finite F] [DecidableEq (RatFunc F)] in
private lemma d_sum {n : ℕ} (h : n < Nat.card F) :
    ∑ i ∈ Finset.range (n + 1), d F i = 2 ^ n := by
  induction n with
  | zero => simp [d_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega), d.eq_1 F (n + 1), pow_succ]
    simp [show n + 1 ≤ Nat.card F - 1 by omega, mul_two]

omit [Field F] [Finite F] [DecidableEq (RatFunc F)] in
private lemma d_succ (n : ℕ) :
    d F (n + 1) = ∑ i ∈ Finset.range (choices (Nat.card F) n), d F (n - i) := by
  unfold choices
  split
  · rw [show (∑ i ∈ Finset.range (n + 1), d F (n - i)) =
        2 ^ n from (Finset.sum_range_reflect (d F) (n + 1)).trans (d_sum F (by omega))]
    rw [d]
    simp [show n + 1 ≤ Nat.card F - 1 by omega]
  · rw [d.eq_1 F (n + 1)]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      ite_eq_right (show ¬n + 1 ≤ Nat.card F - 1 by omega)]
    split
    · rw [min_eq_right (by omega)]
      have hs : ∑ i ∈ Finset.range (n + 1), d F (n - i) = 2 ^ n :=
        (Finset.sum_range_reflect (d F) (n + 1)).trans (d_sum F (by omega))
      rw [Finset.sum_range_succ, Nat.sub_self, d_zero F] at hs
      omega
    · rw [min_eq_left (by omega)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_sub_add_right]

omit [Field F] [Finite F] [DecidableEq (RatFunc F)] in
private lemma card_words (w : ℕ) : (words (Nat.card F) w).card ≤ d F w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    cases w with
    | zero => simp [words, d_zero]
    | succ n =>
      rw [words, d_succ]
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ =>
        Finset.card_image_le.trans (ih _ (by omega)))

private lemma short_ofFn {q r : ℕ} (s : Fin r → ℕ+) :
    short q (List.ofFn s) ↔ ∀ i, (s i).val ≤ q ∧ (i.val + 1 = r → (s i).val < q) := by
  induction r with
  | zero => simp [short]
  | succ r ih =>
    rw [List.ofFn_succ, short, ih, Fin.forall_fin_succ]
    simp [and_assoc]

private noncomputable def value (l : List ℕ+) := ζ_A F l.get

omit [Finite F] in
private lemma value_ofFn {r : ℕ} (s : Fin r → ℕ+) : value F (List.ofFn s) = ζ_A F s := by
  have aux (l : List ℕ+) (e : l.length = r)
      (h : ∀ i, l.get i = s (Fin.cast e i)) : value F l = ζ_A F s := by
    subst r
    unfold value
    rw [show l.get = s from funext h]
  exact aux _ (List.length_ofFn) (List.get_ofFn s)

omit [Finite F] in
private lemma restricted_rank (w : ℕ) :
    Module.rank (RatFunc F) (Submodule.span (RatFunc F) (𝒯 F w)) ≤ d F w := by
  classical
  let L := words (Nat.card F) w
  have sub : 𝒯 F w ⊆ (↑(L.image (value F)) : Set _) := by
    intro z hz
    obtain ⟨r, s, ⟨hw, hi, hl⟩, rfl⟩ := Set.mem_iUnion.mp hz
    have hs : short (Nat.card F) (List.ofFn s) := by
      apply (short_ofFn s).mpr
      intro i
      by_cases h : i.val < r.val - 1
      · exact ⟨hi i h, by omega⟩
      · have e : i = ⟨r.val - 1, by simp⟩ := Fin.ext (by simp; omega)
        subst i
        exact ⟨hl.le, fun _ => hl⟩
    have hm := mem_words hs
    rw [weight_ofFn, show ∑ i, (s i).val = w from hw] at hm
    exact Finset.mem_image.mpr ⟨_, hm, value_ofFn F s⟩
  refine (rank_span_le _).trans ((Cardinal.mk_le_mk_of_subset sub).trans ?_)
  change Cardinal.mk ↥(L.image (value F)) ≤ _
  rw [Cardinal.mk_coe_finset]
  exact Nat.cast_le.mpr (Finset.card_image_le.trans (card_words F w))

omit [Finite F] in
private lemma restricted_le (w : ℕ) :
    Submodule.span (RatFunc F) (𝒯 F w) ≤ 𝒵 F w := by
  apply Submodule.span_mono
  intro z hz
  obtain ⟨r, s, ⟨hw, _⟩, rfl⟩ := Set.mem_iUnion.mp hz
  exact Set.mem_iUnion.mpr ⟨r.val, s, hw, rfl⟩

omit [Finite F] in
private lemma mem_restricted {w : ℕ+} {r : ℕ} (s : Fin r → ℕ+) (hw : s ∈ 𝔖_w w r)
    (hs : short (Nat.card F) (List.ofFn s)) : ζ_A F s ∈ 𝒯 F w := by
  have hp : 0 < r := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    have : (0 : ℕ) = w.val := by simpa [𝔖_w] using hw
    exact w.ne_zero this.symm
  have h := (short_ofFn s).mp hs
  refine Set.mem_iUnion.mpr ⟨⟨r, hp⟩, s, ⟨hw, fun i _ => (h i).1, ?_⟩, rfl⟩
  exact (h ⟨r - 1, by omega⟩).2 (by simp; omega)

omit [Finite F] in
private lemma of_spanning (w : ℕ+)
    (h : ∀ {r : ℕ} (s : Fin r → ℕ+), s ∈ 𝔖_w w r →
      ζ_A F s ∈ Submodule.span (RatFunc F) (𝒯 F w)) :
    𝒵 F w = Submodule.span (RatFunc F) (𝒯 F w) ∧
    Module.rank (RatFunc F) (𝒵 F w) ≤ d F w := by
  have e : 𝒵 F w = Submodule.span (RatFunc F) (𝒯 F w) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (restricted_le F w)
    intro z hz
    obtain ⟨r, s, hs, rfl⟩ := Set.mem_iUnion.mp hz
    exact h s hs
  exact ⟨e, e.symm ▸ restricted_rank F w⟩

noncomputable section

open Filter Topology

private def shell (n : ℕ) : Finset F[X] :=
  Set.Finite.toFinset (s := {p : F[X] | p.Monic ∧ p.natDegree = n})
    (Finite.of_equiv (Fin n → F)
      ((degreeLTEquiv F n).toEquiv.symm.trans (monicEquivDegreeLT n).symm))

omit [DecidableEq (RatFunc F)] in
private lemma mem_shell {n : ℕ} {p : F[X]} :
    p ∈ shell F n ↔ p.Monic ∧ p.natDegree = n := Set.Finite.mem_toFinset _

-- Restrict all degrees to be below the cutoff, so that the cutoffs exhaust all tuples.
private def cut (r n : ℕ) : Finset (monicStrictAntiNatDegree F r) :=
  Set.Finite.toFinset (s := {a : monicStrictAntiNatDegree F r |
    ∀ i, (a.val i).natDegree < n}) (by
      classical
      let S := (Finset.range n).biUnion (shell F)
      let f (a : {a : monicStrictAntiNatDegree F r // ∀ i, (a.val i).natDegree < n}) :
          Fin r → ↥S := fun i => ⟨a.val.val i, Finset.mem_biUnion.mpr
          ⟨_, Finset.mem_range.mpr (a.property i), (mem_shell F).mpr ⟨a.val.property.2 i, rfl⟩⟩⟩
      exact Finite.of_injective f fun a b h =>
        Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))))

omit [DecidableEq (RatFunc F)] in
private lemma mem_cut {r n : ℕ} {a : monicStrictAntiNatDegree F r} :
    a ∈ cut F r n ↔ ∀ i, (a.val i).natDegree < n := Set.Finite.mem_toFinset _

private def frac (p : F[X]) := (algebraMap F[X] (RatFunc F) p)⁻¹

private def term {r : ℕ} (s : Fin r → ℕ+) (a : monicStrictAntiNatDegree F r) :=
  ∏ i, frac F (a.val i) ^ (s i).val

private def powerSum (s n : ℕ) := ∑ p ∈ shell F n, frac F p ^ s

private def trunc : List ℕ+ → ℕ → RatFunc F
  | [], _ => 1
  | a :: l, n => ∑ i ∈ Finset.range n, powerSum F a.val i * trunc l i

private def dropHead {r : ℕ} (a : monicStrictAntiNatDegree F (r + 1)) :
    monicStrictAntiNatDegree F r :=
  ⟨fun i => a.val i.succ, fun _ _ h => a.property.1 (Fin.succ_lt_succ_iff.mpr h),
    fun i => a.property.2 i.succ⟩

omit [DecidableEq (RatFunc F)] in
private lemma trunc_eq {r : ℕ} (s : Fin r → ℕ+) (n : ℕ) :
    trunc F (List.ofFn s) n = ∑ a ∈ cut F r n, term F s a := by
  classical
  induction r generalizing n with
  | zero =>
    let a : monicStrictAntiNatDegree F 0 :=
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have h : cut F 0 n = {a} := by
      ext b
      rw [mem_cut, Finset.mem_singleton]
      exact ⟨fun _ => Subtype.ext (funext fun i => Fin.elim0 i), fun _ i => Fin.elim0 i⟩
    simp [h, term, trunc]
  | succ r ih =>
    rw [List.ofFn_succ, trunc]
    simp_rw [ih, powerSum, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.sum_sigma']
    symm
    apply Finset.sum_bij (fun a _ => ⟨(a.val 0).natDegree, a.val 0, dropHead F a⟩)
    · intro a ha
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ((mem_cut F).mp ha 0),
        Finset.mem_product.mpr ⟨(mem_shell F).mpr ⟨a.property.2 0, rfl⟩,
        (mem_cut F).mpr fun i => a.property.1 (Fin.succ_pos i)⟩⟩
    · intro a _ b _ h
      have e := congrArg (fun z : Σ _ : ℕ, F[X] × monicStrictAntiNatDegree F r => z.2) h
      apply Subtype.ext
      funext i
      cases i using Fin.cases with
      | zero => exact congrArg Prod.fst e
      | succ j => exact congrArg (fun z => z.2.val j) e
    · rintro ⟨i, p, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_shell,
        mem_cut] at h
      obtain ⟨hi, ⟨hp, rfl⟩, ha⟩ := h
      let b : monicStrictAntiNatDegree F (r + 1) := ⟨Fin.cons p a.val, by
        constructor
        · intro j k hj
          cases j using Fin.cases <;> cases k using Fin.cases <;>
            simp only [Fin.not_lt_zero, Fin.succ_lt_succ_iff, Function.comp_apply,
              Fin.cons_succ, Fin.cons_zero] at hj ⊢
          · exact ha _
          · exact a.property.1 hj
        · exact Fin.forall_fin_succ.mpr ⟨by simpa, fun i => by simp [a.property.2]⟩⟩
      refine ⟨b, (mem_cut F).mpr (Fin.forall_fin_succ.mpr ⟨hi, fun j => ?_⟩), ?_⟩
      · simpa [b] using (ha j).trans hi
      · simp [b, dropHead]
    · intro a _
      simp [term, Fin.prod_univ_succ, dropHead]

attribute [local instance] RatFunc.inftyValued

local notation "ι∞" => algebraMap (RatFunc F) (CompletionAtInfty F)

omit [Finite F] in
private lemma val_frac {p : F[X]} (hp : p ≠ 0) :
    Valued.v (frac F p) = WithZero.exp (-(p.natDegree : ℤ)) := by
  rw [frac, map_inv₀, WithZero.exp_neg, ← inftyValuation.polynomial F hp]
  rfl

omit [Finite F] in
private lemma val_term {r : ℕ} (s : Fin r → ℕ+) (a : monicStrictAntiNatDegree F r) :
    Valued.v (ι∞ (term F s a)) =
      WithZero.exp (-((∑ i, (s i).val * (a.val i).natDegree : ℕ) : ℤ)) := by
  let p := fun i => a.val i ^ (s i).val
  have hm : ∀ i ∈ Finset.univ, (p i).Monic := fun i _ => (a.property.2 i).pow _
  have he : term F s a = frac F (∏ i, p i) := by
    simp [term, frac, p, map_prod, map_pow, inv_pow, Finset.prod_inv_distrib]
  rw [he, show Valued.v (ι∞ (frac F (∏ i, p i))) = Valued.v (frac F (∏ i, p i)) from
    Valued.extensionValuation_apply_coe _, val_frac F (monic_prod_of_monic _ _ hm).ne_zero,
    natDegree_prod_of_monic _ _ hm]
  simp [p, natDegree_pow]

private lemma sum_terms {r : ℕ} (s : Fin r → ℕ+) :
    HasSum (fun a => ι∞ (term F s a)) (ζ_A F s) := by
  let instLocalAuto1 : CompleteSpace (CompletionAtInfty F) :=
    inferInstanceAs (CompleteSpace (UniformSpace.Completion (RatFunc F)))
  have hs : Summable (fun a => ι∞ (term F s a)) := by
    apply summable_iff_vanishing.mpr
    intro e he
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp he
    let g := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
    have hg : g ≠ 0 := (isUnit_iff_ne_zero.mp (γ.isUnit.map _))
    refine ⟨cut F r (1 + (-g.log).toNat), fun t ht => hγ ?_⟩
    apply (Valued.v.restrict_lt_iff_lt_embedding).mpr
    apply Valued.v.map_sum_lt hg
    intro a ha
    have hn : ¬∀ i, (a.val i).natDegree < 1 + (-g.log).toNat :=
      fun h => Finset.disjoint_left.mp ht ha ((mem_cut F).mpr h)
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hl := (Nat.le_mul_of_pos_left (a.val i).natDegree (s i).pos).trans
      (Finset.single_le_sum (f := fun j => (s j).val * (a.val j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [val_term, ← WithZero.exp_log hg, WithZero.exp_lt_exp]
    omega
  have h : ζ_A F s = ∑' a, ι∞ (term F s a) := by
    unfold ζ_A
    apply tsum_congr
    intro a
    simp only [term, frac, map_prod, map_pow, map_inv₀, inv_pow, Finset.prod_inv_distrib]
    rfl
  rw [h]
  exact hs.hasSum

private lemma tendsto_trunc {r : ℕ} (s : Fin r → ℕ+) :
    Tendsto (fun n => ι∞ (trunc F (List.ofFn s) n)) atTop (𝓝 (ζ_A F s)) := by
  have hc : Tendsto (cut F r) atTop atTop := by
    refine tendsto_atTop.mpr fun t => ?_
    change ∀ᶠ n in atTop, ∀ a ∈ t, a ∈ cut F r n
    refine (Finset.eventually_all t).mpr fun a _ => ?_
    simp only [mem_cut, eventually_all]
    exact fun i => eventually_gt_atTop _
  simp_rw [trunc_eq, map_sum]
  exact (sum_terms F s).comp hc

section PowerSums

omit [DecidableEq (RatFunc F)]

private def lower (n : ℕ) : Finset F[X] :=
  Set.Finite.toFinset (s := {p : F[X] | p.degree < n}) (by
    simp only [← Polynomial.mem_degreeLT]
    exact Finite.of_equiv (Fin n → F) (degreeLTEquiv F n).symm.toEquiv)

private lemma mem_lower {n : ℕ} {p : F[X]} :
    p ∈ lower F n ↔ p.degree < n := Set.Finite.mem_toFinset _

private lemma deg_shell {n : ℕ} {p : F[X]} (hp : p ∈ shell F n) :
    p.degree = n := by
  obtain ⟨h, rfl⟩ := (mem_shell F).mp hp
  exact degree_eq_natDegree h.ne_zero

private lemma add_shell {n : ℕ} {p v : F[X]} (hp : p ∈ shell F n) (hv : v ∈ lower F n) :
    p + v ∈ shell F n := by
  have h := (mem_lower F).mp hv
  rw [← deg_shell F hp] at h
  have hm := ((mem_shell F).mp hp).1
  apply (mem_shell F).mpr
  have hm' : (p + v).Monic := by
    rw [add_comm, Monic, leadingCoeff_add_of_degree_lt h]
    exact hm
  refine ⟨hm', ?_⟩
  exact WithBot.coe_eq_coe.mp ((degree_eq_natDegree hm'.ne_zero).symm.trans
    ((degree_add_eq_left_of_degree_lt h).trans (deg_shell F hp)))

private lemma sub_shell {n : ℕ} {p u : F[X]} (hp : p ∈ shell F n) (hu : u ∈ shell F n) :
    p - u ∈ lower F n := by
  have h := ((mem_shell F).mp hp).1
  rw [mem_lower, ← deg_shell F hp]
  exact degree_sub_lt_left ((deg_shell F hp).trans (deg_shell F hu).symm) h.ne_zero
    (h.trans ((mem_shell F).mp hu).1.symm)

open scoped Classical in
private def low (n : ℕ) := (lower F n).erase 0

open scoped Classical in
private lemma mem_low {n : ℕ} {p : F[X]} :
    p ∈ low F n ↔ p ≠ 0 ∧ p ∈ lower F n := Finset.mem_erase

private def lowerSum (k n : ℕ) := ∑ v ∈ low F n, frac F v ^ k

-- For distinct monic polynomials of equal degree, their difference v has smaller degree.
-- Partial fractions transfer powers from the first polynomial to v.
private def cross (s k n : ℕ) :=
  ∑ v ∈ low F n, ∑ p ∈ shell F n, frac F v ^ k * (frac F p ^ s * frac F (p + v))

private lemma cross_zero (k n : ℕ) :
    cross F 0 k n = lowerSum F k n * powerSum F 1 n := by
  classical
  rw [cross, lowerSum, powerSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  have h := ((mem_low F).mp hv).2
  simp only [pow_zero, one_mul, pow_one, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_bij (fun p _ => p + v)
  · exact fun _ hp => add_shell F hp h
  · exact fun _ _ _ _ e => add_right_cancel e
  · intro p hp
    refine ⟨p - v, ?_, sub_add_cancel _ _⟩
    rw [sub_eq_add_neg]
    exact add_shell F hp ((mem_lower F).mpr (by simpa using (mem_lower F).mp h))
  · intros; rfl

private lemma cross_succ (s k n : ℕ) :
    cross F (s + 1) k n = lowerSum F (k + 1) n * powerSum F (s + 1) n -
      cross F s (k + 1) n := by
  classical
  rw [cross, lowerSum, powerSum, cross, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hv0, hv'⟩ := (mem_low F).mp hv
  have ne (a : F[X]) (h : a ≠ 0) : algebraMap F[X] (RatFunc F) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr h
  have h₁ := ne v hv0
  have h₂ := ne p ((mem_shell F).mp hp).1.ne_zero
  have h₃ := ne _ ((mem_shell F).mp (add_shell F hp hv')).1.ne_zero
  rw [map_add] at h₃
  simp only [frac, map_add, pow_succ]
  field_simp
  ring

private lemma power_step (s n : ℕ) :
    powerSum F s n * powerSum F 1 n = powerSum F (s + 1) n + cross F s 0 n := by
  classical
  unfold powerSum cross
  rw [Finset.sum_comm (s := low F n), Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hp, pow_one, pow_succ]
  congr 1
  symm
  apply Finset.sum_bij (fun v _ => p + v)
  · intro v hv
    obtain ⟨h, h'⟩ := (mem_low F).mp hv
    exact Finset.mem_erase.mpr ⟨by simpa using h, add_shell F hp h'⟩
  · exact fun _ _ _ _ e => add_left_cancel e
  · intro u hu
    obtain ⟨h, h'⟩ := Finset.mem_erase.mp hu
    exact ⟨u - p, (mem_low F).mpr ⟨sub_ne_zero.mpr h, sub_shell F h' hp⟩,
      add_sub_cancel _ _⟩
  · intros; simp

private lemma lower_sum_eq (k n : ℕ) :
    lowerSum F k n = (if Nat.card F - 1 ∣ k then -1 else 0) *
      ∑ i ∈ Finset.range n, powerSum F k i := by
  classical
  let instLocalAuto3 : Fintype F := Fintype.ofFinite F
  let A := (algebraMap F[X] (RatFunc F)).comp (Polynomial.C : F →+* F[X])
  have hc : (if Nat.card F - 1 ∣ k then (-1 : RatFunc F) else 0) =
      ∑ u : Fˣ, (A u.val) ^ k := by
    rw [← Finset.sum_congr rfl (fun (u : Fˣ) (_ : u ∈ Finset.univ) => map_pow A u.val k),
      ← map_sum, FiniteField.sum_pow_units, Nat.card_eq_fintype_card]
    split <;> simp
  rw [hc, Finset.mul_sum]
  simp_rw [powerSum, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma']
  symm
  let P (u : Fˣ) (p : F[X]) := Polynomial.C (u⁻¹ : Fˣ).val * p
  have lc (u : Fˣ) (p : F[X]) (hp : p.Monic) : (P u p).leadingCoeff = (u⁻¹ : Fˣ).val := by
    unfold P
    rw [leadingCoeff_mul, leadingCoeff_C, hp, mul_one]
  apply Finset.sum_bij (fun z _ => P z.2.1 z.2.2)
  · rintro ⟨i, u, p⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_shell] at h
    have hn : P u p ≠ 0 := leadingCoeff_ne_zero.mp (by rw [lc u p h.2.2.1]; simp)
    rw [mem_low, mem_lower, degree_eq_natDegree hn]
    refine ⟨hn, ?_⟩
    unfold P
    rw [natDegree_C_mul (u⁻¹).ne_zero, h.2.2.2]
    simpa using h.1
  · rintro ⟨i, u, p⟩ h ⟨j, v, a⟩ h' e
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_shell] at h h'
    change P u p = P v a at e
    have he := congrArg Polynomial.leadingCoeff e
    rw [lc _ _ h.2.2.1, lc _ _ h'.2.2.1] at he
    have : u = v := inv_injective (Units.ext he)
    subst v
    have : p = a := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (u⁻¹).ne_zero) e
    subst a
    rw [← h.2.2.2, ← h'.2.2.2]
  · intro p hp
    obtain ⟨h, hd⟩ := (mem_low F).mp hp
    rw [mem_lower, degree_eq_natDegree h] at hd
    have hd : p.natDegree < n := by simpa using hd
    let u := Units.mk0 p.leadingCoeff (leadingCoeff_ne_zero.mpr h)
    let a := Polynomial.C u.val⁻¹ * p
    have ha : a.Monic := by
      rw [show a = p * Polynomial.C p.leadingCoeff⁻¹ from mul_comm _ _]
      exact monic_mul_leadingCoeff_inv h
    refine ⟨⟨p.natDegree, u⁻¹, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hd,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_shell F).mpr ⟨ha,
        natDegree_C_mul (inv_ne_zero u.ne_zero)⟩⟩⟩, ?_⟩
    simp [P, a, ← mul_assoc, ← map_mul]
  · rintro ⟨i, u, p⟩ _
    change A u.val ^ k * frac F p ^ k = frac F (P u p) ^ k
    simp [P, frac, A, mul_pow, mul_comm]

private lemma cross_vanish {s k : ℕ} (hs : 0 < s) (h : s + k < Nat.card F) (n : ℕ) :
    cross F s k n = 0 := by
  induction s generalizing k with
  | zero => omega
  | succ s ih =>
    rw [cross_succ]
    by_cases e : s = 0
    · subst s
      rw [cross_zero, sub_self]
    · have hn : ¬Nat.card F - 1 ∣ k + 1 :=
        fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
      rw [ih (by omega) (by omega), lower_sum_eq, ite_eq_right hn, zero_mul, zero_mul, sub_self]

private lemma small_power {s : ℕ} (hs : 0 < s) (h : s ≤ Nat.card F) (n : ℕ) :
    powerSum F s n = powerSum F 1 n ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases e : s = 0
    · simp [e]
    · have hp := power_step F s n
      rw [cross_vanish F (by omega) (by omega), add_zero, ih (by omega) (by omega)] at hp
      rw [pow_succ]
      exact hp.symm

local notation "q" => Nat.card F
local notation "A" => algebraMap F[X] (RatFunc F)
local notation "T" => (algebraMap F[X] (RatFunc F)) Polynomial.X
local notation "x" => powerSum F 1

private lemma q_sub (a b : RatFunc F) : (a - b) ^ q = a ^ q - b ^ q := by
  let instLocalAuto4 := Fintype.ofFinite F
  obtain ⟨p, hp, n, h, e⟩ := FiniteField.card' F
  let instLocalAuto5 : Fact p.Prime := ⟨h⟩
  rw [Nat.card_eq_fintype_card, e, sub_pow_char_pow (p := p)]

private def carlitz : ℕ → (RatFunc F)[X]
  | 0 => Polynomial.X
  | n + 1 => carlitz n - Polynomial.C (x n ^ (q - 1)) * carlitz n ^ q

private lemma c_step (n : ℕ) (z : RatFunc F) :
    (carlitz F (n + 1)).eval z = (carlitz F n).eval z -
      x n ^ (q - 1) * (carlitz F n).eval z ^ q := by
  simp [carlitz]

private lemma c_sub (n : ℕ) (a b : RatFunc F) :
    (carlitz F n).eval (a - b) = (carlitz F n).eval a - (carlitz F n).eval b := by
  induction n with
  | zero => simp [carlitz]
  | succ n ih => rw [c_step, ih, q_sub, c_step, c_step]; ring

private lemma c_mul (n : ℕ) (a : F) (b : RatFunc F) :
    (carlitz F n).eval (RatFunc.C a * b) = RatFunc.C a * (carlitz F n).eval b := by
  induction n with
  | zero => simp [carlitz]
  | succ n ih =>
    let instLocalAuto6 := Fintype.ofFinite F
    have h : (RatFunc.C a : RatFunc F) ^ q = RatFunc.C a := by
      rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
    rw [c_step, ih, mul_pow, h, c_step]
    ring

private lemma c_deriv (n : ℕ) : derivative (carlitz F n) = 1 := by
  have hz : (↑(Nat.card F) : RatFunc F) = 0 := by
    let instLocalAuto7 := Fintype.ofFinite F
    obtain ⟨p, hp, n, _, e⟩ := FiniteField.card' F
    rw [Nat.card_eq_fintype_card, e, Nat.cast_pow, CharP.cast_eq_zero _ p,
      zero_pow n.ne_zero]
  induction n with
  | zero => simp [carlitz]
  | succ n ih => simp [carlitz, derivative_mul, derivative_pow, hz, ih]

private lemma c_deg (n : ℕ) : (carlitz F n).natDegree ≤ q ^ n := by
  induction n with
  | zero => simp [carlitz]
  | succ n ih =>
    rw [carlitz, pow_succ']
    exact (natDegree_sub_le _ _).trans (max_le (ih.trans
      (Nat.le_mul_of_pos_left _ Nat.card_pos)) ((natDegree_C_mul_le _ _).trans
        (by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ ih)))

-- Interpolate 1 on the monic polynomials of degree n. The quotient by each linear factor
-- is 1 at its own root because the derivative is 1, and vanishes at all other roots.
private lemma c_inv_aux (n : ℕ)
    (h : ∀ p ∈ shell F n, (carlitz F n).eval (A p) = (carlitz F n).eval (T ^ n)) :
    x n * (carlitz F n).eval (T ^ n) = 1 := by
  classical
  let b := (carlitz F n).eval (T ^ n)
  let g := carlitz F n - Polynomial.C b
  let u (p : F[X]) := g /ₘ (Polynomial.X - Polynomial.C (A p))
  have inj := IsFractionRing.injective F[X] (RatFunc F)
  have hg (p) (hp : p ∈ shell F n) :
      (Polynomial.X - Polynomial.C (A p)) * u p = g := by
    apply mul_divByMonic_eq_iff_isRoot.mpr
    simp [IsRoot, g, h p hp, b]
  have card : (shell F n).card = q ^ n := by
    unfold shell
    let S := {p : F[X] | p.Monic ∧ p.natDegree = n}
    have equiv := ((degreeLTEquiv F n).toEquiv.symm.trans (monicEquivDegreeLT n).symm)
    have hs : S.Finite := Finite.of_equiv _ equiv
    rw [← Set.ncard_eq_toFinset_card S hs, ← Nat.card_coe_set_eq]
    refine (Nat.card_congr equiv).symm.trans ?_
    let instLocalAuto8 := Fintype.ofFinite F
    simp [Nat.card_eq_fintype_card]
  have he : ∑ p ∈ shell F n, u p = 1 := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun p : ↥(shell F n) => A p.val) (inj.comp Subtype.val_injective)
    · rintro ⟨p, hp⟩
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem p hp]
      · have e := congrArg (fun f => Polynomial.eval (A p) (derivative f)) (hg p hp)
        simpa [derivative_mul, g, c_deriv] using e
      · intro a ha ne
        have e := congrArg (Polynomial.eval (A p)) ((hg a ha).trans (hg p hp).symm)
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
           sub_self, zero_mul] at e
        exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (inj.ne ne.symm))
    · rw [Fintype.card_coe, card, natDegree_one]
      have pos : 0 < q ^ n := pow_pos Nat.card_pos _
      refine max_lt (lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _
        (n := q ^ n - 1) ?_) (by omega)) pos
      intro a _
      unfold u
      rw [natDegree_divByMonic _ (monic_X_sub_C _),
        natDegree_X_sub_C]
      exact Nat.sub_le_sub_right ((natDegree_sub_le _ _).trans
        (max_le (c_deg F n) (by simp))) _
  have hz : (carlitz F n).eval 0 = 0 := by
    simpa using c_sub F n 0 0
  rw [powerSum, Finset.sum_mul,
    ← show Polynomial.eval (0 : RatFunc F) 1 = 1 from Polynomial.eval_one,
    ← he, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro p hp
  have e := congrArg (Polynomial.eval 0) (hg p hp)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    g, hz, zero_sub, neg_mul, neg_inj] at e
  have hp0 := (map_ne_zero_iff _ inj).mpr ((mem_shell F).mp hp).1.ne_zero
  unfold b at e
  rw [pow_one, frac, ← e, inv_mul_cancel_left₀ hp0]

private lemma cancel_q {a b : RatFunc F} (h : a * b = 1) :
    a ^ (q - 1) * b ^ q = b := by
  conv => lhs; rhs; rw [← Nat.sub_add_cancel (Nat.card_pos (α := F)), pow_succ]
  rw [← mul_assoc, ← mul_pow, h, one_pow, one_mul]

private lemma c_inv (n : ℕ) : x n * (carlitz F n).eval (T ^ n) = 1 := by
  have van (m : ℕ) (hv : ∀ p ∈ lower F m, (carlitz F m).eval (A p) = 0) :
      x m * (carlitz F m).eval (T ^ m) = 1 := by
    apply c_inv_aux
    intro p hp
    have e := hv _ (sub_shell F hp ((mem_shell F).mpr
      ⟨monic_X_pow m, natDegree_X_pow _⟩))
    rw [map_sub, map_pow, c_sub] at e
    exact sub_eq_zero.mp e
  apply van
  induction n with
  | zero =>
    intro p hp
    have h := (mem_lower F).mp hp
    simp at h
    simp [h, carlitz]
  | succ n ih =>
    intro p hp
    by_cases h : p ∈ lower F n
    · rw [c_step, ih p h, zero_pow Nat.card_pos.ne', mul_zero, sub_zero]
    have hn : p ≠ 0 := by rintro rfl; simp [mem_lower] at h
    rw [mem_lower, ← natDegree_lt_iff_degree_lt hn] at hp h
    have hd : p.natDegree = n := by omega
    let u := p * Polynomial.C p.leadingCoeff⁻¹
    have hu : u ∈ shell F n := (mem_shell F).mpr ⟨monic_mul_leadingCoeff_inv hn, by
      simp [u, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)), hd]⟩
    have e := ih _ (sub_shell F hu ((mem_shell F).mpr
      ⟨monic_X_pow n, natDegree_X_pow _⟩))
    rw [map_sub, map_pow, c_sub] at e
    have ep : A p = RatFunc.C p.leadingCoeff * A u := by
      rw [← RatFunc.algebraMap_C, ← map_mul, mul_comm]
      simp [u, mul_assoc, ← map_mul, leadingCoeff_ne_zero.mpr hn]
    rw [ep, c_mul, c_step, sub_eq_zero.mp e, cancel_q F (van n ih), sub_self, mul_zero]

private lemma c_root (n : ℕ) : (carlitz F (n + 1)).eval (T ^ n) = 0 := by
  rw [c_step, cancel_q F (c_inv F n), sub_self]

private def lowerP (n : ℕ) := ∑ i ∈ Finset.range n, x i ^ (q - 1)

private def delta : F[X] := Polynomial.X - Polynomial.X ^ q

local notation "D" => A (delta F)

private lemma next_of_shift (n : ℕ)
    (h : ∀ z : RatFunc F,
      (carlitz F (n + 1)).eval (T * z) - T * (carlitz F (n + 1)).eval z =
        D * lowerP F (n + 1) * (carlitz F n).eval z ^ q) :
    x (n + 1) * (D * lowerP F (n + 1)) = x n ^ q := by
  have e := h (T ^ n)
  rw [← pow_succ', c_root, mul_zero, sub_zero] at e
  have g := c_inv F (n + 1)
  rw [e, ← mul_assoc] at g
  calc
    _ = x (n + 1) * (D * lowerP F (n + 1)) *
        ((x n * (carlitz F n).eval (T ^ n)) ^ q) := by rw [c_inv, one_pow, mul_one]
    _ = _ := by rw [mul_pow, mul_comm (x n ^ q), ← mul_assoc, g, one_mul]

private lemma shift_calc (a b c u v B : RatFunc F) (hb : u * B = v ^ q)
    (hs : a - T * b = B * c ^ q) (hc : b = c - v ^ (q - 1) * c ^ q) :
    a - u ^ (q - 1) * a ^ q - T * (b - u ^ (q - 1) * b ^ q) =
      (B + D * u ^ (q - 1)) * b ^ q := by
  have hd : D = T - T ^ q := by rw [delta, map_sub, map_pow]
  have hpow : u ^ (q - 1) * B ^ q = B * (v ^ (q - 1)) ^ q := by
    conv => lhs; rhs; rw [← Nat.sub_add_cancel (Nat.card_pos (α := F)), pow_succ]
    rw [← mul_assoc, ← mul_pow, hb, pow_right_comm, mul_comm]
  have e := q_sub F a (T * b)
  rw [hs, mul_pow, mul_pow] at e
  have r := congrArg (fun y : RatFunc F => y ^ q) hc
  rw [q_sub, mul_pow] at r
  rw [hd]
  linear_combination hs + u ^ (q - 1) * e - B * r - (c ^ q) ^ q * hpow

-- Compare the additive polynomial at Tz and at z, then specialize to z = T ^ n.
private lemma recurrence (n : ℕ) :
    x (n + 1) * (D * lowerP F (n + 1)) = x n ^ q := by
  apply next_of_shift
  induction n with
  | zero =>
    intro z
    rw [c_step, c_step, delta, map_sub, map_pow]
    simp [carlitz, lowerP, mul_pow]
    ring
  | succ n ih =>
    intro z
    have hp : lowerP F (n + 1 + 1) = lowerP F (n + 1) + x (n + 1) ^ (q - 1) :=
      Finset.sum_range_succ _ _
    rw [c_step F (n + 1), c_step F (n + 1), hp, mul_add]
    exact shift_calc F _ _ _ _ _ _ (next_of_shift F n ih) (ih z) (c_step F n z)

private abbrev SeqK := ℕ → RatFunc F

-- Each letter a adds an outer sum with factor x i ^ a at degree i.
private def op (a : ℕ) : SeqK F →ₗ[F[X]] SeqK F where
  toFun f n := ∑ i ∈ Finset.range n, x i ^ a * f i
  map_add' f g := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by ext; simp [Finset.smul_sum]

private def word : List ℕ+ → SeqK F
  | [] => 1
  | a :: l => op F a.val (word l)

private def W (w : ℕ) := Submodule.span F[X] {word F l | l ∈ {m | weight m = w}}

private lemma word_mem (l : List ℕ+) : word F l ∈ W F (weight l) :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

private lemma one_mem : (1 : SeqK F) ∈ W F 0 := word_mem F []

private lemma op_mem {a w : ℕ} (ha : 0 < a) {f : SeqK F} (hf : f ∈ W F w) :
    op F a f ∈ W F (a + w) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨l, rfl, rfl⟩ := h
    exact Submodule.subset_span ⟨⟨a, ha⟩ :: l, weight_cons _ _, rfl⟩
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

private lemma op_succ (a n : ℕ) (f : SeqK F) :
    op F a f (n + 1) = op F a f n + x n ^ a * f n :=
  Finset.sum_range_succ _ _

private lemma op_mul (a b : ℕ) (f g : SeqK F) :
    op F a f * op F b g = op F a (f * op F b g) + op F b (op F a f * g) +
      op F (a + b) (f * g) := by
  funext n
  induction n with
  | zero => simp [op]
  | succ n ih =>
    simp only [Pi.add_apply, Pi.mul_apply, op_succ, pow_add] at ih ⊢
    rw [add_mul, mul_add, ih]
    ring

private lemma word_mul (l m : List ℕ+) :
    word F l * word F m ∈ W F (weight l + weight m) := by
  induction l generalizing m with
  | nil => simpa [word, weight] using word_mem F m
  | cons a l ih =>
    induction m with
    | nil => simpa [word, weight] using word_mem F (a :: l)
    | cons b m jh =>
      rw [word, word, op_mul]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · rw [weight_cons, add_assoc]
        exact op_mem F a.pos (ih (b :: m))
      · rw [weight_cons b, add_left_comm]
        exact op_mem F b.pos jh
      · rw [weight_cons, weight_cons, add_add_add_comm]
        exact op_mem F (Nat.add_pos_left a.pos _) (ih m)

private lemma w_mul {a b : ℕ} {f g : SeqK F} (hf : f ∈ W F a) (hg : g ∈ W F b) :
    f * g ∈ W F (a + b) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | mem f h =>
    obtain ⟨l, rfl, rfl⟩ := h
    induction hg using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
    | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | mem g h =>
      obtain ⟨m, rfl, rfl⟩ := h
      exact word_mul F l m

-- Allow an extra power of x at the same degree so the partial fraction recurrence
-- can be applied before the outer summation.
private def integrates (s : ℕ) (p : SeqK F) : Prop :=
  ∀ (b w : ℕ) (f : SeqK F), f ∈ W F w → op F b (p * f) ∈ W F (b + s + w)

private lemma integrates_sub {s : ℕ} {p r : SeqK F}
    (hp : integrates F s p) (hr : integrates F s r) : integrates F s (p - r) := by
  intro b w f hf
  rw [sub_mul, map_sub]
  exact Submodule.sub_mem _ (hp b w f hf) (hr b w f hf)

private lemma power_integrates (s : ℕ) (hs : 0 < s) : integrates F s (powerSum F s) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have hx : integrates F 1 (powerSum F 1) := by
      intro b w f hf
      convert op_mem F (Nat.succ_pos b) hf using 1
      funext n
      simp [op, pow_succ, mul_assoc]
    cases s with
    | zero => omega
    | succ s =>
      by_cases hz : s = 0
      · subst s; exact hx
      have hl (k : ℕ) (hk : 0 < k) (hle : k ≤ s) : lowerSum F k ∈ W F k := by
        have h := ih k (by omega) hk 0 0 1 (one_mem F)
        simp only [zero_add, add_zero, mul_one] at h
        have he : lowerSum F k = (if q - 1 ∣ k then -op F 0 (powerSum F k) else 0) := by
          funext n
          rw [lower_sum_eq]
          split <;> simp [op]
        rw [he]
        split
        · exact Submodule.neg_mem _ h
        · exact Submodule.zero_mem _
      have hc (i k : ℕ) (hi : 0 < i) (he : i + k = s) :
          integrates F (s + 1) (cross F i k) := by
        induction i generalizing k with
        | zero => omega
        | succ i jh =>
          by_cases e : i = 0
          · subst i
            have H : cross F (0 + 1) k = 0 := by
              funext n
              rw [cross_succ, cross_zero, sub_self]; rfl
            rw [H]
            intro b w f hf
            simp
          have H : cross F (i + 1) k =
              lowerSum F (k + 1) * powerSum F (i + 1) - cross F i (k + 1) :=
            funext (cross_succ F i k)
          rw [H]
          apply integrates_sub _ _ (jh (k + 1) (by omega) (by omega))
          intro b w f hf
          rw [mul_comm (lowerSum F _), mul_assoc,
            show b + (s + 1) + w = b + (i + 1) + (k + 1 + w) by omega]
          exact ih (i + 1) (by omega) (by omega) _ _ _
            (w_mul F (hl (k + 1) (by omega) (by omega)) hf)
      have he : powerSum F (s + 1) = powerSum F s * x - cross F s 0 :=
        funext fun n => eq_sub_of_add_eq (power_step F s n).symm
      rw [he]
      apply integrates_sub _ _ (hc s 0 (by omega) rfl)
      intro b w f hf
      rw [show b + (s + 1) + w = b + 1 + s + w by omega]
      convert ih s (by omega) (by omega) (b + 1) w f hf using 1
      funext n
      simp [op, pow_succ, mul_assoc, mul_comm]

private lemma trunc_mem (l : List ℕ+) : trunc F l ∈ W F (weight l) := by
  induction l with
  | nil => exact one_mem F
  | cons a l ih =>
    have h := power_integrates F a.val a.pos 0 _ _ ih
    rw [zero_add] at h
    rw [weight_cons]
    convert h using 1
    funext n
    simp [trunc, op]

private lemma lower_mem : lowerP F ∈ W F (q - 1) := by
  have h := op_mem F (Nat.sub_pos_of_lt (Finite.one_lt_card (α := F))) (one_mem F)
  rw [add_zero] at h
  convert h using 1
  funext n
  simp [lowerP, op]

private def R (w : ℕ) :=
  Submodule.span F[X] {word F l | l ∈ {m | weight m = w ∧ short q m}}

-- The last term records the upper endpoint of a shifted sum. Adding a letter turns
-- this endpoint into an ordinary sum with the new exponent increased by one.
private def reduced (w : ℕ) (f : SeqK F) :=
  ∃ r ∈ R F w, ∃ g ∈ W F w, ∃ h ∈ W F (w - 1),
    f = r + delta F • g + delta F • (x * h)

private lemma red_of_short (l : List ℕ+) (hl : short q l) :
    reduced F (weight l) (word F l) := by
  exact ⟨_, Submodule.subset_span ⟨l, ⟨rfl, hl⟩, rfl⟩, 0, Submodule.zero_mem _,
    0, Submodule.zero_mem _, by simp⟩

private lemma op_reduced {a w : ℕ} (ha : 0 < a) (ha' : a ≤ q) (hw : 0 < w)
    {f : SeqK F} (hf : reduced F w f) : reduced F (a + w) (op F a f) := by
  obtain ⟨r, hr, g, hg, h, hh, rfl⟩ := hf
  have hr' : op F a r ∈ R F (a + w) := by
    induction hr using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
    | smul _ _ _ i => rw [map_smul]; exact Submodule.smul_mem _ _ i
    | mem y hy =>
      obtain ⟨l, ⟨hl, hs⟩, rfl⟩ := hy
      have hn := (weight_pos l).mp (hl.symm ▸ hw)
      exact Submodule.subset_span ⟨⟨a, ha⟩ :: l, ⟨(weight_cons _ _).trans (congrArg (a + ·) hl),
        ha', fun e => (hn e).elim, hs⟩, rfl⟩
  have e : op F a (x * h) = op F (a + 1) h := by
    funext n
    simp [op, pow_succ, mul_assoc]
  refine ⟨_, hr', op F a g + op F (a + 1) h, Submodule.add_mem _ (op_mem F ha hg) ?_,
    0, Submodule.zero_mem _, ?_⟩
  · rw [show a + w = a + 1 + (w - 1) by omega]
    exact op_mem F (by omega) hh
  · simp [map_add, map_smul, e, smul_add, add_assoc]

private lemma shift_sum (f : SeqK F) :
    op F q (fun i => f (i + 1)) =
      delta F • op F 1 (lowerP F * f) + delta F • (x * (lowerP F * f)) := by
  funext n
  have e : op F q (fun i => f (i + 1)) n = D * op F 1 (lowerP F * f) (n + 1) := by
    change (∑ i ∈ Finset.range n, x i ^ q * f (i + 1)) =
      D * ∑ i ∈ Finset.range (n + 1), x i ^ 1 * (lowerP F * f) i
    rw [Finset.sum_range_succ']
    have hz : lowerP F 0 = 0 := by simp [lowerP]
    simp only [Pi.mul_apply, hz, zero_mul, mul_zero, add_zero, Finset.mul_sum, pow_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← recurrence]
    ring
  rw [e, op_succ]
  simp [Algebra.smul_def, mul_add]

private lemma reduce_shift {w : ℕ} {f y z : SeqK F} (hf : f ∈ W F w)
    (hy : reduced F (q + w) y) (he : op F q (fun i => f (i + 1)) = z + y) :
    reduced F (q + w) z := by
  obtain ⟨r, hr, g, hg, h, hh, ey⟩ := hy
  have hm := w_mul F (lower_mem F) hf
  have hq : 0 < q := Nat.card_pos
  have hm' : op F 1 (lowerP F * f) ∈ W F (q + w) := by
    rw [show q + w = 1 + (q - 1 + w) by omega]
    exact op_mem F (by decide) hm
  rw [show q - 1 + w = q + w - 1 by omega] at hm
  refine ⟨-r, Submodule.neg_mem _ hr, _, Submodule.sub_mem _ hm' hg, _,
    Submodule.sub_mem _ hm hh, ?_⟩
  rw [eq_sub_of_add_eq he.symm, shift_sum, ey, mul_sub, smul_sub, smul_sub]
  abel

-- For a > q, shift the sum with first letter q applied to the tail starting with a - q.
-- Expanding the shifted tail gives both the original word and one starting with q.
private lemma word_reduced (l : List ℕ+) : reduced F (weight l) (word F l) := by
  suffices ∀ w, ∀ m, weight m = w → reduced F w (word F m) from this _ l rfl
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro m hm
    subst w
    cases m with
    | nil => exact red_of_short F [] trivial
    | cons a m =>
      have ha := a.pos
      have hq : 0 < q := Nat.card_pos
      by_cases h : q < a.val
      · let b : ℕ+ := ⟨a.val - q, by omega⟩
        have e : a.val = q + b.val := by simp [b]; omega
        have ew : weight (a :: m) = q + weight (b :: m) := by
          rw [weight_cons, weight_cons, e, add_assoc]
        have hi := ih (weight (b :: m)) (by omega) (b :: m) rfl
        have hy := op_reduced F hq le_rfl ((weight_pos _).mpr (List.cons_ne_nil b m)) hi
        rw [ew, word]
        apply reduce_shift F (word_mem F (b :: m)) hy
        have eq : (fun i => word F (b :: m) (i + 1)) =
            (fun i => x i ^ b.val * word F m i) + word F (b :: m) := by
          funext i
          rw [word, op_succ, Pi.add_apply, add_comm]
        rw [eq, map_add, e]
        congr 1
        funext n
        simp [op, pow_add, mul_assoc]
      by_cases hm : m = []
      · subst m
        by_cases ea : a.val = q
        · rw [weight_cons, word, ea]
          have hz : reduced F (q + weight []) 0 :=
            ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
          apply reduce_shift F (word_mem F []) hz
          rw [add_zero]
          rfl
        · exact red_of_short F _ ⟨by omega, fun _ => by omega, trivial⟩
      · rw [word, weight_cons]
        exact op_reduced F ha (by omega) ((weight_pos _).mpr hm)
          (ih _ (by rw [weight_cons]; omega) _ rfl)

end PowerSums

local notation "x" => powerSum F 1

private lemma x_lim : Tendsto (fun n => ι∞ (x n)) atTop (𝓝 0) := by
  have h := tendsto_trunc F (fun _ : Fin 1 => (1 : ℕ+))
  have e := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa [Function.comp_def, List.ofFn_succ, trunc, Finset.sum_range_succ] using e

private lemma word_lim (l : List ℕ+) :
    ∃ z, Tendsto (fun n => ι∞ (word F l n)) atTop (𝓝 z) := by
  induction l with
  | nil => exact ⟨ι∞ 1, by simp [word]⟩
  | cons a l ih =>
    obtain ⟨z, hz⟩ := ih
    let instLocalAuto2 : CompleteSpace (CompletionAtInfty F) :=
      inferInstanceAs (CompleteSpace (UniformSpace.Completion (RatFunc F)))
    have h := ((x_lim F).pow a.val).mul hz
    rw [zero_pow a.ne_zero, zero_mul] at h
    let f := fun n => ι∞ (x n) ^ a.val * ι∞ (word F l n)
    have he : Summable f := by
      apply summable_iff_vanishing.mpr
      intro e he
      obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp he
      let g := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
      have hg : g ≠ 0 := isUnit_iff_ne_zero.mp (γ.isUnit.map _)
      have hh : ∀ᶠ i in atTop, Valued.v.restrict (f i) < γ.val :=
        h (Valued.mem_nhds_zero.mpr ⟨γ, Set.Subset.rfl⟩)
      obtain ⟨n, hn⟩ := eventually_atTop.1 hh
      refine ⟨Finset.range n, fun t ht => hγ ?_⟩
      apply Valued.v.restrict_lt_iff_lt_embedding.mpr
      apply Valued.v.map_sum_lt hg
      intro i hi
      exact Valued.v.restrict_lt_iff_lt_embedding.mp (hn i (le_of_not_gt fun hlt =>
        Finset.disjoint_left.mp ht hi (Finset.mem_range.mpr hlt)))
    refine ⟨∑' i, f i, ?_⟩
    simpa [word, op, map_sum, f] using he.hasSum.tendsto_sum_nat

local notation "A" => algebraMap F[X] (RatFunc F)
local notation "M" => CompletionAtInfty F

omit [Finite F] in
private lemma lim_smul {f : SeqK F} {z : M}
    (h : Tendsto (fun n => ι∞ (f n)) atTop (𝓝 z)) (a : F[X]) :
    Tendsto (fun n => ι∞ ((a • f) n)) atTop (𝓝 (A a • z)) := by
  simpa [Algebra.smul_def] using (tendsto_const_nhds («x» := ι∞ (A a))).mul h

private def good (w : ℕ) : Submodule F[X] (SeqK F) where
  carrier := {f | ∃ z ∈ Submodule.span (RatFunc F) (𝒯 F w),
    Tendsto (fun n => ι∞ (f n)) atTop (𝓝 z)}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro f g ⟨u, hu, hf⟩ ⟨v, hv, hg⟩
    exact ⟨_, Submodule.add_mem _ hu hv, by simpa using hf.add hg⟩
  smul_mem' := by
    rintro a f ⟨u, hu, hf⟩
    exact ⟨_, Submodule.smul_mem _ _ hu, lim_smul F hf a⟩

private lemma boundary (w v : ℕ) {f : SeqK F} (hf : f ∈ W F v) :
    x * f ∈ good F w := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add]; exact Submodule.add_mem _ i j
  | smul _ _ _ i => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ i
  | mem f h =>
    obtain ⟨l, _, rfl⟩ := h
    obtain ⟨z, hz⟩ := word_lim F l
    exact ⟨0, Submodule.zero_mem _, by simpa using (x_lim F).mul hz⟩

omit [DecidableEq (RatFunc F)] in
private lemma short_eq (l : List ℕ+) (hl : short (Nat.card F) l) :
    word F l = trunc F l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [short] at hl
    funext n
    simp [word, trunc, op, ih hl.2.2, small_power F a.pos hl.1]

private lemma restricted_good (w : ℕ+) : R F w ≤ good F w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, ⟨hw, hs⟩, rfl⟩
  have e : List.ofFn l.get = l := List.ofFn_get _
  have ht : l.get ∈ 𝔖_w w l.length := by
    change ∑ i, (l.get i).val = w.val
    rw [← weight_ofFn, e, hw]
  have hz := mem_restricted F l.get ht (by rwa [e])
  refine ⟨_, Submodule.subset_span hz, ?_⟩
  rw [short_eq F l hs]
  simpa only [e] using tendsto_trunc F l.get

omit [DecidableEq (RatFunc F)] in
private lemma finite_words (w : ℕ) : (W F w).FG := by
  classical
  apply Submodule.fg_span
  refine ((words (w + 1) w).image (word F)).finite_toSet.subset ?_
  rintro _ ⟨l, rfl, rfl⟩
  exact Finset.mem_image.mpr ⟨l, mem_words (short_of_lt (by omega)), rfl⟩

private lemma reduction (w : ℕ+) :
    W F w ≤ good F w ⊔ Ideal.span {delta F} • W F w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, hw, rfl⟩
  change weight l = w.val at hw
  have h := word_reduced F l
  rw [hw] at h
  obtain ⟨r, hr, g, hg, u, hu, he⟩ := h
  rw [he, add_right_comm]
  exact Submodule.mem_sup.mpr ⟨_, Submodule.add_mem _ (restricted_good F w hr)
    (Submodule.smul_mem _ _ (boundary F _ _ hu)), _,
    Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) hg, rfl⟩

-- The multiplier given by Nakayama is 1 at zero, so we may divide by it in F(t).
private lemma span_of_limit (w : ℕ+) {f : SeqK F} (hf : f ∈ W F w)
    {z : M} (hz : Tendsto (fun n => ι∞ (f n)) atTop (𝓝 z)) :
    z ∈ Submodule.span (RatFunc F) (𝒯 F w) := by
  obtain ⟨a, ha, he⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (finite_words F w) le_rfl (reduction F w)
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp ha
    have h := congrArg (Polynomial.eval 0) hp
    simp [delta, zero_pow (Nat.card_pos (α := F)).ne'] at h
  have hne := (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr ha0
  have hm : a • f ∈ good F w := he (Submodule.smul_mem_pointwise_smul _ _ _ hf)
  obtain ⟨y, hy, ht⟩ := hm
  have e := tendsto_nhds_unique ht (lim_smul F hz a)
  rw [e] at hy
  simpa only [inv_smul_smul₀ hne] using Submodule.smul_mem _ (A a)⁻¹ hy

end

/--
**Brown's theorem in positive characteristic.** Let $F$ be a finite field with $q$ elements,
$K = F(t)$, and $w$ a positive integer. Let $\mathcal{Z}_w$ be the $K$-vector space spanned by
the multiple zeta values over $F$ of weight $w$, and let $\mathcal{T}_w$ be the set of multiple
zeta values $\zeta_A(s_1, \dots, s_r)$ with $r \ge 1$, positive integers $s_1, \dots, s_r$ with
sum $w$, $s_i \le q$ for $1 \le i \le r - 1$, and $s_r < q$. Then $\mathcal{Z}_w$ is the
$K$-linear span of $\mathcal{T}_w$, so every multiple zeta value of weight $w$ is a $K$-linear
combination of elements of $\mathcal{T}_w$, and $\dim_K \mathcal{Z}_w \le d(w)$, where $d$ is
the dimension sequence for multiple zeta values.

Source: T. N. Dac, `On Zagier-Hoffman's conjectures in positive characteristic`, Annals of Math, 194 (1) 2021. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2021-194-1-ZagierHoffmanPositiveChar.lean Via leanprover/lean-eval@38361be, problem `annals_zagier_hoffman_positive_char`.
-/
public theorem theorem_A (w : ℕ+) :
    𝒵 F w = Submodule.span (RatFunc F) (𝒯 F w) ∧
    Module.rank (RatFunc F) (𝒵 F w) ≤ d F w
    := by
  apply of_spanning
  intro r s hs
  have h := trunc_mem F (List.ofFn s)
  rw [weight_ofFn, show ∑ i, (s i).val = w.val from hs] at h
  exact span_of_limit F w h (tendsto_trunc F s)

end ZagierHoffmanPositiveChar

end MathlibExt.NumberTheory.ZagierHoffmanPositiveCharWanted
