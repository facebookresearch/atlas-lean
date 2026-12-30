/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Solomonoff.Cuts

/-!
# Noncomputability of a universal output prior

Suppose the upper cut were recognizable. A machine could search for evidence that one
of two possible next letters makes its output prefix sufficiently unlikely. It would
print longer and longer words whose prior is bounded by a geometric sequence. A single
simulation header gives a fixed positive lower bound on all these probabilities.

The search runs by silent steps. Progress is proved only for states reached from the
empty word, since an arbitrary word need not satisfy the geometric bound.
-/

public section

namespace Cslib.Solomonoff

open Computability Decidability Encodable Filter Topology Function

variable {X : Type} [Primcodable X]

private def query (x : List X) : ℕ :=
  Nat.pair (encode x) (encode ((0, 2 ^ x.length, 3 ^ x.length - 1) : ℕ × ℕ × ℕ))

private theorem query_spec (f : List X → ℝ) (x : List X) :
    upperCut f (query x) ↔ f x < (2 / 3 : ℝ) ^ x.length := by
  have h : ((3 ^ x.length - 1 : ℕ) : ℝ) + 1 = 3 ^ x.length := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_one, sub_add_cancel]
    norm_cast
  rw [upperCut, query, strictCut_pair, h, Nat.cast_zero, zero_sub, neg_div, neg_lt_neg_iff,
    div_pow, Nat.cast_pow, Nat.cast_ofNat]

private theorem computable_query : Computable (query (X := X)) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have num := pow.to_comp.comp (.const 2) (Computable.list_length (α := X))
  have den := Primrec.nat_sub.to_comp.comp
    (pow.to_comp.comp (.const 3) (Computable.list_length (α := X))) (.const 1)
  exact computable_pair.comp .encode
    (Computable.encode.comp ((Computable.const 0).pair (num.pair den)))

private def select (test : List X → ℕ → Bool) (a b : X) (x : List X) (t : ℕ) : Option X :=
  bif test (x ++ [a]) t then some a else bif test (x ++ [b]) t then some b else none

private theorem computable_select {test : List X → ℕ → Bool} (ht : Computable₂ test)
    (a b : X) : Computable₂ (select test a b) := by
  have check (i : X) := ht.comp (Computable.list_concat.comp .fst (.const i))
    (Computable.snd (α := List X))
  exact ((check a).cond (.const (some a)) ((check b).cond (.const (some b)) (.const none))).to₂

private def search (pick : List X → ℕ → Option X) (hp : Computable₂ pick) : Machine X where
  initial := encode (([], 0) : List X × ℕ)
  cmd z :=
    let s := (decode (α := List X × ℕ) z).getD ([], 0)
    let o := pick s.1 s.2
    let w := Option.casesOn o (encode (s.1, s.2 + 1)) (fun i => encode (s.1 ++ [i], 0))
    (false, o, w, 0)
  effective := by
    have s := (Computable.decode (α := List X × ℕ)).option_getD (.const ([], 0))
    have x := Computable.fst.comp s
    have t := Computable.snd.comp s
    have o := hp.comp x t
    have next := o.option_casesOn (Computable.encode.comp (x.pair (Computable.succ.comp t)))
      (Computable.to₂ (Computable.encode.comp
        ((Computable.list_concat.comp (x.comp .fst) .snd).pair (.const 0))))
    exact (Computable.const false).pair (o.pair (next.pair (.const 0)))

private theorem search_step (pick : List X → ℕ → Option X) (hp : Computable₂ pick)
    (x : List X) (h : ∃ t i, pick x t = some i) :
    ∃ t i, pick x t = some i ∧ (tick (search pick hp))^[t + 1] (encode (x, 0), [], x) =
      (encode (x ++ [i], 0), [], x ++ [i]) := by
  classical
  have silent (k : ℕ) (hk : k ≤ Nat.find h) :
      (tick (search pick hp))^[k] (encode (x, 0), [], x) = (encode (x, k), [], x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have he : pick x k = none := by
        cases ho : pick x k with
        | none => rfl
        | some i => exact False.elim (Nat.find_min h hk ⟨i, ho⟩)
      rw [iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
      simp only [tick, search, encodek, Option.getD_some, he]
      simp
  obtain ⟨i, hi⟩ := Nat.find_spec h
  refine ⟨Nat.find h, i, hi, ?_⟩
  rw [iterate_succ_apply', silent _ le_rfl]
  simp only [tick, search, encodek, Option.getD_some, hi]
  rfl

omit [Primcodable X] in
private theorem small_child [Fintype X] (f : List X → ℝ) (hf : Semi f)
    (x : List X) {a b : X} (hne : a ≠ b) (hx : f x ≤ (2 / 3 : ℝ) ^ x.length) :
    f (x ++ [a]) < (2 / 3 : ℝ) ^ (x ++ [a]).length ∨
      f (x ++ [b]) < (2 / 3 : ℝ) ^ (x ++ [b]).length := by
  classical
  have h := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => f (x ++ [i]))
    (Finset.subset_univ {a, b}) (fun i _ _ => (hf.1 _).1)).trans ((hf.2.2 x).trans hx)
  rw [Finset.sum_pair hne] at h
  simp only [List.length_append, List.length_singleton, pow_succ]
  by_contra! he
  have pos : 0 < (2 / 3 : ℝ) ^ x.length := by positivity
  linarith [he.1, he.2]

variable [Nontrivial X]

private theorem diagonal_machine [Fintype X] (f : List X → ℝ) (hf : Semi f)
    (test : List X → ℕ → Bool) (ht : Computable₂ test)
    (hs : ∀ x, f x < (2 / 3 : ℝ) ^ x.length ↔ ∃ t, test x t = true) :
    ∃ T : Machine X, ∀ n : ℕ, ∃ x, writes T [] x ∧ f x ≤ (2 / 3 : ℝ) ^ n := by
  obtain ⟨a, b, hne⟩ := exists_pair_ne X
  let pick := select test a b
  have hp : Computable₂ pick := computable_select ht a b
  let T := search pick hp
  have progress (x : List X) (hx : f x ≤ (2 / 3 : ℝ) ^ x.length) :
      ∃ t i, pick x t = some i := by
    rcases small_child f hf x hne hx with ha | hb
    · obtain ⟨t, h⟩ := (hs _).mp ha
      exact ⟨t, a, by simp [pick, select, h]⟩
    · obtain ⟨t, h⟩ := (hs _).mp hb
      cases e : test (x ++ [a]) t
      · exact ⟨t, b, by simp [pick, select, e, h]⟩
      · exact ⟨t, a, by simp [pick, select, e]⟩
  have sound (x : List X) (t : ℕ) (i : X) (hi : pick x t = some i) :
      f (x ++ [i]) ≤ (2 / 3 : ℝ) ^ (x ++ [i]).length := by
    apply le_of_lt
    apply (hs _).mpr
    refine ⟨t, ?_⟩
    cases ha : test (x ++ [a]) t <;> cases hb : test (x ++ [b]) t <;>
      simp only [pick, select, ha, hb, Bool.cond_true, Bool.cond_false] at hi
    all_goals cases hi
    all_goals assumption
  have invariant (n : ℕ) : ∃ k x, x.length = n ∧ f x ≤ (2 / 3 : ℝ) ^ x.length ∧
      (tick T)^[k] (T.initial, [], []) = (encode (x, 0), [], x) := by
    induction n with
    | zero => exact ⟨0, [], rfl, by simpa using hf.2.1, rfl⟩
    | succ n ih =>
      obtain ⟨k, x, hl, hx, hk⟩ := ih
      obtain ⟨t, i, hi, he⟩ := search_step pick hp x (progress x hx)
      refine ⟨t + 1 + k, x ++ [i], by simp [hl], sound x t i hi, ?_⟩
      rw [iterate_add_apply, hk]
      exact he
  refine ⟨T, fun n => ?_⟩
  obtain ⟨k, x, hl, hx, hk⟩ := invariant n
  exact ⟨x, ⟨k, by rw [out, hk]⟩, hl ▸ hx⟩

variable [Finite X]

/-- For any universal monotone machine on a finite numbered alphabet with at least two
symbols, no multi-stack machine recognizes the strict upper cut of its prior. -/
theorem not_recognizable_upperCut (U : Machine X) (hu : Universal U) :
    ¬ TM2Recognizable (upperCut (prior U)) := by
  intro h
  let := Fintype.ofFinite X
  obtain ⟨Q, hQ, hiff⟩ := sigma_one_eq_re.mpr (tm2Recognizable_iff_rePred.mp h)
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hQ
  let test (x : List X) (t : ℕ) := g (Nat.pair (query x) t)
  have ht : Computable₂ test :=
    (hg.comp (computable_pair.comp (computable_query.comp .fst) .snd)).to₂
  have hs (x : List X) : prior U x < (2 / 3 : ℝ) ^ x.length ↔ ∃ t, test x t = true :=
    (query_spec _ x).symm.trans (hiff (query x))
  obtain ⟨T, hT⟩ := diagonal_machine (prior U) (prior_semi U) test ht hs
  obtain ⟨q, hq⟩ := hu T
  have decay : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (decay.eventually_lt_const
    (show 0 < ((2 : ℝ)⁻¹) ^ q.length by positivity)).exists
  obtain ⟨x, hw, hx⟩ := hT n
  have he : writes U q x := by simpa using (hq [] x).mpr hw
  exact (not_lt_of_ge ((prior_lower U he).trans hx)) hn

/-- The prior of a universal monotone machine over a finite numbered alphabet with at
least two symbols has no uniformly computable rational name with error at most `2⁻ⁿ`,
by `upperCut_recognizable` and `not_recognizable_upperCut`. -/
theorem prior_not_computable (U : Machine X) (hu : Universal U) :
    ¬ UniformlyComputable (prior U) :=
  fun h => not_recognizable_upperCut U hu (upperCut_recognizable h)

end Cslib.Solomonoff
