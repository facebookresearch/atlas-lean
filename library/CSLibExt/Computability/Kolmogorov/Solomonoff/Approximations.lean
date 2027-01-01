/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Solomonoff.Cylinders
import CSLibExt.Computability.Decidability.Regular

/-!
# Computable lower approximations to output probabilities

At stage `n` run the machine for `n` steps on every length-`n` input. Count those whose
output already extends the query word. The corresponding cylinders are disjoint and their
union increases to the output event.
-/


namespace Cslib.Solomonoff

open Automata.EncodedDFA MeasureTheory Set Filter Topology Encodable

local instance : FinEnum Bool := FinEnum.ofEquiv _ finTwoEquiv.symm

private theorem words_nodup (n : ℕ) : (wordsOfLength (α := Bool) n).Nodup := by
  induction n with
  | zero => simp [wordsOfLength]
  | succ n ih =>
    rw [wordsOfLength, Function.iterate_succ_apply', ← wordsOfLength, List.nodup_flatMap]
    refine ⟨fun w _ => List.Nodup.map (by simp [Function.Injective]) FinEnum.nodup_toList,
      List.Pairwise.imp (fun {a b} h => ?_) ih⟩
    apply List.disjoint_iff_ne.mpr
    intro u hu v hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact fun e => h (List.cons.inj e).2

variable {X : Type} [Primcodable X] (U : Machine X)

private def passes (x : List X) (n : ℕ) (p : List Bool) : Bool :=
  decide (encode x = encode ((out U p n).take x.length))

private def accepted (x : List X) (n : ℕ) :=
  (wordsOfLength n).filter (passes U x n)

private theorem mem_accepted {x : List X} {n : ℕ} {p : List Bool} :
    p ∈ (accepted U x n).toFinset ↔ p.length = n ∧ x <+: out U p n := by
  rw [List.mem_toFinset, accepted, List.mem_filter, mem_wordsOfLength]
  simp [passes, List.prefix_iff_eq_take, encode_injective.eq_iff]

private theorem computable_count :
    Computable₂ (fun x n => (accepted U x n).length) := by
  have words := (primrec_wordsOfLength (α := Bool)).to_comp.comp
    (Computable.snd (α := List X))
  have x := Computable.fst.comp
    (Computable.fst (α := List X × ℕ) (β := ℕ × ℕ))
  have p := (Computable.list_getElem?.comp (words.comp .fst)
    (Computable.fst.comp (Computable.snd (β := ℕ × ℕ)))).option_getD (.const [])
  have output := (computable_out U).comp p (Computable.snd.comp .fst)
  have test := Primrec.eq.decide.to_comp.comp (Computable.encode.comp x)
    (Computable.encode.comp (Primrec.list_take.to_comp.comp (Computable.list_length.comp x) output))
  have count := (Computable.list_length.comp words).nat_rec (.const 0)
    (Computable.to₂ (test.cond (Computable.succ.comp (Computable.snd.comp .snd))
      (Computable.snd.comp .snd)))
  refine count.of_eq ?_
  rintro ⟨x, n⟩
  let l := wordsOfLength (α := Bool) n
  let pass := passes U x n
  have eq (k : ℕ) (h : k ≤ l.length) :
      Nat.rec (motive := fun _ => ℕ) 0
        (fun i c => bif pass (l[i]?.getD []) then c.succ else c) k =
      ((l.take k).filter pass).length := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem h, List.filter_append, List.length_append]
      simp only [List.getElem?_eq_getElem h, Option.getD_some, ih (Nat.le_of_succ_le h),
        List.filter_singleton]
      cases pass l[k] <;> rfl
  have e := eq l.length le_rfl
  rw [List.take_length] at e
  exact e

private def stage (x : List X) (n : ℕ) : Set (ℕ → Bool) :=
  ⋃ p ∈ (accepted U x n).toFinset, cyl p

private theorem mem_stage (x : List X) (n : ℕ) (ω : ℕ → Bool) :
    ω ∈ stage U x n ↔ x <+: out U (Stream'.take n (asStream ω)) n := by
  rw [stage, mem_iUnion₂]
  constructor
  · rintro ⟨p, hp, hω⟩
    obtain ⟨rfl, h⟩ := (mem_accepted U).mp hp
    exact (congrArg (fun q => x <+: out U q p.length) (mem_cyl.mp hω)) ▸ h
  · intro h
    exact ⟨_, (mem_accepted U).mpr ⟨Stream'.length_take _ _, h⟩, mem_cyl.mpr (by simp)⟩

private theorem stage_mono (x : List X) : Monotone (stage U x) := by
  intro m n h ω hw
  rw [mem_stage] at hw ⊢
  exact (hw.trans (out_prefix_input U (Stream'.take_prefix_take_left _ n _ h) m)).trans
    (out_prefix_time U _ h)

private theorem stages_cover (x : List X) : ⋃ n, stage U x n = event U x := by
  ext ω
  rw [mem_iUnion, mem_event]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, n, (mem_stage U x n ω).mp hn⟩
  · rintro ⟨n, k, hk⟩
    refine ⟨max n k, (mem_stage U x _ ω).mpr ?_⟩
    exact (hk.trans (out_prefix_input U (Stream'.take_prefix_take_left _ _ _
      (le_max_left n k)) k)).trans (out_prefix_time U _ (le_max_right n k))

private theorem stage_mass (x : List X) (n : ℕ) :
    fair.real (stage U x n) = ((accepted U x n).length : ℝ) / 2 ^ n := by
  have hd : (↑(accepted U x n).toFinset : Set (List Bool)).PairwiseDisjoint cyl := by
    rw [pairwiseDisjoint_iff]
    rintro p hp q hq ⟨ω, hw, hw'⟩
    rw [mem_cyl.mp hw, mem_cyl.mp hw', ((mem_accepted U).mp hp).1,
      ((mem_accepted U).mp hq).1]
  rw [stage, measureReal_biUnion_finset hd (fun p _ => measurableSet_cyl p)]
  calc
    _ = ∑ _p ∈ (accepted U x n).toFinset, ((2 : ℝ)⁻¹) ^ n := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [fair_cyl, ((mem_accepted U).mp hp).1]
    _ = _ := by
      have hn : (accepted U x n).Nodup := (words_nodup n).filter _
      rw [Finset.sum_const, List.toFinset_card_of_nodup hn, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

/-- For each fixed machine there is a computable count, uniform in the query word and
stage, whose dyadic ratios are lower bounds tending to the prior. The count uses
`Cslib.Automata.EncodedDFA.primrec_wordsOfLength` for binary input enumeration. -/
public theorem exists_prior_approximation :
    ∃ count : List X → ℕ → ℕ, Computable₂ count ∧ ∀ x,
      (∀ n, (count x n : ℝ) / 2 ^ n ≤ prior U x) ∧
      Tendsto (fun n => (count x n : ℝ) / 2 ^ n) atTop (𝓝 (prior U x)) := by
  refine ⟨fun x n => (accepted U x n).length, computable_count U, fun x => ⟨?_, ?_⟩⟩
  · intro n
    rw [← stage_mass, prior, ← stages_cover]
    exact measureReal_mono (μ := fair) (subset_iUnion (stage U x) n)
  · have h := tendsto_measure_iUnion_atTop (μ := fair) (stage_mono U x)
    rw [stages_cover] at h
    exact ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h).congr'
      (Eventually.of_forall fun n => stage_mass U x n)

end Cslib.Solomonoff
