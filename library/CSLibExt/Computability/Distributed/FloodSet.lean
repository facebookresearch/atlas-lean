/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.CrashConsensus
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

set_option autoImplicit false

/-!
# FloodSet consensus in `f + 1` rounds

The FloodSet protocol (Lynch, *Distributed Algorithms*, Chapter 6, §6.2.1): every process holds the
set of values seen so far, broadcasts that whole set each round, and after `T` rounds decides the
minimum of its set (the standard variant deciding the minimum of the seen set under a linear
order, rather than Lynch's unique-element-if-singleton-else-default rule).

Why `f + 1` rounds suffice: with at most `f` crashes spread over `f + 1` rounds, some round is
clean, so any value held by a correct process reaches every correct process and all of them
decide the same minimum. `CrashProtocol.f_add_one_le_of_solves` shows `f + 1` rounds are
also necessary when there are at least `f + 2` processes and at least two values, so the bound is
tight in that setting: FloodSet meets the lower bound exactly there, while fewer processes can
suffice with fewer rounds.

## Main results

* `floodSet`: the FloodSet protocol as a `CrashProtocol`.
* `floodSet_solves`: `floodSet` solves consensus in `f + 1` rounds with up to `f` crashes.

## References

* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 6, §6.2.1.
* M. K. Aguilera and S. Toueg, *A simple bivalency proof that t-resilient consensus requires
  t + 1 rounds*, Information Processing Letters.
-/

@[expose] public section

namespace Cslib.Distributed.CrashConsensus

/-- The FloodSet protocol on a finite process type with linearly ordered values (minimum-rule
variant): the state pairs the input with the seen set; each round broadcasts the seen set; the
decision is the minimum of the seen set together with the own input (on reachable states the own
input is always in the seen set, so this is the minimum seen value; carrying the input keeps
`decide` total). -/
def floodSet (G V : Type*) [Fintype G] [DecidableEq V] [LinearOrder V] :
    CrashProtocol G V (V × Finset V) (Finset V) where
  init _i v := (v, {v})
  send _r _j s _i := s.2
  recv _r _i s msg := (s.1, s.2 ∪ Finset.biUnion Finset.univ (fun j => (msg j).getD ∅))
  decide _i s := (insert s.1 s.2).min' ⟨s.1, by simp⟩

private def _fs_live (G : Type*) (π : CrashPattern G) (r : ℕ) (j : G) :
    Bool :=
  match π j with
  | none => true
  | some (ρ, _) => decide (r < ρ)

private theorem _fs_getD_if (V : Type*) (c : Bool) (a : Finset V) :
    (if c then some a else none).getD ∅ = if c then a else ∅ := by
  cases c <;> simp

private theorem _fs_succ_eq (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r : ℕ) (i : G) :
    ((floodSet G V).state x π (r + 1) i).2 =
      ((floodSet G V).state x π r i).2 ∪ Finset.biUnion Finset.univ
        (fun j => if π.delivers r j i then
          ((floodSet G V).state x π r j).2 else ∅) := by
  have hrfl : ((floodSet G V).state x π (r + 1) i).2 =
      ((floodSet G V).state x π r i).2 ∪ Finset.biUnion Finset.univ
        (fun j => (if π.delivers r j i then
          some (((floodSet G V).state x π r j).2) else none).getD ∅) := rfl
  rw [hrfl]
  simp only [_fs_getD_if]

private theorem _fs_mem_succ (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r : ℕ) (i : G) (v : V) :
    v ∈ ((floodSet G V).state x π (r + 1) i).2 ↔
      v ∈ ((floodSet G V).state x π r i).2 ∨
        ∃ j, π.delivers r j i = true ∧
          v ∈ ((floodSet G V).state x π r j).2 := by
  rw [_fs_succ_eq]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  by_cases hd : π.delivers r j i = true <;> simp [hd]

private theorem _fs_fst (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r : ℕ) (i : G) : ((floodSet G V).state x π r i).1 = x i := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

private theorem _fs_mono (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r : ℕ) (i : G) : ((floodSet G V).state x π r i).2 ⊆
      ((floodSet G V).state x π (r + 1) i).2 := by
  rw [_fs_succ_eq]
  exact Finset.subset_union_left

private theorem _fs_mono_le (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r T : ℕ) (hle : r ≤ T) (i : G) :
    ((floodSet G V).state x π r i).2 ⊆
      ((floodSet G V).state x π T i).2 := by
  induction T, hle using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ T _ ih => exact ih.trans (_fs_mono G V x π T i)

private theorem _fs_mem_init (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r : ℕ) (i : G) : x i ∈ ((floodSet G V).state x π r i).2 := by
  induction r with
  | zero => exact Finset.mem_singleton_self (x i)
  | succ r ih => exact _fs_mono G V x π r i ih

private theorem _fs_subset_image (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r : ℕ) (i : G) : ((floodSet G V).state x π r i).2 ⊆
      Finset.image x Finset.univ := by
  have hall : ∀ (r : ℕ) (i : G),
      ((floodSet G V).state x π r i).2 ⊆ Finset.image x Finset.univ := by
    intro r
    induction r with
    | zero =>
      intro i v hv
      have hv' : v ∈ ({x i} : Finset V) := hv
      rw [Finset.mem_singleton] at hv'
      subst hv'
      exact Finset.mem_image_of_mem x (Finset.mem_univ i)
    | succ r ih =>
      intro i v hv
      rw [_fs_mem_succ] at hv
      cases hv with
      | inl h => exact ih i h
      | inr h =>
        obtain ⟨j, _, hj⟩ := h
        exact ih j hj
  exact hall r i

private theorem _fs_delivers_eq_live (G : Type*) [DecidableEq G]
    (π : CrashPattern G) (r : ℕ)
    (hclean : ∀ (j : G) (D : Finset G), π j ≠ some (r, D)) (j i : G) :
    π.delivers r j i = _fs_live G π r j := by
  cases hπ : π j with
  | none =>
    have d1 : π.delivers r j i = true :=
      CrashPattern.delivers_of_eq_none hπ r i
    have d2 : _fs_live G π r j = true := by
      unfold _fs_live
      rw [hπ]
    rw [d1, d2]
  | some p =>
    obtain ⟨ρ, D⟩ := p
    have hne : r ≠ ρ := by
      intro he
      subst he
      exact hclean j D hπ
    unfold CrashPattern.delivers _fs_live
    rw [hπ]
    show (decide (r < ρ) || (decide (r = ρ) && decide (i ∈ D))) =
      decide (r < ρ)
    simp [hne]

private theorem _fs_live_of_none (G : Type*) (π : CrashPattern G) (r : ℕ)
    (i : G) (hi : π i = none) : _fs_live G π r i = true := by
  unfold _fs_live
  rw [hi]

private theorem _fs_clean_round (G : Type*) [DecidableEq G] [Fintype G]
    (π : CrashPattern G) (f : ℕ) (hcard : π.faulty.card ≤ f) :
    ∃ r < f + 1, ∀ (j : G) (D : Finset G), π j ≠ some (r, D) := by
  set c := (π.faulty.image
    (fun j => ((π j).map Prod.fst).getD 0)).card with hcdef
  have hscard : c ≤ f := Finset.card_image_le.trans hcard
  have hlt : c < (Finset.range (f + 1)).card := by
    rw [Finset.card_range]
    omega
  have hex : ∃ r ∈ Finset.range (f + 1), r ∉ π.faulty.image
      (fun j => ((π j).map Prod.fst).getD 0) := by
    by_contra hcon
    have hsub : Finset.range (f + 1) ⊆ π.faulty.image
        (fun j => ((π j).map Prod.fst).getD 0) := by
      intro r hr
      by_contra hrns
      exact hcon ⟨r, hr, hrns⟩
    have hle := Finset.card_le_card hsub
    rw [← hcdef] at hle
    omega
  obtain ⟨r, hrmem, hrns⟩ := hex
  rw [Finset.mem_range] at hrmem
  refine ⟨r, hrmem, fun j D hj => ?_⟩
  have hmem : j ∈ π.faulty := by
    show j ∈ Finset.univ.filter (fun j => (π j).isSome)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    show (π j).isSome = true
    rw [hj]
    rfl
  have hrho : (fun j => ((π j).map Prod.fst).getD 0) j = r := by
    show ((π j).map Prod.fst).getD 0 = r
    rw [hj]
    rfl
  exact hrns (Finset.mem_image.mpr ⟨j, hmem, hrho⟩)

private theorem _fs_collapse_base (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r : ℕ) (hclean : ∀ (j : G) (D : Finset G), π j ≠ some (r, D))
    (i : G) (hi : π i = none) :
    ((floodSet G V).state x π (r + 1) i).2 =
      Finset.biUnion Finset.univ (fun j =>
        if _fs_live G π r j then
          ((floodSet G V).state x π r j).2 else ∅) := by
  have hdel : ∀ j k, π.delivers r j k = _fs_live G π r j :=
    _fs_delivers_eq_live G π r hclean
  have hlive : _fs_live G π r i = true := _fs_live_of_none G π r i hi
  rw [_fs_succ_eq]
  simp only [hdel]
  apply Finset.union_eq_right.mpr
  intro v hv
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
  simpa [hlive] using hv

private theorem _fs_collapse_sub (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r : ℕ) (hclean : ∀ (j : G) (D : Finset G), π j ≠ some (r, D)) :
    ∀ (T : ℕ), r + 1 ≤ T → ∀ (j : G), _fs_live G π r j = true →
      ((floodSet G V).state x π T j).2 ⊆ Finset.biUnion Finset.univ
        (fun k => if _fs_live G π r k then
          ((floodSet G V).state x π r k).2 else ∅) := by
  intro T hle
  induction T, hle using Nat.le_induction with
  | base =>
    intro j hj v hv
    rw [_fs_mem_succ] at hv
    cases hv with
    | inl h =>
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      simpa [hj] using h
    | inr h =>
      obtain ⟨k, hdel, hvk⟩ := h
      have hlk : _fs_live G π r k = true := by
        rw [← _fs_delivers_eq_live G π r hclean k j]
        exact hdel
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
      simpa [hlk] using hvk
  | succ T hle ih =>
    intro j hj v hv
    rw [_fs_mem_succ] at hv
    cases hv with
    | inl h => exact ih j hj h
    | inr h =>
      obtain ⟨k, hdel, hvk⟩ := h
      by_cases hlk : _fs_live G π r k = true
      · exact ih k hlk hvk
      · cases hπk : π k with
        | none =>
          have hcon : _fs_live G π r k = true := by
            unfold _fs_live
            rw [hπk]
          exact absurd hcon hlk
        | some p =>
          obtain ⟨ρ, D⟩ := p
          have hlive_eq : _fs_live G π r k = decide (r < ρ) := by
            unfold _fs_live
            rw [hπk]
          have hnr : ¬ r < ρ := by
            intro hlt
            exact hlk (by rw [hlive_eq]; simp [hlt])
          have hfalse : π.delivers T k j = false := by
            unfold CrashPattern.delivers
            rw [hπk]
            show (decide (T < ρ) ||
              (decide (T = ρ) && decide (j ∈ D))) = false
            have h1 : ¬ T < ρ := by omega
            have h2 : ¬ T = ρ := by omega
            simp [h1, h2]
          rw [hfalse] at hdel
          simp at hdel

private theorem _fs_collapse (G V : Type*) [DecidableEq G] [Fintype G]
    [DecidableEq V] [LinearOrder V] (x : G → V) (π : CrashPattern G)
    (r T : ℕ) (hclean : ∀ (j : G) (D : Finset G), π j ≠ some (r, D))
    (hle : r + 1 ≤ T) :
    ∃ U : Finset V, (∀ i, π i = none →
        ((floodSet G V).state x π T i).2 = U) ∧
      U ⊆ Finset.image x Finset.univ ∧ ∀ i, π i = none → x i ∈ U := by
  refine ⟨Finset.biUnion Finset.univ (fun j =>
    if _fs_live G π r j then
      ((floodSet G V).state x π r j).2 else ∅), ?_, ?_, ?_⟩
  · intro i hi
    apply le_antisymm
    · exact _fs_collapse_sub G V x π r hclean T hle i
        (_fs_live_of_none G π r i hi)
    · have hbase := _fs_collapse_base G V x π r hclean i hi
      rw [← hbase]
      exact _fs_mono_le G V x π (r + 1) T hle i
  · intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨j, _, hjv⟩ := hv
    cases hlj : _fs_live G π r j with
    | true =>
      have hmem : v ∈ (if _fs_live G π r j then
          ((floodSet G V).state x π r j).2 else ∅) ↔
          v ∈ ((floodSet G V).state x π r j).2 := by simp [hlj]
      exact _fs_subset_image G V x π r j (hmem.mp hjv)
    | false =>
      simp [hlj] at hjv
  · intro i hi
    have hbase := _fs_collapse_base G V x π r hclean i hi
    rw [← hbase]
    exact _fs_mem_init G V x π (r + 1) i

/-- For a finite process type and linearly ordered values, with at most `f` crashes, any two correct processes agree after `f + 1` synchronous rounds, and each correct process decides some process's input. -/
theorem floodSet_solves (G V : Type*) [DecidableEq G] [Fintype G] [DecidableEq V]
    [LinearOrder V] (f : ℕ) : (floodSet G V).Solves f (f + 1) := by
  intro x π hcard
  by_cases hex : ∃ i, π i = none
  · obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨r, hrlt, hclean⟩ := _fs_clean_round G π f hcard
    have hle : r + 1 ≤ f + 1 := by omega
    obtain ⟨U, hUeq, hUimg, hUmem⟩ :=
      _fs_collapse G V x π r (f + 1) hclean hle
    have hUne : U.Nonempty := ⟨x i₀, hUmem i₀ hi₀⟩
    have hdec : ∀ i, π i = none →
        (floodSet G V).decision x π (f + 1) i = U.min' hUne := by
      intro i hi
      have hST : ((floodSet G V).state x π (f + 1) i).2 = U := hUeq i hi
      have hfst : ((floodSet G V).state x π (f + 1) i).1 = x i :=
        _fs_fst G V x π (f + 1) i
      have hmem : x i ∈ U := hUmem i hi
      show (floodSet G V).decide i
        ((floodSet G V).state x π (f + 1) i) = U.min' hUne
      show (insert ((floodSet G V).state x π (f + 1) i).1
        (((floodSet G V).state x π (f + 1) i).2)).min'
          ⟨_, Finset.mem_insert_self _ _⟩ = U.min' hUne
      have hset : insert ((floodSet G V).state x π (f + 1) i).1
          (((floodSet G V).state x π (f + 1) i).2) = U := by
        rw [hfst, hST, Finset.insert_eq_of_mem hmem]
      subst hset
      rfl
    refine ⟨fun i j hi hj => ?_, fun i hi => ?_⟩
    · rw [hdec i hi, hdec j hj]
    · rw [hdec i hi]
      have hmin : U.min' hUne ∈ U := Finset.min'_mem U hUne
      have himg := hUimg hmin
      rw [Finset.mem_image] at himg
      obtain ⟨j, _, hxj⟩ := himg
      exact ⟨j, hxj⟩
  · have hex' : ∀ i, π i ≠ none := fun i hi => hex ⟨i, hi⟩
    exact ⟨fun i _ hi _ => absurd hi (hex' i),
      fun i hi => absurd hi (hex' i)⟩

end Cslib.Distributed.CrashConsensus

end
