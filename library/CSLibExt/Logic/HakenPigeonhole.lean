/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.RelativizedPigeonhole
public import CSLibExt.Logics.Propositional.CNF.ResolutionSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Haken's lower bound for the pigeonhole principle

This module proves
`Cslib.Logic.LegacyPL.Pigeonhole.exists_exponential_resolution_lower_bound`: every resolution
refutation of the ordinary pigeonhole formula for `n + 1` pigeons and `n` holes has at least
`2 ^ (c * n)` clauses, for a fixed constant `c > 0`.

The proof follows the critical-assignment argument of Beame and Pitassi. A critical assignment
matches all pigeons but one to distinct holes. For a partial matching `P` of pigeons to holes, a
set `S` of pigeons *forces* a clause when every critical assignment extending `P` whose missing
pigeon lies outside `S` satisfies the clause. Axioms are forced by at most one pigeon, forcing is
subadditive under resolution, and the empty clause is forced by no small set, so some clause of a
refutation is forced by a set of size between `T` and `2 T` but by none of size at most `T`. A
swapping argument shows that such a clause has at least `2 T ^ 2` monotone pigeon-hole pairs and
that `P` meets none of them. A greedy choice of `P` meets every clause with that many monotone
pairs unless the refutation is exponentially long.

Source: J. Nordström, *Computability and Complexity 2022/23*, Lecture 20 scribe notes
(scribe S. F. de Rezende), Theorem 2.1.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.Pigeonhole

/-- The ordinary pigeonhole CNF for `n + 1` pigeons and `n` holes, with one positive
placement clause per pigeon and one negative exclusion clause per hole and distinct pair
of pigeons. Indices start at zero. -/
def formula (n : ℕ) : CNF :=
  RelativizedPigeonhole.placements (n + 1) n ++ RelativizedPigeonhole.separateP (n + 1) n

section Helpers

open RelativizedPigeonhole

/-- The assignment induced by a partial map from pigeons to holes. -/
private def asg (g : ℕ → Option ℕ) (v : ℕ) : Bool :=
  decide (v.unpair.1 = 0 ∧ g v.unpair.2.unpair.1 = some v.unpair.2.unpair.2)

private theorem asg_pVar (g : ℕ → Option ℕ) (i l : ℕ) :
    asg g (pVar i l) = decide (g i = some l) := by
  simp [asg, pVar, var, Nat.unpair_pair]

private theorem asg_cases {g g' : ℕ → Option ℕ} {v : ℕ} (h : asg g' v ≠ asg g v) :
    ∃ x y, v = pVar x y := by
  by_cases h0 : v.unpair.1 = 0
  · refine ⟨v.unpair.2.unpair.1, v.unpair.2.unpair.2, ?_⟩
    have h1 := Nat.pair_unpair v
    have h2 := Nat.pair_unpair v.unpair.2
    simp only [pVar, var]
    rw [h2, ← h0, h1]
  · simp [asg, h0] at h

/-- `g` is a critical assignment with missing pigeon `k` that extends the partial matching `P`. -/
private def Crit (n : ℕ) (P : Finset (ℕ × ℕ)) (k : ℕ) (g : ℕ → Option ℕ) : Prop :=
  k ≤ n ∧ g k = none ∧ (∀ i ≤ n, i ≠ k → ∃ l < n, g i = some l) ∧
    (∀ i ≤ n, ∀ i' ≤ n, ∀ l, g i = some l → g i' = some l → i = i') ∧
    ∀ p ∈ P, g p.1 = some p.2

/-- The pigeon set `S` forces the clause `C` relative to the partial matching `P`. -/
private def Forces (n : ℕ) (P : Finset (ℕ × ℕ)) (S : Finset ℕ) (C : CNFClause) : Prop :=
  ∀ k g, Crit n P k g → k ∉ S → C.Satisfies (asg g)

/-- A partial matching of pigeons `≤ n` to holes `< n`. -/
private def IsMatching (n : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, p.1 ≤ n ∧ p.2 < n) ∧ Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧
    Set.InjOn Prod.snd (P : Set (ℕ × ℕ))

/-- The pigeons left unmatched by `P`. -/
private def free (n : ℕ) (P : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun x => x ∉ P.image Prod.fst)

open Classical in
/-- The monotone pigeon-hole pairs of a clause. -/
private noncomputable def mono (n : ℕ) (C : CNFClause) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range n).filter (fun p =>
    (pVar p.1 p.2, true) ∈ C ∨ ∃ j ∈ Finset.range (n + 1), j ≠ p.1 ∧ (pVar j p.2, false) ∈ C)

private theorem mem_image_fst {P : Finset (ℕ × ℕ)} {x : ℕ} :
    x ∈ P.image Prod.fst ↔ ∃ l, (x, l) ∈ P := by
  simp

private theorem mem_image_snd {P : Finset (ℕ × ℕ)} {y : ℕ} :
    y ∈ P.image Prod.snd ↔ ∃ a, (a, y) ∈ P := by
  simp

private theorem mem_free {n : ℕ} {P : Finset (ℕ × ℕ)} {x : ℕ} :
    x ∈ free n P ↔ x ≤ n ∧ ∀ l, (x, l) ∉ P := by
  simp [free]

private theorem card_le_of_isMatching {n : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsMatching n P) :
    P.card ≤ n := by
  have hsub : P.image Prod.snd ⊆ Finset.range n := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    simpa using (hP.1 p hp).2
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hP.2.2, Finset.card_range] at this

private theorem card_free {n : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsMatching n P) :
    (free n P).card = n + 1 - P.card := by
  have hsub : P.image Prod.fst ⊆ Finset.range (n + 1) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    simpa [Nat.lt_succ_iff] using (hP.1 p hp).1
  have : free n P = Finset.range (n + 1) \ P.image Prod.fst := by
    ext x
    simp only [free, Finset.mem_filter, Finset.mem_sdiff]
  rw [this, Finset.card_sdiff_of_subset hsub, Finset.card_range,
    Finset.card_image_of_injOn hP.2.1]

/-- Every free pigeon is the missing pigeon of some critical assignment extending `P`. -/
private theorem exists_crit {n : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsMatching n P) {k : ℕ}
    (hk : k ∈ free n P) : ∃ g, Crit n P k g := by
  classical
  set R' := (free n P).erase k with hR'def
  set H := (Finset.range n).filter (fun y => y ∉ P.image Prod.snd) with hHdef
  have hPn := card_le_of_isMatching hP
  have hcard : R'.card = H.card := by
    have hsub : P.image Prod.snd ⊆ Finset.range n := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      simpa using (hP.1 p hp).2
    have hH : H = Finset.range n \ P.image Prod.snd := by
      ext y
      simp only [H, Finset.mem_filter, Finset.mem_sdiff]
    rw [Finset.card_erase_of_mem hk, card_free hP, hH, Finset.card_sdiff_of_subset hsub,
      Finset.card_range, Finset.card_image_of_injOn hP.2.2]
    omega
  let e := Finset.equivOfCardEq hcard
  let g : ℕ → Option ℕ := fun x =>
    if hx : x ∈ R' then some (e ⟨x, hx⟩ : ℕ)
    else if h : ∃ l, (x, l) ∈ P then some h.choose else none
  have hgR : ∀ x (hx : x ∈ R'), g x = some (e ⟨x, hx⟩ : ℕ) := fun x hx => dite_eq_left hx
  have hgP : ∀ x l, (x, l) ∈ P → g x = some l := by
    intro x l hxl
    have hx : x ∉ R' := by
      intro hx
      exact (mem_free.1 (Finset.mem_of_mem_erase hx)).2 l hxl
    have hex : ∃ l, (x, l) ∈ P := ⟨l, hxl⟩
    have hc := hex.choose_spec
    have heq : ((x, hex.choose) : ℕ × ℕ) = (x, l) := hP.2.1 hc hxl rfl
    simp only [g, dite_eq_right hx, dite_eq_left hex]
    rw [show hex.choose = l from (Prod.ext_iff.1 heq).2]
  have hkR : k ∉ R' := Finset.notMem_erase k _
  have hkP : ∀ l, (k, l) ∉ P := (mem_free.1 hk).2
  have hgk : g k = none := by
    have : ¬ ∃ l, (k, l) ∈ P := fun ⟨l, hl⟩ => hkP l hl
    simp only [g, dite_eq_right hkR, dite_eq_right this]
  have hmemR : ∀ x, x ≤ n → x ≠ k → (∀ l, (x, l) ∉ P) → x ∈ R' := by
    intro x hx hxk hxP
    exact Finset.mem_erase.2 ⟨hxk, mem_free.2 ⟨hx, hxP⟩⟩
  have heH : ∀ x (hx : x ∈ R'), (e ⟨x, hx⟩ : ℕ) < n ∧ ∀ a, (a, (e ⟨x, hx⟩ : ℕ)) ∉ P := by
    intro x hx
    have := (e ⟨x, hx⟩).2
    simp only [H, Finset.mem_filter, Finset.mem_range, mem_image_snd, not_exists] at this
    exact this
  have hRP : ∀ x (hx : x ∈ R') l, (x, l) ∉ P := by
    intro x hx l hl
    exact (mem_free.1 (Finset.mem_of_mem_erase hx)).2 l hl
  refine ⟨g, (mem_free.1 hk).1, hgk, ?_, ?_, ?_⟩
  · intro i hi hik
    by_cases hiP : ∃ l, (i, l) ∈ P
    · obtain ⟨l, hl⟩ := hiP
      exact ⟨l, (hP.1 _ hl).2, hgP i l hl⟩
    · have hiR : i ∈ R' := hmemR i hi hik (fun l hl => hiP ⟨l, hl⟩)
      exact ⟨_, (heH i hiR).1, hgR i hiR⟩
  · intro i _ i' _ l h1 h2
    by_cases hiR : i ∈ R'
    · by_cases hiR' : i' ∈ R'
      · rw [hgR i hiR] at h1
        rw [hgR i' hiR'] at h2
        have : e ⟨i, hiR⟩ = e ⟨i', hiR'⟩ := Subtype.ext (by
          rw [Option.some_inj] at h1 h2
          rw [h1, h2])
        exact congrArg Subtype.val (e.injective this)
      · have hiP' : ∃ l, (i', l) ∈ P := by
          by_contra hcon
          have : g i' = none := by
            simp only [g, dite_eq_right hiR', dite_eq_right hcon]
          rw [this] at h2
          simp at h2
        obtain ⟨l', hl'⟩ := hiP'
        rw [hgP i' l' hl', Option.some_inj] at h2
        rw [hgR i hiR, Option.some_inj] at h1
        rw [h2, ← h1] at hl'
        exact absurd hl' ((heH i hiR).2 i')
    · have hiP : ∃ l, (i, l) ∈ P := by
        by_contra hcon
        have : g i = none := by
          simp only [g, dite_eq_right hiR, dite_eq_right hcon]
        rw [this] at h1
        simp at h1
      obtain ⟨m, hm⟩ := hiP
      rw [hgP i m hm, Option.some_inj] at h1
      subst h1
      by_cases hiR' : i' ∈ R'
      · rw [hgR i' hiR', Option.some_inj] at h2
        rw [← h2] at hm
        exact absurd hm ((heH i' hiR').2 i)
      · have hiP' : ∃ l, (i', l) ∈ P := by
          by_contra hcon
          have : g i' = none := by
            simp only [g, dite_eq_right hiR', dite_eq_right hcon]
          rw [this] at h2
          simp at h2
        obtain ⟨m', hm'⟩ := hiP'
        rw [hgP i' m' hm', Option.some_inj] at h2
        subst h2
        have := hP.2.2 hm hm' rfl
        exact (Prod.ext_iff.1 this).1
  · intro p hp
    exact hgP p.1 p.2 hp

private theorem forces_mono {n : ℕ} {P : Finset (ℕ × ℕ)} {S S' : Finset ℕ} {C : CNFClause}
    (hSS' : S ⊆ S') (h : Forces n P S C) : Forces n P S' C :=
  fun k g hc hk => h k g hc (fun hkS => hk (hSS' hkS))

private theorem forces_resolvent {n : ℕ} {P : Finset (ℕ × ℕ)} {S₁ S₂ : Finset ℕ}
    {C₁ C₂ : CNFClause} (x : ℕ) (h₁ : Forces n P S₁ C₁) (h₂ : Forces n P S₂ C₂) :
    Forces n P (S₁ ∪ S₂) (CNFClause.resolvent x C₁ C₂) := by
  intro k g hc hk
  exact CNFClause.satisfies_resolvent
    (forces_mono Finset.subset_union_left h₁ k g hc hk)
    (forces_mono Finset.subset_union_right h₂ k g hc hk)

private theorem forces_input {n : ℕ} {P : Finset (ℕ × ℕ)} {C : CNFClause}
    (hC : C ∈ formula n) : ∃ S : Finset ℕ, S.card ≤ 1 ∧ Forces n P S C := by
  simp only [formula, List.mem_append] at hC
  rcases hC with hC | hC
  · simp only [placements, List.mem_map, List.mem_finRange, true_and] at hC
    obtain ⟨u, rfl⟩ := hC
    refine ⟨{(u : ℕ)}, by simp, ?_⟩
    intro k g hc hk
    have huk : (u : ℕ) ≠ k := fun h => hk (by simp [h])
    obtain ⟨l, hl, hgl⟩ := hc.2.2.1 u (Nat.lt_succ_iff.1 u.2) huk
    refine ⟨(pVar u l, true), ?_, ?_⟩
    · simp only [rowP, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨l, hl⟩, rfl⟩
    · simp [CNFLiteral.Satisfies, asg_pVar, hgl]
  · simp only [separateP, List.mem_flatMap] at hC
    obtain ⟨⟨u, u'⟩, hmem, hC⟩ := hC
    simp only [List.mem_map, List.mem_finRange, true_and] at hC
    obtain ⟨v, rfl⟩ := hC
    rw [(List.nodup_finRange _).mem_offDiag] at hmem
    have huu' : (u : ℕ) ≠ u' := fun h => hmem.2.2 (Fin.ext h)
    refine ⟨∅, by simp, ?_⟩
    intro k g hc _
    by_cases hgu : g u = some v
    · refine ⟨(pVar u' v, false), by simp, ?_⟩
      simp only [CNFLiteral.Satisfies, asg_pVar, decide_eq_false_iff_not]
      intro hgu'
      exact huu' (hc.2.2.2.1 u (Nat.lt_succ_iff.1 u.2) u' (Nat.lt_succ_iff.1 u'.2) v hgu hgu')
    · refine ⟨(pVar u v, false), by simp, ?_⟩
      simp only [CNFLiteral.Satisfies, asg_pVar, decide_eq_false_iff_not]
      exact hgu

/-- Either every clause is forced by at most `T` pigeons, or some clause is forced by at most
`2 T` pigeons but by no set of at most `T` pigeons. -/
private theorem descent {n : ℕ} {P : Finset (ℕ × ℕ)} {T : ℕ} (hT : 1 ≤ T)
    {l : List CNFClause} (h : CNF.DAGDerivation (formula n) l) :
    (∀ C ∈ l, ∃ S : Finset ℕ, S.card ≤ T ∧ Forces n P S C) ∨
      ∃ C ∈ l, (∃ S : Finset ℕ, S.card ≤ 2 * T ∧ Forces n P S C) ∧
        ∀ S : Finset ℕ, S.card ≤ T → ¬ Forces n P S C := by
  induction h with
  | nil => left; simp
  | @snoc l C _ hC ih =>
    rcases ih with ih | ⟨C', hC', h1, h2⟩
    · have hC2 : ∃ S : Finset ℕ, S.card ≤ 2 * T ∧ Forces n P S C := by
        rcases hC with hinput | ⟨x, C₁, C₂, h₁, h₂, -, -, rfl⟩
        · obtain ⟨S, hS, hF⟩ := forces_input (P := P) hinput
          exact ⟨S, by omega, hF⟩
        · obtain ⟨S₁, hS₁, hF₁⟩ := ih C₁ h₁
          obtain ⟨S₂, hS₂, hF₂⟩ := ih C₂ h₂
          exact ⟨S₁ ∪ S₂, (Finset.card_union_le _ _).trans (by omega),
            forces_resolvent x hF₁ hF₂⟩
      by_cases hT' : ∃ S : Finset ℕ, S.card ≤ T ∧ Forces n P S C
      · left
        intro D hD
        simp only [List.mem_append, List.mem_singleton] at hD
        rcases hD with hD | rfl
        · exact ih D hD
        · exact hT'
      · right
        exact ⟨C, by simp, hC2, fun S hS hF => hT' ⟨S, hS, hF⟩⟩
    · right
      exact ⟨C', by simp [hC'], h1, h2⟩

private theorem exists_minimal_forces {n : ℕ} {P : Finset (ℕ × ℕ)} {C : CNFClause} :
    ∀ S : Finset ℕ, Forces n P S C →
      ∃ S' ⊆ S, Forces n P S' C ∧ ∀ i ∈ S', ¬ Forces n P (S'.erase i) C := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    by_cases h : ∃ i ∈ S, Forces n P (S.erase i) C
    · obtain ⟨i, hi, hF⟩ := h
      obtain ⟨S', hS', hF', hmin⟩ := ih (S.erase i) (Finset.erase_ssubset hi) hF
      exact ⟨S', hS'.trans (Finset.erase_subset _ _), hF', hmin⟩
    · simp only [not_exists, not_and] at h
      exact ⟨S, subset_rfl, hS, h⟩

private theorem forces_empty_of_hit {n : ℕ} {P : Finset (ℕ × ℕ)} {C : CNFClause}
    (hP : IsMatching n P) {p : ℕ × ℕ} (hm : p ∈ mono n C) (hp : p ∈ P) :
    Forces n P ∅ C := by
  intro k g hc _
  have hgp := hc.2.2.2.2 p hp
  simp only [mono, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm
  rcases hm.2 with hpos | ⟨j, hj, hji, hneg⟩
  · exact ⟨_, hpos, by simp [CNFLiteral.Satisfies, asg_pVar, hgp]⟩
  · refine ⟨_, hneg, ?_⟩
    simp only [CNFLiteral.Satisfies, asg_pVar, decide_eq_false_iff_not]
    intro hj'
    exact hji (hc.2.2.2.1 j (by simpa [Nat.lt_succ_iff] using hj) p.1 (hP.1 p hp).1 p.2 hj' hgp)

/-- The swapping step: moving pigeon `i` into the hole of pigeon `j` changes a falsified clause
into a satisfied one, so the clause mentions `(i, l)` positively or `(j, l)` negatively. -/
private theorem swap_literal {n : ℕ} {P : Finset (ℕ × ℕ)} {S : Finset ℕ} {C : CNFClause}
    {i j l : ℕ} {g : ℕ → Option ℕ} (hS : Forces n P S C) (hc : Crit n P i g)
    (hsat : ¬ C.Satisfies (asg g)) (hjn : j ≤ n) (hjP : ∀ m, (j, m) ∉ P) (hjS : j ∉ S)
    (hji : j ≠ i) (hgj : g j = some l) :
    (pVar i l, true) ∈ C ∨ (pVar j l, false) ∈ C := by
  obtain ⟨hin, hgi, htot, hinj, hcons⟩ := hc
  have hln : l < n := by
    obtain ⟨l', hl', hgl'⟩ := htot j hjn hji
    rw [hgj, Option.some_inj] at hgl'
    rwa [hgl']
  let g' : ℕ → Option ℕ := fun x => if x = i then some l else if x = j then none else g x
  have hg'i : g' i = some l := by simp [g']
  have hg'j : g' j = none := by simp [g', hji]
  have hg'x : ∀ x, x ≠ i → x ≠ j → g' x = g x := by
    intro x hxi hxj
    simp [g', hxi, hxj]
  have hiP : ∀ m, (i, m) ∉ P := by
    intro m hm
    have := hcons _ hm
    rw [hgi] at this
    simp at this
  have hc' : Crit n P j g' := by
    refine ⟨hjn, hg'j, ?_, ?_, ?_⟩
    · intro x hx hxj
      by_cases hxi : x = i
      · subst hxi
        exact ⟨l, hln, hg'i⟩
      · rw [hg'x x hxi hxj]
        exact htot x hx hxi
    · intro x hx x' hx' m h1 h2
      by_cases hxi : x = i
      · by_cases hx'i : x' = i
        · rw [hxi, hx'i]
        · by_cases hx'j : x' = j
          · rw [hx'j, hg'j] at h2
            simp at h2
          · rw [hxi, hg'i] at h1
            rw [hg'x x' hx'i hx'j, ← h1] at h2
            exact absurd (hinj x' hx' j hjn l h2 hgj) hx'j
      · by_cases hxj : x = j
        · rw [hxj, hg'j] at h1
          simp at h1
        · rw [hg'x x hxi hxj] at h1
          by_cases hx'i : x' = i
          · rw [hx'i, hg'i] at h2
            rw [← h2] at h1
            exact absurd (hinj x hx j hjn l h1 hgj) hxj
          · by_cases hx'j : x' = j
            · rw [hx'j, hg'j] at h2
              simp at h2
            · rw [hg'x x' hx'i hx'j] at h2
              exact hinj x hx x' hx' m h1 h2
    · intro p hp
      have h1 : p.1 ≠ i := fun h => hiP p.2 (h ▸ hp)
      have h2 : p.1 ≠ j := fun h => hjP p.2 (h ▸ hp)
      rw [hg'x _ h1 h2]
      exact hcons p hp
  obtain ⟨⟨v, b⟩, hmem, hvb⟩ := hS j g' hc' hjS
  have hvb' : asg g v ≠ b := fun h => hsat ⟨(v, b), hmem, h⟩
  change asg g' v = b at hvb
  have hne : asg g' v ≠ asg g v := fun h => hvb' (h ▸ hvb)
  obtain ⟨x, y, rfl⟩ := asg_cases hne
  simp only [asg_pVar] at hvb hvb' hne
  by_cases hxi : x = i
  · subst hxi
    rw [hg'i] at hvb
    rw [hgi] at hvb'
    have hb : b = true := by
      cases b
      · exact (hvb' (by simp)).elim
      · rfl
    subst hb
    have hy : l = y := by
      by_contra h
      simp [h] at hvb
    subst hy
    exact Or.inl hmem
  · by_cases hxj : x = j
    · subst hxj
      rw [hg'j] at hvb
      rw [hgj] at hvb'
      have hb : b = false := by
        rw [← hvb]
        simp
      subst hb
      have hy : l = y := by
        by_contra h
        exact hvb' (by simp [h])
      subst hy
      exact Or.inr hmem
    · rw [hg'x x hxi hxj] at hne
      exact (hne rfl).elim

/-- The width bound: a minimally forced clause has many monotone pairs. -/
private theorem card_mono_ge {n : ℕ} {P : Finset (ℕ × ℕ)} {S : Finset ℕ} {C : CNFClause}
    (hS : Forces n P S C) (hmin : ∀ i ∈ S, ¬ Forces n P (S.erase i) C) :
    S.card * ((free n P).card - S.card) ≤ (mono n C).card := by
  classical
  have hfib : ∀ i ∈ S, ((free n P) \ S).card ≤
      (((mono n C).filter (fun p => p.1 ∈ S)).filter (fun p => p.1 = i)).card := by
    intro i hi
    have : ∃ g, Crit n P i g ∧ ¬ C.Satisfies (asg g) := by
      have h := hmin i hi
      simp only [Forces, not_forall] at h
      obtain ⟨k, g, hc, hk, hsat⟩ := h
      have hki : k = i := by
        by_contra hki
        exact hsat (hS k g hc (fun hkS => hk (Finset.mem_erase.2 ⟨hki, hkS⟩)))
      subst hki
      exact ⟨g, hc, hsat⟩
    obtain ⟨g, hc, hsat⟩ := this
    apply Finset.card_le_card_of_injOn (fun j => (i, (g j).getD 0))
    · intro j hj
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_free] at hj
      obtain ⟨⟨hjn, hjP⟩, hjS⟩ := hj
      have hji : j ≠ i := fun h => hjS (h ▸ hi)
      obtain ⟨l, hl, hgj⟩ := hc.2.2.1 j hjn hji
      have hlit := swap_literal hS hc hsat hjn hjP hjS hji hgj
      simp only [Finset.mem_coe, Finset.mem_filter, hgj, Option.getD_some, and_true]
      refine ⟨?_, hi⟩
      simp only [mono, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨Nat.lt_succ_of_le hc.1, hl⟩, ?_⟩
      rcases hlit with h | h
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_succ_of_le hjn, hji, h⟩
    · intro j hj j' hj' hjj'
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_free] at hj hj'
      have hji : j ≠ i := fun h => hj.2 (h ▸ hi)
      have hj'i : j' ≠ i := fun h => hj'.2 (h ▸ hi)
      obtain ⟨l, _, hgj⟩ := hc.2.2.1 j hj.1.1 hji
      obtain ⟨l', _, hgj'⟩ := hc.2.2.1 j' hj'.1.1 hj'i
      simp only [hgj, hgj', Option.getD_some, Prod.mk.injEq, true_and] at hjj'
      subst hjj'
      exact hc.2.2.2.1 j hj.1.1 j' hj'.1.1 l hgj hgj'
  have hsum : ∑ i ∈ S, (((mono n C).filter (fun p => p.1 ∈ S)).filter
      (fun p => p.1 = i)).card = ((mono n C).filter (fun p => p.1 ∈ S)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)]
    intro p hp
    exact (Finset.mem_filter.1 hp).2
  calc S.card * ((free n P).card - S.card)
      ≤ S.card * ((free n P) \ S).card :=
        Nat.mul_le_mul_left _ (Finset.le_card_sdiff _ _)
    _ = ∑ _i ∈ S, ((free n P) \ S).card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ S, (((mono n C).filter (fun p => p.1 ∈ S)).filter (fun p => p.1 = i)).card :=
        Finset.sum_le_sum hfib
    _ = ((mono n C).filter (fun p => p.1 ∈ S)).card := hsum
    _ ≤ (mono n C).card := Finset.card_filter_le _ _

/-- Some clause of a refutation has at least `2 T ^ 2` monotone pairs, none of them in `P`. -/
private theorem exists_wide_clause {n : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsMatching n P) {T : ℕ}
    (hT : 1 ≤ T) (hR : 3 * T ≤ (free n P).card) {l : List CNFClause}
    (h : CNF.DAGDerivation (formula n) l) (hnil : [] ∈ l) :
    ∃ C ∈ l, Disjoint (mono n C) P ∧ 2 * T ^ 2 ≤ (mono n C).card := by
  rcases descent (P := P) hT h with hall | ⟨C, hC, ⟨S, hS, hF⟩, hno⟩
  · exfalso
    obtain ⟨S, hS, hF⟩ := hall [] hnil
    obtain ⟨k, hk, hkS⟩ : ∃ k ∈ free n P, k ∉ S := by
      by_contra hcon
      have hsub : free n P ⊆ S := fun k hk => by
        by_contra h'
        exact hcon ⟨k, hk, h'⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨g, hg⟩ := exists_crit hP hk
    simpa using hF k g hg hkS
  · obtain ⟨S', hS'S, hF', hmin⟩ := exists_minimal_forces S hF
    refine ⟨C, hC, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro p hpm hpP
      exact hno ∅ (by simp) (forces_empty_of_hit hP hpm hpP)
    · have hcard := card_mono_ge hF' hmin
      have h1 : S'.card ≤ 2 * T := (Finset.card_le_card hS'S).trans hS
      have h2 : T < S'.card := by
        by_contra hlt
        exact hno S' (by omega) hF'
      obtain ⟨b, hb⟩ : ∃ b, S'.card + b = 2 * T := ⟨2 * T - S'.card, by omega⟩
      have hrs : T + b ≤ (free n P).card - S'.card := by omega
      have key : 2 * T ^ 2 ≤ S'.card * (T + b) := by nlinarith
      exact key.trans ((Nat.mul_le_mul_left _ hrs).trans hcard)

/-- The fat clauses of `Fs` that the partial matching `P` does not meet. -/
private noncomputable def bad (n W : ℕ) (Fs : Finset CNFClause) (P : Finset (ℕ × ℕ)) :
    Finset CNFClause :=
  Fs.filter (fun C => W ≤ (mono n C).card ∧ Disjoint (mono n C) P)

private theorem exists_popular {α β : Type*} (B : Finset α) (X : Finset β) (r : β → α → Prop)
    [∀ p C, Decidable (r p C)] (a : ℕ) (hB : B.Nonempty) (ha : 0 < a)
    (h : ∀ C ∈ B, a ≤ (X.filter (fun p => r p C)).card) :
    ∃ p ∈ X, B.card * a ≤ X.card * (B.filter (fun C => r p C)).card := by
  obtain ⟨C₀, hC₀⟩ := hB
  have hX : X.Nonempty := by
    have := h C₀ hC₀
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (lt_of_lt_of_le ha this)
    exact ⟨p, (Finset.mem_filter.1 hp).1⟩
  have hswap : ∑ p ∈ X, (B.filter (fun C => r p C)).card =
      ∑ C ∈ B, (X.filter (fun p => r p C)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : B.card * a ≤ ∑ p ∈ X, (B.filter (fun C => r p C)).card := by
    rw [hswap]
    have := Finset.card_nsmul_le_sum B (fun C => (X.filter (fun p => r p C)).card) a h
    simpa [smul_eq_mul] using this
  apply Finset.exists_le_of_sum_le hX
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ hlow

private theorem greedy_step {n W a : ℕ} {Fs : Finset CNFClause} {P : Finset (ℕ × ℕ)}
    (hP : IsMatching n P) (ha : 0 < a) (hW : a + P.card * (2 * n + 1) ≤ W)
    (hna : n * (n + 1) ≤ 50 * a) :
    ∃ P', IsMatching n P' ∧ P'.card ≤ P.card + 1 ∧
      50 * (bad n W Fs P').card ≤ 49 * (bad n W Fs P).card := by
  classical
  by_cases hB : (bad n W Fs P).Nonempty
  swap
  · refine ⟨P, hP, Nat.le_succ _, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.1 hB]
    simp
  set U := Finset.range (n + 1) ×ˢ Finset.range n with hU
  let av : ℕ × ℕ → Prop := fun p => p.1 ∉ P.image Prod.fst ∧ p.2 ∉ P.image Prod.snd
  set X := U.filter av with hX
  have hmonoU : ∀ C, mono n C ⊆ U := by
    intro C p hp
    simp only [mono, Finset.mem_filter] at hp
    exact hp.1
  have hcov : ∀ C ∈ bad n W Fs P, a ≤ (X.filter (fun p => p ∈ mono n C)).card := by
    intro C hC
    have hCW := (Finset.mem_filter.1 hC).2.1
    have hsub : mono n C ⊆ X.filter (fun p => p ∈ mono n C) ∪
        (U.filter (fun p => p.1 ∈ P.image Prod.fst) ∪
          U.filter (fun p => p.2 ∈ P.image Prod.snd)) := by
      intro p hp
      have hpU := hmonoU C hp
      by_cases h1 : p.1 ∈ P.image Prod.fst
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpU, h1⟩))
      · by_cases h2 : p.2 ∈ P.image Prod.snd
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpU, h2⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hpU, h1, h2⟩, hp⟩)
    have hA : (U.filter (fun p => p.1 ∈ P.image Prod.fst)).card ≤ P.card * n := by
      have : U.filter (fun p => p.1 ∈ P.image Prod.fst) ⊆ P.image Prod.fst ×ˢ Finset.range n := by
        intro p hp
        simp only [hU, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_product.2 ⟨hp.2, hp.1.2⟩
      refine (Finset.card_le_card this).trans ?_
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul_right _ Finset.card_image_le
    have hB' : (U.filter (fun p => p.2 ∈ P.image Prod.snd)).card ≤ P.card * (n + 1) := by
      have : U.filter (fun p => p.2 ∈ P.image Prod.snd) ⊆
          Finset.range (n + 1) ×ˢ P.image Prod.snd := by
        intro p hp
        simp only [hU, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_product.2 ⟨hp.1.1, hp.2⟩
      refine (Finset.card_le_card this).trans ?_
      rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ Finset.card_image_le
    have := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    nlinarith
  obtain ⟨p, hpX, hpop⟩ := exists_popular (bad n W Fs P) X (fun p C => p ∈ mono n C) a hB ha hcov
  have hpX' := Finset.mem_filter.1 hpX
  have hpU : p.1 ≤ n ∧ p.2 < n := by
    have := hpX'.1
    simp only [hU, Finset.mem_product, Finset.mem_range] at this
    exact ⟨Nat.lt_succ_iff.1 this.1, this.2⟩
  have hpP : p ∉ P := fun h => hpX'.2.1 (Finset.mem_image_of_mem _ h)
  refine ⟨insert p P, ?_, Finset.card_insert_le _ _, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hpU
      · exact hP.1 q hq
    · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hpP)]
      refine ⟨hP.2.1, ?_⟩
      rw [← Finset.coe_image]
      exact_mod_cast hpX'.2.1
    · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hpP)]
      refine ⟨hP.2.2, ?_⟩
      rw [← Finset.coe_image]
      exact_mod_cast hpX'.2.2
  · set B := bad n W Fs P
    set cnt := (B.filter (fun C => p ∈ mono n C)).card
    have hsub : bad n W Fs (insert p P) ⊆ B.filter (fun C => ¬ p ∈ mono n C) := by
      intro C hC
      obtain ⟨hCF, hCW, hdis⟩ := Finset.mem_filter.1 hC
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hCF, hCW,
        hdis.mono_right (Finset.subset_insert _ _)⟩, ?_⟩
      intro hpC
      exact Finset.disjoint_left.1 hdis hpC (Finset.mem_insert_self _ _)
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := B) (fun C => p ∈ mono n C)
    have hXcard : X.card ≤ n * (n + 1) := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [hU, Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm]
    have hBcnt : B.card ≤ 50 * cnt := by
      have h1 : B.card * a ≤ 50 * a * cnt :=
        hpop.trans ((Nat.mul_le_mul_right _ hXcard).trans (Nat.mul_le_mul_right _ hna))
      have h2 : B.card * a ≤ (50 * cnt) * a := by
        calc B.card * a ≤ 50 * a * cnt := h1
          _ = (50 * cnt) * a := by ring
      exact Nat.le_of_mul_le_mul_right h2 ha
    have := Finset.card_le_card hsub
    omega

private theorem greedy {n W a q : ℕ} (Fs : Finset CNFClause) (ha : 0 < a)
    (hW : a + q * (2 * n + 1) ≤ W) (hna : n * (n + 1) ≤ 50 * a) :
    ∀ k ≤ q, ∃ P, IsMatching n P ∧ P.card ≤ k ∧
      50 ^ k * (bad n W Fs P).card ≤ 49 ^ k * Fs.card := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, ⟨by simp, by simp, by simp⟩, by simp, ?_⟩
    simp only [pow_zero, one_mul]
    exact Finset.card_filter_le _ _
  | succ k ih =>
    intro hk
    obtain ⟨P, hP, hPk, hbound⟩ := ih (by omega)
    have hW' : a + P.card * (2 * n + 1) ≤ W :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hW
    obtain ⟨P', hP', hP'card, hstep⟩ := greedy_step (Fs := Fs) hP ha hW' hna
    refine ⟨P', hP', by omega, ?_⟩
    calc 50 ^ (k + 1) * (bad n W Fs P').card = 50 ^ k * (50 * (bad n W Fs P').card) := by ring
      _ ≤ 50 ^ k * (49 * (bad n W Fs P).card) := Nat.mul_le_mul_left _ hstep
      _ = 49 * (50 ^ k * (bad n W Fs P).card) := by ring
      _ ≤ 49 * (49 ^ k * Fs.card) := Nat.mul_le_mul_left _ hbound
      _ = 49 ^ (k + 1) * Fs.card := by ring

private theorem head_mem {φ : CNF} {l : List CNFClause} (h : CNF.DAGDerivation φ l) :
    ∀ x, l.head? = some x → x ∈ φ := by
  induction h with
  | nil => simp
  | @snoc l C _ hC ih =>
    intro x hx
    cases l with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some_inj] at hx
      subst hx
      rcases hC with h | ⟨_, _, _, h1, _⟩
      · exact h
      · simp at h1
    | cons y ys =>
      exact ih x (by simpa using hx)

private theorem nil_not_mem_formula {n : ℕ} (hn : 1 ≤ n) : ([] : CNFClause) ∉ formula n := by
  intro h
  simp only [formula, List.mem_append, placements, separateP, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at h
  rcases h with ⟨u, hu⟩ | ⟨_, _, _, hv⟩
  · have : (rowP n u).length = 0 := by rw [hu]; rfl
    simp [rowP] at this
    omega
  · simp at hv

private theorem two_le_length {n : ℕ} (hn : 1 ≤ n) {l : List CNFClause}
    (h : CNF.DAGDerivation (formula n) l) (hlast : l.getLast? = some []) : 2 ≤ l.length := by
  match l, h, hlast with
  | [], _, hlast => simp at hlast
  | [x], h, hlast =>
    simp only [List.getLast?_singleton, Option.some_inj] at hlast
    subst hlast
    exact absurd (head_mem h [] rfl) (nil_not_mem_formula hn)
  | _ :: _ :: _, _, _ => simp

end Helpers

set_option linter.unusedVariables false in
/-- Haken's exponential resolution lower bound: there is a real constant `c > 0` such that,
for every `n ≥ 1`, every resolution refutation of the ordinary pigeonhole formula for
`n + 1` pigeons and `n` holes has at least `2 ^ (c * n)` clauses. A refutation is an ordered
sequence ending with the empty clause; each line is an input clause or the resolvent of two
earlier lines. Its length counts all lines, including input clauses, and earlier lines may
be reused.

Source: J. Nordström, *Computability and Complexity 2022/23*, Lecture 20 scribe notes
(scribe S. F. de Rezende), definitions (2.1a)–(2.1b) and Theorem 2.1:
https://jakobnordstrom.se/teaching/CoCo23/lecturenotes/ScribeNotesLec20.pdf. -/
public theorem exists_exponential_resolution_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (clauses : List CNFClause)
        (hderivation : CNF.DAGDerivation (formula n) clauses)
        (hlast : clauses.getLast? = some []),
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (clauses.length : ℝ)
    := by
  refine ⟨1 / 2800, by norm_num, ?_⟩
  intro n hn clauses hderivation hlast
  have hnil : [] ∈ clauses := List.mem_of_getLast? hlast
  have hlen2 : 2 ≤ clauses.length := two_le_length hn hderivation hlast
  obtain ⟨q, hq⟩ : ∃ q, q = n / 40 := ⟨_, rfl⟩
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · have hn40 : (n : ℝ) ≤ 40 := by exact_mod_cast (show n ≤ 40 by omega)
    calc (2 : ℝ) ^ (1 / 2800 * (n : ℝ)) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
      _ ≤ clauses.length := by exact_mod_cast hlen2
  · have hnq : n ≤ 40 * q + 39 := by omega
    have hqn : 40 * q ≤ n := by omega
    have hW : 129 * q ^ 2 + q * (2 * n + 1) ≤ 2 * (12 * q) ^ 2 := by nlinarith
    have hna : n * (n + 1) ≤ 50 * (129 * q ^ 2) := by nlinarith
    obtain ⟨P, hP, hPcard, hbad⟩ := greedy clauses.toFinset (by positivity) hW hna q le_rfl
    have hR : 3 * (12 * q) ≤ (free n P).card := by
      rw [card_free hP]
      omega
    obtain ⟨C, hC, hdisj, hwide⟩ := exists_wide_clause hP (T := 12 * q) (by omega) hR
      hderivation hnil
    have hCbad : C ∈ bad n (2 * (12 * q) ^ 2) clauses.toFinset P :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 hC, hwide, hdisj⟩
    have hpos : 1 ≤ (bad n (2 * (12 * q) ^ 2) clauses.toFinset P).card :=
      Finset.card_pos.2 ⟨C, hCbad⟩
    have hnat : 50 ^ q ≤ 49 ^ q * clauses.length :=
      calc 50 ^ q = 50 ^ q * 1 := (Nat.mul_one _).symm
        _ ≤ 50 ^ q * (bad n (2 * (12 * q) ^ 2) clauses.toFinset P).card :=
          Nat.mul_le_mul_left _ hpos
        _ ≤ 49 ^ q * clauses.toFinset.card := hbad
        _ ≤ 49 ^ q * clauses.length := Nat.mul_le_mul_left _ (List.toFinset_card_le _)
    have hreal : ((50 : ℝ) / 49) ^ q ≤ clauses.length := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : ((50 ^ q : ℕ) : ℝ) ≤ ((49 ^ q * clauses.length : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this
      linarith
    have hx0 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2800 * (n : ℝ)) := by positivity
    have hpow : ((2 : ℝ) ^ (1 / 2800 * (n : ℝ))) ^ 35 ≤ (((50 : ℝ) / 49) ^ q) ^ 35 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp : 1 / 2800 * (n : ℝ) * ((35 : ℕ) : ℝ) ≤ (q : ℝ) := by
        have : (n : ℝ) ≤ 80 * q := by exact_mod_cast (show n ≤ 80 * q by omega)
        push_cast
        linarith
      calc (2 : ℝ) ^ (1 / 2800 * (n : ℝ) * ((35 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (q : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ q := Real.rpow_natCast 2 q
        _ ≤ (((50 : ℝ) / 49) ^ 35) ^ q := by
            apply pow_le_pow_left₀ (by norm_num)
            norm_num
        _ = (((50 : ℝ) / 49) ^ q) ^ 35 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have := (pow_le_pow_iff_left₀ hx0 (by positivity) (by norm_num : (35 : ℕ) ≠ 0)).1 hpow
    linarith

end Cslib.Logic.LegacyPL.Pigeonhole
