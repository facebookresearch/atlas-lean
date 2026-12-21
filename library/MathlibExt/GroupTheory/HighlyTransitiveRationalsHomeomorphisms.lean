/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.Logic.Equiv.List
import Mathlib.Topology.Separation.Hausdorff

/-!
# Highly transitive groups as homeomorphisms of ℚ (Kourovka Notebook Problem 5.40)

We use a free product action with two supports meeting in exactly two points.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.HighlyTransitiveRationalsHomeomorphismsKourovka5Problem40Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.40 (P. M.
Neumann) (not read; unverified). UnsolvedMath record UM-00700322 (`KOU-5.40`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`G` acts faithfully (a group of permutations of `Ω`); `k`-fold transitivity is Mathlib's
`MulAction.IsMultiplyPretransitive`. `Ω` is required to be infinite: if `Ω` has at most one point,
the trivial group satisfies all hypotheses and `Ω` cannot be identified with `ℚ`, while for finite
`Ω` with at least two points the hypotheses cannot hold (high transitivity forces a transposition).
The identification is a bijection `e : Ω ≃ ℚ` under which every element of `G` acts continuously
(its inverse is the action of `g⁻¹`).
-/

/-- Kourovka 5.40 (P. M. Neumann): if a countable group `G` acts faithfully on an infinite set `Ω`,
`k`-transitively for every finite `k`, and no non-trivial element moves only finitely many points,
then `Ω` can be identified with the rational line `ℚ` so that every element of `G` acts as a
homeomorphism of `ℚ`. -/
def highlyTransitiveActsByHomeomorphismsOfRationals : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (Ω : Type) [MulAction G Ω] [FaithfulSMul G Ω],
    Infinite Ω → (∀ k : ℕ, MulAction.IsMultiplyPretransitive G Ω k) →
    (∀ g : G, g ≠ 1 → {ω : Ω | g • ω ≠ ω}.Infinite) →
      ∃ e : Ω ≃ ℚ, ∀ g : G, Continuous fun q : ℚ => e (g • e.symm q)

open Monoid CoprodI Equiv

noncomputable section

private abbrev Bit := Multiplicative (ZMod 2)
private abbrev Klein := Bit × Bit
private abbrev Factors := fun _ : ℕ ↦ Klein
private abbrev Tree := Word (fun _ : ℕ ↦ Bit)

-- The first coordinate numbers copies, the second selects edge labels, and the
-- third is a vertex in the tree of reduced words in involutions.
private abbrev Point := ℕ × Finset ℕ × Tree

-- On a copy of the tree the finite set chooses which coordinate acts at each depth.
-- Measure the depth after removing the initial i-letter, so it is the same at both
-- ends of the edge on which the i-th factor acts.
private def step (i : ℕ) (s : Finset ℕ) (v : Klein) (w : Tree) : Tree :=
  let d := (Word.equivPair i w).tail.toList.length
  CoprodI.of (M := fun _ : ℕ ↦ Bit) (i := i) (if d ∈ s then v.1 else v.2) • w

private theorem step_one (i : ℕ) (s : Finset ℕ) (w : Tree) : step i s 1 w = w := by
  simp [step]

private theorem step_mul (i : ℕ) (s : Finset ℕ) (v u : Klein) (w : Tree) :
    step i s (v * u) w = step i s v (step i s u w) := by
  simp only [step, Word.equivPair_smul_same, Prod.fst_mul, Prod.snd_mul]
  split <;> rw [map_mul, mul_smul]

-- Each factor has a request: imitate a given swap up to a given level. Above
-- that cutoff it acts on the trees, where the two coordinates have disjoint supports.
private abbrev Request := Point × Point × ℕ

private def cutoff (r : Request) : ℕ := max r.2.2 (max r.1.1 r.2.1.1)

private def move (i : ℕ) (r : Request) (v : Klein) (p : Point) : Point :=
  if p.1 ≤ cutoff r then
    if v.1 = v.2 then p else swap r.1 r.2.1 p
  else (p.1, p.2.1, step i p.2.1 v p.2.2)

private theorem swap_below {r : Request} {p : Point} (hp : p.1 ≤ cutoff r) :
    (swap r.1 r.2.1 p).1 ≤ cutoff r := by
  rw [swap_apply_def]
  split_ifs
  · exact le_max_of_le_right (le_max_right ..)
  · exact le_max_of_le_right (le_max_left ..)
  · exact hp

private theorem move_mul (i : ℕ) (r : Request) (v u : Klein) (p : Point) :
    move i r (v * u) p = move i r v (move i r u p) := by
  have parity : ∀ a b : Klein, (a * b).1 = (a * b).2 ↔ (a.1 = a.2 ↔ b.1 = b.2) := by
    decide
  by_cases h : p.1 ≤ cutoff r
  · rw [move, ite_eq_left h]
    simp only [parity]
    by_cases hv : v.1 = v.2 <;> by_cases hu : u.1 = u.2 <;>
      simp [move, h, hv, hu, swap_below h]
  · simp [move, h, step_mul]

private def factor (i : ℕ) (r : Request) : Klein →* Perm Point :=
  let instFactorAction : MulAction Klein Point := {
    smul := move i r
    one_smul := fun p ↦ by
      change move i r 1 p = p
      simp [move, step_one]
    mul_smul := move_mul i r }
  MulAction.toPermHom Klein Point

private def action (r : ℕ → Request) : CoprodI Factors →* Perm Point :=
  CoprodI.lift (M := Factors) fun i ↦ factor i (r i)

private theorem action_of (r : ℕ → Request) (i : ℕ) (v : Klein) (p : Point) :
    action r (CoprodI.of (M := Factors) (i := i) v) p = move i (r i) v p := by
  rw [action, lift_of]
  rfl

-- A nonidentity letter can always be detected by one of the two coordinates.
private theorem select_depth (s : Finset ℕ) (n : ℕ) {v : Klein} (hv : v ≠ 1) :
    ∃ t : Finset ℕ, (∀ d < n, d ∈ t ↔ d ∈ s) ∧ (if n ∈ t then v.1 else v.2) ≠ 1 := by
  by_cases h : v.1 = 1
  · refine ⟨s.erase n, fun d hd ↦ by simp [hd.ne], ?_⟩
    have h' : v.2 ≠ 1 := fun e ↦ hv (Prod.ext h e)
    simpa using h'
  · exact ⟨insert n s, fun d hd ↦ by simp [hd.ne], by simpa using h⟩

-- Read a reduced word from right to left. Choosing the coordinate at the next
-- depth doesn't change any earlier step. Distinct adjacent factors prevent cancellation.
private theorem detect (r : ℕ → Request) (w : Word Factors) :
    ∃ (s : Finset ℕ) (u : Tree) (N : ℕ), u.fstIdx = w.fstIdx ∧
      u.toList.length = w.toList.length ∧
      ∀ (m : ℕ), N ≤ m → ∀ t : Finset ℕ, (∀ d < w.toList.length, d ∈ t ↔ d ∈ s) →
        action r w.prod (m, t, Word.empty) = (m, t, u) := by
  induction w using Word.consRecOn with
  | empty => exact ⟨∅, Word.empty, 0, rfl, rfl, fun _ _ _ _ ↦ by simp⟩
  | cons i v w hi hv ih =>
    obtain ⟨s, u, N, hu, hlen, hact⟩ := ih
    obtain ⟨s', hagree, hbit⟩ := select_depth s w.toList.length hv
    have hi' : u.fstIdx ≠ some i := hu ▸ hi
    let b := if w.toList.length ∈ s' then v.1 else v.2
    refine ⟨s', Word.cons b u hi' hbit, max N (cutoff (r i) + 1), by simp,
      by simp [hlen], ?_⟩
    intro m hm t ht
    rw [Word.cons_toList, List.length_cons] at ht
    have hprev : ∀ d < w.toList.length, d ∈ t ↔ d ∈ s :=
      fun d hd ↦ (ht d (Nat.lt_succ_of_lt hd)).trans (hagree d hd)
    have hhigh : ¬m ≤ cutoff (r i) := not_le.mpr (le_of_max_le_right hm)
    rw [Word.prod_cons, map_mul, Perm.mul_apply, hact m (le_of_max_le_left hm) t hprev,
      action_of, move, ite_eq_right hhigh]
    have hb : (if u.toList.length ∈ t then v.1 else v.2) = b := by
      simp only [hlen, ht _ (Nat.lt_succ_self _), b]
    simp only [step, Word.equivPair_eq_of_fstIdx_ne hi', hb, Word.of_smul_def,
      mul_one, Word.rcons, dite_eq_right (show b ≠ 1 from hbit)]

private theorem infinite_moved (r : ℕ → Request) (g : CoprodI Factors) (hg : g ≠ 1) :
    {p : Point | action r g p ≠ p}.Infinite := by
  obtain ⟨w, rfl⟩ := (Word.equiv (M := Factors)).symm.surjective g
  change w.prod ≠ 1 at hg
  change {p : Point | action r w.prod p ≠ p}.Infinite
  obtain ⟨s, u, N, _, hlen, hact⟩ := detect r w
  have hu : u ≠ Word.empty := by
    rintro rfl
    have hw : w = Word.empty := Word.ext (List.length_eq_zero_iff.mp hlen.symm)
    exact hg (hw ▸ Word.prod_empty)
  let f : ℕ → Point := fun n ↦ (N + n, s, Word.empty)
  have hf : Function.Injective f := fun a b h ↦ Nat.add_left_cancel (congrArg Prod.fst h)
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨n, rfl⟩
  change action r w.prod (N + n, s, Word.empty) ≠ (N + n, s, Word.empty)
  rw [hact _ (Nat.le_add_right N n) s (fun _ _ ↦ Iff.rfl)]
  exact fun h ↦ hu (congrArg (fun p : Point ↦ p.2.2) h)

private def flipBit : Bit := Multiplicative.ofAdd 1

private theorem flipBit_ne : flipBit ≠ 1 := by decide

-- Match another entry by a swap that leaves all previously matched entries alone.
private theorem match_tuple {r : ℕ → Request} (hr : Function.Surjective r) {k : ℕ}
    (x y : Fin k ↪ Point) (s : Finset (Fin k)) :
    ∃ g : CoprodI Factors, ∀ j ∈ s, action r g (x j) = y j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, hg⟩ := ih
    let z := fun j ↦ action r g (x j)
    let N := Finset.univ.sup fun j ↦ (z j).1
    obtain ⟨i, hi⟩ := hr (z a, y a, N)
    refine ⟨CoprodI.of (M := Factors) (i := i) (flipBit, 1) * g, ?_⟩
    intro j hj
    have hlow : (z j).1 ≤ cutoff (z a, y a, N) :=
      le_max_of_le_left (Finset.le_sup (f := fun l ↦ (z l).1) (Finset.mem_univ j))
    rw [map_mul, Perm.mul_apply, action_of, hi, move, ite_eq_left hlow, ite_eq_right flipBit_ne]
    change swap (z a) (y a) (z j) = y j
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact swap_apply_left ..
    have hja : j ≠ a := ne_of_mem_of_not_mem hj ha
    have h₁ : z j ≠ z a := (action r g).injective.ne (x.injective.ne hja)
    have h₂ : z j ≠ y a := (hg j hj).trans_ne (y.injective.ne hja)
    rw [swap_apply_of_ne_of_ne h₁ h₂]
    exact hg j hj

-- The coordinate involutions in the same factor act by the same swap below the
-- cutoff. Above it only one of the two can move any given point.
private theorem common_support {r : ℕ → Request} (hr : Function.Surjective r) (x y : Point) :
    ∃ a b : CoprodI Factors, action r a x = y ∧ action r b x = y ∧
      ∀ p, action r a p ≠ p → action r b p ≠ p → p = x ∨ p = y := by
  obtain ⟨i, hi⟩ := hr (x, y, 0)
  have hx : x.1 ≤ cutoff (x, y, 0) := le_max_of_le_right (le_max_left ..)
  refine ⟨CoprodI.of (M := Factors) (i := i) (flipBit, 1),
    CoprodI.of (M := Factors) (i := i) (1, flipBit), ?_, ?_, ?_⟩
  · simp [action_of, hi, move, hx, flipBit_ne]
  · simp [action_of, hi, move, hx, flipBit_ne.symm]
  intro p ha hb
  by_cases h : p.1 ≤ cutoff (x, y, 0)
  · by_contra! he
    exact ha (by simp [action_of, hi, move, h, swap_apply_of_ne_of_ne he.1 he.2])
  · by_cases hd : (Word.equivPair i p.2.2).tail.toList.length ∈ p.2.1
    · exact (hb (by simp [action_of, hi, move, h, step, hd])).elim
    · exact (ha (by simp [action_of, hi, move, h, step, hd])).elim

private theorem not_continuous {r : ℕ → Request} (hr : Function.Surjective r) (e : Point ≃ ℚ)
    (hc : ∀ g, Continuous fun q : ℚ ↦ e (action r g (e.symm q))) : False := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Point
  obtain ⟨a, b, ha, hb, hs⟩ := common_support hr x y
  let U (g : CoprodI Factors) := {q : ℚ | e (action r g (e.symm q)) ≠ q}
  have hopen (g) : IsOpen (U g) := isOpen_ne_fun (hc g) continuous_id
  have hmem : e x ∈ U a ∩ U b := by simp [U, ha, hb, hxy.symm]
  have hinf := infinite_of_mem_nhds _ (((hopen a).inter (hopen b)).mem_nhds hmem)
  apply hinf
  refine (Set.finite_singleton (e y) |>.insert (e x)).subset ?_
  intro q hq
  obtain ⟨p, rfl⟩ := e.surjective q
  simp only [Set.mem_inter_iff, U, Set.mem_ofPred_eq, e.symm_apply_apply, ne_eq,
    e.apply_eq_iff_eq] at hq
  rcases hs p hq.1 hq.2 with rfl | rfl <;> simp

end

/--
Resolved false: the Kourovka Archive answers 5.40 "Not always", citing Mekler, Groups embeddable in
the autohomeomorphisms of Q (J. London Math. Soc. (2) 33 (1986), 49-58). Source: E. I. Khukhro and
V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.40 (P. M. Neumann)
(not read; unverified); resolution: A. H. Mekler, Groups embeddable in the autohomeomorphisms of
Q, J. London Math. Soc. (2) 33 (1986), 49-58, Kourovka Archive, Problem 5.40: Not always (Mekler),
https://doi.org/10.1112/jlms/s2-33.1.49.
-/
public theorem highlyTransitiveActsByHomeomorphismsOfRationals_refuted :
    ¬ highlyTransitiveActsByHomeomorphismsOfRationals := by
  intro h
  let instTree : Countable Tree :=
    Function.Injective.countable (f := Word.toList) fun _ _ ↦ Word.ext
  let instWords : Countable (Word Factors) :=
    Function.Injective.countable (f := Word.toList) fun _ _ ↦ Word.ext
  let instGroup : Countable (CoprodI Factors) := (Word.equiv (M := Factors)).injective.countable
  obtain ⟨r, hr⟩ := exists_surjective_nat Request
  let instAct : MulAction (CoprodI Factors) Point := MulAction.compHom Point (action r)
  have hm : ∀ g : CoprodI Factors, g ≠ 1 → {p : Point | g • p ≠ p}.Infinite := infinite_moved r
  let instFaithful : FaithfulSMul (CoprodI Factors) Point := by
    refine faithfulSMul_iff.mpr fun g hg ↦ ?_
    by_contra hne
    obtain ⟨p, hp⟩ := (hm g hne).nonempty
    exact hp (hg p)
  have ht (k : ℕ) : MulAction.IsMultiplyPretransitive (CoprodI Factors) Point k := by
    refine MulAction.isMultiplyPretransitive_iff.mpr fun x y ↦ ?_
    obtain ⟨g, hg⟩ := match_tuple hr x y Finset.univ
    exact ⟨g, Function.Embedding.ext fun j ↦ hg j (Finset.mem_univ j)⟩
  obtain ⟨e, he⟩ := h (CoprodI Factors) Point inferInstance ht hm
  exact not_continuous hr e he

end MathlibExt.GroupTheory.HighlyTransitiveRationalsHomeomorphismsKourovka5Problem40Wanted
