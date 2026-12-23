/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98
import Mathlib.Computability.Halting
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Word and conjugacy problems in free abelianized extensions

Some recursively presented quotient of a free group of finite rank has a free abelianized
extension with solvable word problem and unsolvable conjugacy problem.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.98 (V. E.
Shpil'rain) (not read; unverified).

UnsolvedMath record UM-00700915 (`KOU-12.98`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

/-- **Decision problems in a free abelianized extension.** Take a free group $F$ on $n$ generators,
where $n$ is any natural number, and a normal subgroup $R$ whose words form a recursively enumerable
set. This proposition asserts that whenever equality to the identity in $F/[R,R]$ is decidable on
words, conjugacy in the same group is decidable on pairs of words. -/
def metabelianizationWordProblemSolvesConjugacy : Prop :=
  ∀ (n : ℕ) (R : Subgroup (FreeGroup (Fin n))), R.Normal → IsRecursivelyEnumerable R →
    WordProblemSolvable ⁅R, R⁆ → ConjugacyProblemSolvable ⁅R, R⁆

open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable DihedralGroup
open scoped commutatorElement

private abbrev F := FreeGroup (Fin 4)
private abbrev W := List (Fin 4 × Bool)
private abbrev Z := Multiplicative ℤ
private abbrev D (m : ℕ) := DihedralGroup m ≀ᵣ Z

private def stops (n k : ℕ) := (evaln k (ofNat Code n) 0).isSome = true
private def halts (n : ℕ) := ∃ k, stops n k

open scoped Classical in
private noncomputable def period (n : ℕ) : ℕ :=
  if h : halts n then 2 * Nat.find h + 1 else 0

private def gen (d : ℤ) (m : ℕ) (i : Fin 4) : D m :=
  if i = 0 then RegularWreathProduct.inl (Multiplicative.ofAdd 1)
  else if i = 1 then ⟨fun x => if x.toAdd = 0 then sr 0 else 1, 1⟩
  else if i = 2 then ⟨fun x => if x.toAdd + d = 0 then sr 1 else 1, 1⟩
  else 1

private def proj (d : ℤ) (m : ℕ) := FreeGroup.lift (gen d m)
private noncomputable def rels : Subgroup F := ⨅ d : ℤ, (proj d (period d.natAbs)).ker
private instance relsNormal : rels.Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

private def spike (n : ℕ) : F :=
  ⁅FreeGroup.of (1 : Fin 4), FreeGroup.of 0 ^ n * FreeGroup.of 2 * (FreeGroup.of 0 ^ n)⁻¹⁆
private def tag : F := FreeGroup.of 3

private def test (n : ℕ) : Prop := ∃ u : F,
  u * (spike n ^ 2) * u⁻¹ * (tag * spike n * tag⁻¹ * spike n)⁻¹ ∈ ⁅rels, rels⁆

private abbrev Letter := Fin 4 × Bool

private def step (a : Letter) : ℤ := if a.1 = 0 then if a.2 then 1 else -1 else 0
private def shift (w : W) : ℤ := (w.map step).sum

private def hits (x y : ℤ) (a : Letter) : List Bool :=
  if a.1 = 1 ∧ x = 0 then [false] else if a.1 = 2 ∧ y = 0 then [true] else []

private def events (x y : ℤ) : W → List Bool
  | [] => []
  | a :: w => hits x y a ++ events (x - step a) (y - step a) w

private def effect (m : ℕ) (l : List Bool) : DihedralGroup m :=
  (l.map fun b => sr (if b then 1 else 0)).prod

private theorem single_proj (d : ℤ) (m : ℕ) (a : Letter) :
    proj d m (FreeGroup.mk [a]) =
      ⟨fun z => effect m (hits z.toAdd (z.toAdd + d) a), Multiplicative.ofAdd (step a)⟩ := by
  obtain ⟨i, b⟩ := a
  fin_cases i <;> cases b <;> ext z <;>
    simp [proj, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of, gen, step, hits, effect,
      ← ofAdd_neg] <;> split_ifs <;> simp_all

private theorem eval_proj (d : ℤ) (m : ℕ) (w : W) :
    proj d m (FreeGroup.mk w) =
      ⟨fun z => effect m (events z.toAdd (z.toAdd + d) w), Multiplicative.ofAdd (shift w)⟩ := by
  induction w with
  | nil => change proj d m 1 = _; rw [map_one]; rfl
  | cons a w ih =>
    rw [show FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w from rfl,
      map_mul, single_proj, ih]
    ext z <;> simp [events, effect, shift, ofAdd_add, sub_eq_neg_add, add_assoc]

private theorem proj_trivial (d : ℤ) (m : ℕ) (w : W) :
    proj d m (FreeGroup.mk w) = 1 ↔
      shift w = 0 ∧ ∀ x : ℤ, effect m (events x (x + d) w) = 1 := by
  rw [eval_proj]
  constructor
  · intro h
    refine ⟨congrArg (fun v => v.right.toAdd) h, fun x => ?_⟩
    exact congrArg (fun v => v.left (Multiplicative.ofAdd x)) h
  · rintro ⟨hs, he⟩
    ext z
    · exact he z.toAdd
    · simp [hs]

private abbrev Count := Bool × ℕ × ℕ
private def reflect (b : Bool) (c : Count) : Count :=
  (!c.1, c.2.1 + (if b && !c.1 then 1 else 0), c.2.2 + (if b && c.1 then 1 else 0))
private def counts (l : List Bool) : Count := l.foldr reflect (false, 0, 0)

private theorem effect_counts (m : ℕ) (l : List Bool) :
    effect m l = if (counts l).1 then sr ((counts l).2.1 - (counts l).2.2 : ZMod m)
      else r ((counts l).2.1 - (counts l).2.2 : ZMod m) := by
  induction l with
  | nil => simp [counts, effect]
  | cons b l ih =>
    rw [show effect m (b :: l) = sr (if b then 1 else 0) * effect m l from rfl, ih,
      show counts (b :: l) = reflect b (counts l) from rfl]
    cases b <;> cases hc : (counts l).1 <;> simp [reflect, hc, sub_eq_add_neg] <;> abel

private theorem effect_one (m : ℕ) (l : List Bool) :
    effect m l = 1 ↔ (counts l).1 = false ∧
      (counts l).2.1 % m = (counts l).2.2 % m := by
  rw [effect_counts, DihedralGroup.one_def]
  cases h : (counts l).1 <;> simp only [Bool.false_eq_true, ite_false, ite_true, r.injEq,
    sub_eq_zero, true_and, Bool.true_eq_false, false_and, reduceCtorEq]
  rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]

private theorem step_bound (a : Letter) : (step a).natAbs ≤ 1 := by
  unfold step
  split_ifs <;> decide

private theorem events_ext (w : W) {x y x' y' : ℤ}
    (hx : x = x' ∨ w.length < x.natAbs ∧ w.length < x'.natAbs)
    (hy : y = y' ∨ w.length < y.natAbs ∧ w.length < y'.natAbs) :
    events x y w = events x' y' w := by
  induction w generalizing x y x' y' with
  | nil => rfl
  | cons a w ih =>
    have hs := step_bound a
    rw [List.length_cons] at hx hy
    have he : hits x y a = hits x' y' a := by
      simp only [hits, show (x = 0) = (x' = 0) by apply propext; omega,
        show (y = 0) = (y' = 0) by apply propext; omega]
    rw [events, events, he, ih (x' := x' - step a) (y' := y' - step a) (by omega) (by omega)]

private theorem event_bound (w : W) (x y : ℤ) (b : Bool) (h : b ∈ events x y w) :
    (if b then y else x).natAbs ≤ w.length := by
  induction w generalizing x y with
  | nil => simp [events] at h
  | cons a w ih =>
    rw [events, List.mem_append] at h
    rw [List.length_cons]
    rcases h with h | h
    · unfold hits at h
      split_ifs at h <;> simp_all
    · have hs := step_bound a
      specialize ih _ _ h
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> omega

private theorem homogeneous_effect (l : List Bool) (b : Bool) (h : ∀ c ∈ l, c = b)
    (m m' : ℕ) : effect m l = 1 ↔ effect m' l = 1 := by
  induction l using List.twoStepInduction with
  | nil => simp [effect]
  | singleton a => simp only [effect, List.map_singleton, List.prod_singleton,
      DihedralGroup.one_def, reduceCtorEq]
  | cons_cons a c l ih =>
    have ha := h a (by simp)
    have hc := h c (by simp)
    subst a c
    simpa only [effect, List.map_cons, List.prod_cons, ← mul_assoc,
      DihedralGroup.sr_mul_self, one_mul] using ih (fun d hd => h d (by simp [hd]))

private def offset (k i : ℕ) : ℤ := (i : ℤ) - k
private def spanSize (w : W) := 2 * (w.length + 1) + 1
private def good (w : W) (i j : ℕ) : Prop :=
  effect (period ((j - i) + (i - j)))
    (events (offset (w.length + 1) i) (offset (w.length + 1) j) w) = 1

private theorem clip (w : W) (x : ℤ) : ∃ i < spanSize w,
    x = offset (w.length + 1) i ∨
      w.length < x.natAbs ∧ w.length < (offset (w.length + 1) i).natAbs := by
  unfold spanSize offset
  by_cases h : x.natAbs ≤ w.length
  · exact ⟨(x + (w.length + 1 : ℕ)).toNat, by omega, Or.inl (by omega)⟩
  · exact ⟨0, by omega, Or.inr (by omega)⟩

private theorem word_criterion (w : W) :
    FreeGroup.mk w ∈ rels ↔ shift w = 0 ∧ ∀ i < spanSize w, ∀ j < spanSize w, good w i j := by
  simp only [rels, Subgroup.mem_iInf, MonoidHom.mem_ker, proj_trivial]
  constructor
  · intro h
    refine ⟨(h 0).1, fun i _ j _ => ?_⟩
    unfold good offset
    have hv := (h ((j : ℤ) - i)).2 ((i : ℤ) - (w.length + 1 : ℕ))
    rwa [show ((j : ℤ) - i).natAbs = (j - i) + (i - j) by omega,
      show (i : ℤ) - (w.length + 1 : ℕ) + (j - i : ℤ) = (j : ℤ) - (w.length + 1 : ℕ)
        by omega] at hv
  · rintro ⟨hs, h⟩ d
    refine ⟨hs, fun x => ?_⟩
    obtain ⟨i, hi, hx⟩ := clip w x
    obtain ⟨j, hj, hy⟩ := clip w (x + d)
    have hv := h i hi j hj
    unfold good at hv
    rw [← events_ext w hx hy] at hv
    by_cases h1 : w.length < x.natAbs
    · refine (homogeneous_effect _ true ?_ _ _).mp hv
      intro c hc
      have hb := event_bound _ _ _ _ hc
      cases c
      · exact False.elim (Nat.not_lt_of_ge hb h1)
      · rfl
    by_cases h2 : w.length < (x + d).natAbs
    · refine (homogeneous_effect _ false ?_ _ _).mp hv
      intro c hc
      have hb := event_bound _ _ _ _ hc
      cases c
      · rfl
      · exact False.elim (Nat.not_lt_of_ge hb h2)
    unfold offset at hx hy
    rwa [show d.natAbs = (j - i) + (i - j) by omega]

-- Store the displacement as a difference of natural numbers. At each step collect the
-- reflections encountered at the two specified coordinates.
private abbrev State := (ℕ × ℕ) × List Bool

private def update (i j : ℕ) (s : State) (a : Letter) : State :=
  ((s.1.1 + (if a = (0, true) then 1 else 0), s.1.2 + (if a = (0, false) then 1 else 0)),
    s.2 ++ (if a.1 = 1 ∧ i + s.1.2 = s.1.1 then [false]
      else if a.1 = 2 ∧ j + s.1.2 = s.1.1 then [true] else []))

private def disp (s : State) : ℤ := (s.1.1 : ℤ) - s.1.2
private def scan (w : W) (i j k : ℕ) := w.foldl (update i j) ((k, 0), [])

private theorem scan_spec (w : W) (i j : ℕ) (s : State) :
    disp (w.foldl (update i j) s) = disp s + shift w ∧
      (w.foldl (update i j) s).2 = s.2 ++ events (i - disp s) (j - disp s) w := by
  induction w generalizing s with
  | nil => simp [shift, events]
  | cons a w ih =>
    have hd : disp (update i j s a) = disp s + step a := by
      obtain ⟨u, b⟩ := a
      cases b <;> simp [disp, update, step] <;> split_ifs <;> omega
    have he : (update i j s a).2 = s.2 ++ hits (i - disp s) (j - disp s) a := by
      simp only [update, hits, disp, show (i : ℤ) - ((s.1.1 : ℤ) - s.1.2) = 0 ↔
        i + s.1.2 = s.1.1 by omega, show (j : ℤ) - ((s.1.1 : ℤ) - s.1.2) = 0 ↔
          j + s.1.2 = s.1.1 by omega]
    rw [List.foldl_cons, (ih _).1, (ih _).2, hd, he]
    simp [events, shift, sub_add_eq_sub_sub, add_assoc]

private theorem scan_events (w : W) (i j k : ℕ) :
    (scan w i j k).2 = events (offset k i) (offset k j) w := by
  simpa [scan, disp, offset] using (scan_spec w i j ((k, 0), [])).2

open Primrec in
private theorem prim_scan {α : Type} [Primcodable α] {w : α → W} {i j k : α → ℕ}
    (hw : Primrec w) (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    Primrec fun x => scan (w x) (i x) (j x) (k x) := by
  apply list_foldl (h := fun x p => update (i x) (j x) p.1 p.2) hw
    ((hk.pair (const 0)).pair (const []))
  have hp : Primrec fun x : α × State × Letter => x.2.1.1.1 := fst.comp (fst.comp (fst.comp snd))
  have hq : Primrec fun x : α × State × Letter => x.2.1.1.2 := snd.comp (fst.comp (fst.comp snd))
  have ha : Primrec fun x : α × State × Letter => x.2.2 := snd.comp snd
  refine Primrec.pair ((nat_add.comp hp (Primrec.ite (Primrec.eq.comp ha (const (0, true)))
    (const 1) (const 0))).pair (nat_add.comp hq (Primrec.ite (Primrec.eq.comp ha
      (const (0, false))) (const 1) (const 0)))) (list_append.comp (snd.comp (fst.comp snd)) ?_)
  exact Primrec.ite ((Primrec.eq.comp (fst.comp ha) (const 1)).and
    (Primrec.eq.comp (nat_add.comp (hi.comp fst) hq) hp)) (const [false])
    (Primrec.ite ((Primrec.eq.comp (fst.comp ha) (const 2)).and
      (Primrec.eq.comp (nat_add.comp (hj.comp fst) hq) hp)) (const [true]) (const []))

open Primrec in
private theorem prim_counts : Primrec counts := by
  have hr : Primrec₂ reflect := by
    have hb : Primrec fun p : Bool × Count => p.2.1 := fst.comp snd
    have hn := Primrec.not.comp hb
    refine hn.pair ((nat_add.comp (fst.comp (snd.comp snd)) ?_).pair
      (nat_add.comp (snd.comp (snd.comp snd)) ?_))
    · exact (Primrec.cond (Primrec.and.comp fst hn) (const 1) (const 0)).of_eq
        fun _ => Bool.cond_eq_ite ..
    · exact (Primrec.cond (Primrec.and.comp fst hb) (const 1) (const 0)).of_eq
        fun _ => Bool.cond_eq_ite ..
  exact list_foldr .id (const _) (Primrec.comp hr snd).to₂

-- Equality modulo this possibly noncomputable period only requires a bounded simulation.
private theorem residue_iff (n a b : ℕ) : a % period n = b % period n ↔
    a = b ∨ ∃ k < a + b + 1, (stops n k ∧ ∀ j < k, ¬ stops n j) ∧
      a % (2 * k + 1) = b % (2 * k + 1) := by
  classical
  constructor
  · intro he
    by_cases hab : a = b
    · exact Or.inl hab
    by_cases h : halts n
    · have hp : period n = 2 * Nat.find h + 1 := by simp [period, h]
      rw [hp] at he
      refine Or.inr ⟨Nat.find h, ?_, ⟨Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩, he⟩
      by_contra! ht
      rw [Nat.mod_eq_of_lt (by omega : a < 2 * Nat.find h + 1),
        Nat.mod_eq_of_lt (by omega : b < 2 * Nat.find h + 1)] at he
      exact hab he
    · exact False.elim (hab (by simpa [period, h] using he))
  · rintro (rfl | ⟨k, -, ⟨hk, hmin⟩, he⟩)
    · rfl
    have h : halts n := ⟨k, hk⟩
    have hfirst : Nat.find h = k := le_antisymm (Nat.find_min' h hk)
      (le_of_not_gt fun hlt => hmin _ hlt (Nat.find_spec h))
    simpa [period, h, hfirst] using he

open Primrec in
private theorem prim_residue {α : Type} [Primcodable α] {n a b : α → ℕ}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => a x % period (n x) = b x % period (n x) := by
  have hs : PrimrecRel fun k n => stops n k := Primrec.eq.comp (option_isSome.comp
    (primrec_evaln.comp ((fst.pair ((Primrec.ofNat Code).comp snd)).pair (const 0)))) (const true)
  have hm : Primrec fun p : ℕ × α => 2 * p.1 + 1 := nat_double_succ.comp fst
  have ht : PrimrecRel fun k x => (stops (n x) k ∧ ∀ j < k, ¬ stops (n x) j) ∧
      a x % (2 * k + 1) = b x % (2 * k + 1) :=
    ((hs.comp fst (hn.comp snd)).and (hs.not.forall_lt.comp fst (hn.comp snd))).and
      (Primrec.eq.comp (nat_mod.comp (ha.comp snd) hm) (nat_mod.comp (hb.comp snd) hm))
  apply ((Primrec.eq.comp ha hb).or (ht.exists_mem_list.comp
    (list_range.comp (nat_add.comp (nat_add.comp ha hb) (const 1))) Primrec.id)).of_eq
  intro x
  simp only [id_eq, List.mem_range]
  exact (residue_iff ..).symm

open Primrec in
private theorem prim_good : PrimrecRel fun j (p : ℕ × W) => good p.2 p.1 j := by
  have hw : Primrec fun x : ℕ × ℕ × W => x.2.2 := snd.comp snd
  have hi : Primrec fun x : ℕ × ℕ × W => x.2.1 := fst.comp snd
  have hk := nat_add.comp (list_length.comp hw) (const 1)
  have hc := prim_counts.comp (snd.comp (prim_scan hw hi fst hk))
  have hd := nat_add.comp (nat_sub.comp (Primrec.fst) hi) (nat_sub.comp hi fst)
  refine ((Primrec.eq.comp (fst.comp hc) (const false)).and
    (prim_residue hd (fst.comp (snd.comp hc)) (snd.comp (snd.comp hc)))).of_eq ?_
  intro p
  simp only [good, scan_events, effect_one]

open Primrec in
private theorem word_rels : WordProblemSolvable rels := by
  have hb : Primrec spanSize := nat_double_succ.comp (nat_add.comp list_length (const 1))
  have hg : PrimrecRel fun i w => ∀ j < spanSize w, good w i j :=
    (prim_good.forall_mem_list.comp (list_range.comp (hb.comp snd)) Primrec.id).of_eq
      fun _ => by simp
  have hc : Primrec fun w : W => (scan w 0 0 0).1 :=
    fst.comp (prim_scan Primrec.id (const 0) (const 0) (const 0))
  refine ((Primrec.eq.comp (fst.comp hc) (snd.comp hc)).and
    (hg.forall_mem_list.comp (list_range.comp hb) Primrec.id)).computablePred.of_eq ?_
  intro w
  rw [word_criterion]
  have hs : disp (scan w 0 0 0) = shift w := by
    simpa [scan, disp] using (scan_spec w 0 0 ((0, 0), [])).1
  rw [← hs]
  simp [disp, sub_eq_zero]

private def lamp (m : ℕ) : DihedralGroup m →* D m where
  toFun z := ⟨fun x => if x.toAdd = 0 then z else 1, 1⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp; split <;> simp

private theorem proj_spike (n : ℕ) (d : ℤ) (m : ℕ) :
    proj d m (spike n) = if d = n then lamp m (r 2) else 1 := by
  have ht : proj d m (FreeGroup.of 0 ^ n) = RegularWreathProduct.inl
      (Multiplicative.ofAdd (n : ℤ)) := by
    rw [map_pow, proj, FreeGroup.lift_apply_of]
    change (RegularWreathProduct.inl (Multiplicative.ofAdd (1 : ℤ)) : D m) ^ n = _
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have hb : proj d m (FreeGroup.of 0 ^ n * FreeGroup.of 2 * (FreeGroup.of 0 ^ n)⁻¹) =
      ⟨fun x => if x.toAdd - n + d = 0 then sr 1 else 1, 1⟩ := by
    rw [map_mul, map_mul, map_inv, ht]
    ext x <;> simp [proj, gen, sub_eq_neg_add]
    rfl
  have ha : proj d m (FreeGroup.of 1) = lamp m (sr 0) := by
    simp [proj, gen, lamp]
  rw [spike, map_commutatorElement, hb, ha]
  split <;> ext x <;> simp [lamp, commutatorElement_def] <;>
    split_ifs <;> simp_all [← one_add_one_eq_two]
  omega

private theorem tag_mem : tag ∈ rels := by
  apply Subgroup.mem_iInf.mpr
  intro d
  change proj d _ tag = 1
  simp [proj, tag, gen]

private noncomputable abbrev πD := QuotientGroup.mk' ⁅rels, rels⁆

private theorem commute_rels {a b : F} (ha : a ∈ rels) (hb : b ∈ rels) :
    Commute (πD a) (πD b) := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator ha hb)

private theorem telescope (a : F) (k : ℕ) :
    ∃ u ∈ rels, πD ⁅u, a⁆ = πD ⁅tag, a ^ k⁆ := by
  induction k with
  | zero => exact ⟨1, rels.one_mem, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu, he⟩ := ih
    have hv := relsNormal.conj_mem _ hu a
    have hc : ⁅tag, a⁆ ∈ rels := by
      rw [commutatorElement_def, mul_assoc, mul_assoc]
      exact rels.mul_mem tag_mem (by
        simpa [mul_assoc] using relsNormal.conj_mem _ (rels.inv_mem tag_mem) a)
    refine ⟨a * u * a⁻¹ * tag, rels.mul_mem hv tag_mem, ?_⟩
    have hc' : ⁅a * u * a⁻¹, a⁆ = a * ⁅u, a⁆ * a⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    rw [commutatorElement_mul_left_eq_conj_mul, hc', pow_succ',
      commutatorElement_mul_right_eq_mul_conj]
    rw [map_mul, map_mul, map_mul, (commute_rels hv hc).eq, map_inv, mul_inv_cancel_right]
    simp only [map_mul, he, mul_assoc]

private theorem test_of_halts (n : ℕ) (hn : halts n) : test n := by
  classical
  let k := Nat.find hn
  have hp : period n = 2 * k + 1 := by simp [period, hn, k]
  have hm : spike n ^ period n ∈ rels := by
    apply Subgroup.mem_iInf.mpr
    intro d
    rw [MonoidHom.mem_ker, map_pow, proj_spike]
    split
    · subst d
      simp [← map_pow, r_pow]
    · simp
  obtain ⟨u, -, hu⟩ := telescope (spike n ^ 2) (k + 1)
  rw [← pow_mul, Nat.mul_add, Nat.mul_one, show 2 * k + 2 = 1 + period n by omega,
    pow_add, pow_one, commutatorElement_mul_right_eq_mul_conj] at hu
  have hc := (commute_rels tag_mem hm).commutator_eq
  rw [← map_commutatorElement] at hc
  simp only [map_mul, hc, mul_one, map_inv, mul_inv_cancel_right] at hu
  refine ⟨u, (QuotientGroup.eq_one_iff _).mp ?_⟩
  change πD _ = 1
  simp only [map_mul, map_inv, mul_inv_eq_one]
  simp only [commutatorElement_def, map_mul, map_inv, map_pow] at hu
  rw [mul_inv_eq_iff_eq_mul] at hu
  simp only [map_pow, hu]
  group

private theorem proj_four (n : ℕ) (h : ¬ halts n) : rels ≤ (proj n 4).ker := by
  intro v hv
  induction v using Quot.inductionOn with
  | _ w =>
    have ht : proj n (period (n : ℤ).natAbs) (FreeGroup.mk w) = 1 :=
      Subgroup.mem_iInf.mp hv (n : ℤ)
    rw [proj_trivial] at ht
    change proj n 4 (FreeGroup.mk w) = 1
    rw [proj_trivial]
    refine ⟨ht.1, fun x => ?_⟩
    have hx := (effect_one ..).mp (ht.2 x)
    have hp : period n = 0 := by simp [period, h]
    rw [Int.natAbs_natCast, hp, Nat.mod_zero, Nat.mod_zero] at hx
    exact (effect_one ..).mpr ⟨hx.1, by rw [hx.2]⟩

open scoped Classical in
private noncomputable def detector (n : ℕ) : F →* Z ≀ᵣ D 4 :=
  FreeGroup.lift fun i =>
    ⟨fun x => if i = 3 ∧ x = 1 then Multiplicative.ofAdd 1 else 1, gen n 4 i⟩

private theorem detector_ker (n : ℕ) (h : ¬ halts n) : ⁅rels, rels⁆ ≤ (detector n).ker := by
  have hd : RegularWreathProduct.rightHom.comp (detector n) = proj n 4 := by
    apply FreeGroup.ext_hom
    intro i
    simp [detector, proj]
  have hr (x) (hx : x ∈ rels) : (detector n x).right = 1 :=
    (DFunLike.congr_fun hd x).trans (proj_four n h hx)
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  ext z <;> simp [hr x hx, hr y hy, mul_comm]

private theorem detector_spike (n : ℕ) :
    detector n (spike n) = RegularWreathProduct.inl (lamp 4 (r 2)) := by
  have hd (i : Fin 4) (hi : i ≠ 3) : detector n (FreeGroup.of i) =
      RegularWreathProduct.inl (proj n 4 (FreeGroup.of i)) := by
    ext x <;> simp [proj, detector, hi]
  have h : proj n 4 (spike n) = lamp 4 (r 2) := by simp [proj_spike]
  rw [← h, spike]
  simp only [map_commutatorElement, map_mul, map_pow, map_inv, hd 0 (by decide), hd 1 (by decide),
    hd 2 (by decide)]

private theorem halts_of_test (n : ℕ) (hn : test n) : halts n := by
  classical
  by_contra h
  obtain ⟨u, hu⟩ := hn
  have he := MonoidHom.mem_ker.mp (detector_ker n h hu)
  have hpow : (lamp 4 (r 2)) ^ 2 = 1 := by
    rw [← map_pow, show (r 2 : DihedralGroup 4) ^ 2 = 1 by decide, map_one]
  have hne : lamp 4 (r 2) ≠ 1 := by
    intro heq
    have he' := congrArg (fun v => RegularWreathProduct.left v 1) heq
    change (r 2 : DihedralGroup 4) = 1 at he'
    exact (by decide : (r 2 : DihedralGroup 4) ≠ 1) he'
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_pow, detector_spike,
    ← map_pow, hpow, map_one, mul_one, map_inv, mul_inv_cancel] at he
  simp only [map_mul, map_inv, detector_spike] at he
  have hz := congrArg (fun v => RegularWreathProduct.left v 1) he
  exact (by decide : (1 : Z) ≠ Multiplicative.ofAdd 1) (by
    simpa [tag, detector, gen, hne] using hz)

private def block (i : Fin 4) (b : Bool) (n : ℕ) : W := List.replicate n (i, b)

private theorem prim_block (i : Fin 4) (b : Bool) : Primrec (block i b) := by
  apply (Primrec.list_map Primrec.list_range (Primrec.const (i, b)).to₂).of_eq
  intro n
  simp [block, List.map_const']

private theorem mk_block (i : Fin 4) (b : Bool) (n : ℕ) :
    FreeGroup.mk (block i b n) = FreeGroup.mk [(i, b)] ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ', ← ih, FreeGroup.mul_mk]; simp [block, List.replicate_succ]

private def flank (b : Bool) (n : ℕ) : W := block 0 true n ++ [(2, b)] ++ block 0 false n
private def spikeWord (n : ℕ) : W := [(1, true)] ++ flank true n ++ [(1, false)] ++ flank false n

private theorem mk_spike (n : ℕ) : FreeGroup.mk (spikeWord n) = spike n := by
  simp only [spikeWord, flank, ← FreeGroup.mul_mk, mk_block, FreeGroup.mk_eq_of,
    FreeGroup.mk_eq_inv_of, spike, commutatorElement_def, mul_inv_rev, inv_pow, inv_inv, mul_assoc]

private theorem comp_test (hc : ConjugacyProblemSolvable ⁅rels, rels⁆) : ComputablePred test := by
  classical
  have hf (b) : Primrec (flank b) := Primrec.list_append.comp
    (Primrec.list_append.comp (prim_block 0 true) (Primrec.const _)) (prim_block 0 false)
  have hs : Primrec spikeWord := Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const _) (hf true)) (Primrec.const _)) (hf false)
  have ht : Primrec fun n => (spikeWord n ++ spikeWord n,
      [(3, true)] ++ spikeWord n ++ [(3, false)] ++ spikeWord n) :=
    (Primrec.list_append.comp hs hs).pair (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const _) hs) (Primrec.const _)) hs)
  unfold ConjugacyProblemSolvable at hc
  apply (hc.decide.comp ht.to_comp).computablePred.of_eq
  intro n
  simp only [test, ← FreeGroup.mul_mk, mk_spike, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of,
    tag, pow_two]

private theorem halts_undecidable : ¬ ComputablePred halts := by
  classical
  intro h
  apply ComputablePred.halting_problem 0
  apply (h.decide.comp Primrec.encode.to_comp).computablePred.of_eq
  intro c
  simp only [halts, stops, ofNat_encode, Option.isSome_iff_exists]
  constructor
  · rintro ⟨k, y, hy⟩
    exact (evaln_sound (show y ∈ evaln k c 0 from hy)).1
  · intro hc
    obtain ⟨k, hk⟩ := evaln_complete.mp (Part.get_mem hc)
    exact ⟨k, _, hk⟩

/--
**A free abelianized extension with decidable word problem and undecidable conjugacy problem.**
There are a natural number $n$ and a recursively enumerable normal subgroup $R$ of the free group
$F$ on $n$ generators for which one can decide whether a word represents the identity of $F/[R,R]$,
but no algorithm decides whether two words represent conjugate elements of this quotient.

The negative answer to part (c) is due to M. I.
Anokhin, On the word problem and the conjugacy problem for groups of the form F/V(R), Math. Notes 61
(1997), no. 1, 3–8, abstract (both results stated there).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.98 (V. E.
Shpil'rain) (not read; unverified); resolution: M. I. Anokhin, Math. Notes 61 (1997), no. 1, 3-8.
-/
public theorem metabelianizationWordProblemSolvesConjugacy_refuted :
    ¬ metabelianizationWordProblemSolvesConjugacy := by
  intro h
  have he : IsRecursivelyEnumerable rels := ComputablePred.to_re word_rels
  have hw := (wordProblemIffMetabelianization_holds 4 rels relsNormal he).mp word_rels
  exact halts_undecidable ((comp_test (h 4 rels relsNormal he hw)).of_eq fun n =>
    ⟨halts_of_test n, test_of_halts n⟩)

end MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted
