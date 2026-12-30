/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OneRelatorNormalBasis
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Staggered families of cyclic words on a graph
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted
namespace FiniteCovers
namespace Staggered

variable {V E A : Type} [Group A]

abbrev Word (E : Type) := List (E × Bool)

def Runs (g : E → V × V) : V → Word E → V → Prop
  | x, [], y => x = y
  | x, (e, b) :: l, y => x = (if b then (g e).1 else (g e).2) ∧
      Runs g (if b then (g e).2 else (g e).1) l y

def InEdges (P : Set E) (l : Word E) : Prop := ∀ e ∈ l.map Prod.fst, e ∈ P

def Potential (g : E → V × V) (P : Set E) (a : E → A) : Prop :=
  ∃ f : V → A, ∀ e ∈ P, a e = f (g e).1 * (f (g e).2)⁻¹

def Forest (g : E → V × V) (P : Set E) : Prop :=
  ∀ {H : Type} [Group H] (a : E → H), Potential g P a

variable {g : E → V × V} {P : Set E} {l u v : Word E} {x y : V}

theorem Runs.append_iff : Runs g x (u ++ v) y ↔ ∃ z, Runs g x u z ∧ Runs g z v y := by
  induction u generalizing x with
  | nil => simp [Runs]
  | cons d u ih =>
    cases d
    simp only [List.cons_append, Runs, ih]
    grind

theorem Runs.telescope (h : Runs g x l y) (hl : InEdges P l) {a : E → A} {f : V → A}
    (ha : ∀ e ∈ P, a e = f (g e).1 * (f (g e).2)⁻¹) : pathProd a l = f x * (f y)⁻¹ := by
  induction l generalizing x with
  | nil => change x = y at h; simp [pathProd, h]
  | cons d l ih =>
    rcases d with ⟨e, b⟩
    have he : e ∈ P := hl e (by simp)
    have h' : InEdges P l := fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)
    rw [Runs] at h
    rw [pathProd, ha e he, h.1, ih h.2 h']
    cases b <;> simp [mul_assoc]

theorem Runs.eq_one (h : Runs g x l x) (hl : InEdges P l) {a : E → A}
    (ha : Potential g P a) : pathProd a l = 1 := by
  obtain ⟨f, hf⟩ := ha
  rw [h.telescope hl hf, mul_inv_cancel]

theorem prod_of : pathProd FreeGroup.of l = FreeGroup.mk l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rcases d with ⟨e, b⟩
    rw [pathProd, ih]
    cases b <;> rfl

theorem Runs.forest_nil (h : Runs g x l x) (hl : InEdges P l) (hf : Forest g P)
    (hr : FreeGroup.IsReduced l) : l = [] := by
  classical
  have he := h.eq_one hl (hf (FreeGroup.of : E → FreeGroup E))
  rw [prod_of] at he
  have he' := congrArg FreeGroup.toWord he
  rw [FreeGroup.toWord_mk, hr.reduce_eq] at he'
  exact he'

theorem Runs.no_repeat (h : Runs g x l y) (hl : InEdges P l) (hf : Forest g P)
    (hr : FreeGroup.IsReduced l) : (l.map Prod.fst).Nodup := by
  induction l generalizing x with
  | nil => simp
  | cons d l ih =>
    rcases d with ⟨e, b⟩
    have h' : InEdges P l := fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)
    rw [Runs] at h
    have hr' := hr.infix (show l <:+: (e, b) :: l from ⟨[(e,b)], [], by simp⟩)
    refine List.nodup_cons.mpr ⟨?_, ih h.2 h' hr'⟩
    intro hm
    obtain ⟨⟨j, c⟩, hj, he⟩ := List.mem_map.mp hm
    change j = e at he
    subst j
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hj
    obtain ⟨z, hu, hz⟩ := Runs.append_iff.mp h.2
    rw [Runs] at hz
    by_cases eq : b = c
    · subst c
      have hu' : Runs g x ((e, b) :: u) x := by
        rw [Runs]
        exact ⟨h.1, (hz.1.trans h.1.symm) ▸ hu⟩
      have he' : InEdges P ((e, b) :: u) := by
        intro i hi
        apply hl
        simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hi ⊢
        grind
      have := hu'.forest_nil he' hf (hr.infix ⟨[], (e, b) :: v, rfl⟩)
      simp at this
    · have hzc : z = if b then (g e).2 else (g e).1 := by
        rw [hz.1]; cases b <;> cases c <;> simp_all
      rw [hzc] at hu
      have he' : InEdges P u := by
        intro i hi
        exact h' _ (by simp [hi])
      have hnil := hu.forest_nil he' hf (hr'.infix ⟨[], (e, c) :: v, rfl⟩)
      subst u
      exact eq ((FreeGroup.isReduced_cons_cons.mp hr).1 rfl)

def Rootless (l : Word E) : Prop :=
  ¬ ∃ (s : FreeGroup E) (k : ℕ), 2 ≤ k ∧ FreeGroup.mk l = s ^ k

theorem rootless_rotate (h : Rootless (u ++ v)) : Rootless (v ++ u) := by
  rintro ⟨s, k, hk, hs⟩
  have hc : IsConj (FreeGroup.mk (v ++ u)) (FreeGroup.mk (u ++ v)) := by
    refine isConj_iff.mpr ⟨FreeGroup.mk u, ?_⟩
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [hs] at hc
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  refine h ⟨MulAut.conj c s, k, hk, ?_⟩
  rw [← map_pow]
  exact hc.symm

theorem cyclic_rotate (h : FreeGroup.IsCyclicallyReduced (u ++ v)) :
    FreeGroup.IsReduced (v ++ u) := by
  apply (h.flatten_replicate 2).isReduced.infix
  exact ⟨u, v, by simp [List.replicate_succ, List.append_assoc]⟩

theorem split_edge {e : E} (h : e ∈ l.map Prod.fst) :
    ∃ (u v : Word E) (b : Bool), l = u ++ (e, b) :: v ∧ e ∉ u.map Prod.fst := by
  induction l with
  | nil => simp at h
  | cons p t ih =>
    rcases p with ⟨a, c⟩
    by_cases he : e = a
    · exact ⟨[], t, c, by simp [he]⟩
    obtain ⟨u, v, b, eq, hu⟩ := ih (by simpa [he] using h)
    exact ⟨(a, c) :: u, v, b, by simp [eq, he, hu]⟩

theorem Runs.forest_unique (hu : Runs g x u y) (hv : Runs g x v y)
    (hU : InEdges P u) (hV : InEdges P v) (hf : Forest g P)
    (ru : FreeGroup.IsReduced u) (rv : FreeGroup.IsReduced v) : u = v := by
  classical
  obtain ⟨f, h⟩ := hf (FreeGroup.of : E → FreeGroup E)
  have e := (hu.telescope hU h).trans (hv.telescope hV h).symm
  rw [prod_of, prod_of] at e
  simpa only [FreeGroup.toWord_mk, ru.reduce_eq, rv.reduce_eq] using congrArg FreeGroup.toWord e

theorem InEdges.append_iff : InEdges P (u ++ v) ↔ InEdges P u ∧ InEdges P v := by
  simp only [InEdges, List.map_append, List.mem_append]
  grind

theorem InEdges.cons_iff {e : E} {b : Bool} :
    InEdges P ((e, b) :: l) ↔ e ∈ P ∧ InEdges P l := by
  simp only [InEdges, List.map_cons, List.mem_cons]
  grind

theorem InEdges.drop {e : E} (h : InEdges P l) (he : e ∉ l.map Prod.fst) :
    InEdges (P \ {e}) l := by
  intro a ha
  exact ⟨h a ha, fun (eq : a = e) ↦ he (eq ▸ ha)⟩

/-- A reduced closed path through a single extra edge of a forest is a positive power
of a closed path traversing that edge once, when it starts at that edge. -/
theorem rooted_cycles {e : E} {b : Bool} (hf : Forest g (P \ {e})) (n : ℕ) :
    ∀ (l : Word E) (x : V), l.length ≤ n → Runs g x ((e, b) :: l) x → InEdges P l →
      FreeGroup.IsReduced ((e, b) :: l) →
      ∃ (u : Word E) (k : ℕ), Runs g x ((e, b) :: u) x ∧ InEdges (P \ {e}) u ∧
        FreeGroup.IsReduced u ∧
        FreeGroup.mk ((e, b) :: l) = FreeGroup.mk ((e, b) :: u) ^ (k + 1) ∧
        (k = 0 → l = u) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l x hn h hl hr
    by_cases hm : e ∈ l.map Prod.fst
    · obtain ⟨u, v, c, rfl, hu⟩ := split_edge hm
      obtain ⟨hU, hV⟩ := InEdges.append_iff.mp hl
      have hU' := hU.drop hu
      have ru := hr.infix (show u <:+: (e, b) :: (u ++ (e,c) :: v) from ⟨[(e,b)], (e,c) :: v, rfl⟩)
      rw [Runs] at h
      obtain ⟨z, hpath, hz⟩ := Runs.append_iff.mp h.2
      have ze : z = if c then (g e).1 else (g e).2 := by rw [Runs] at hz; exact hz.1
      have hbc : b = c := by
        by_contra hne
        have eq : z = if b then (g e).2 else (g e).1 := by
          rw [ze]; cases b <;> cases c <;> simp_all
        rw [eq] at hpath
        have hnil := hpath.forest_nil hU' hf ru
        subst u
        exact hne ((FreeGroup.isReduced_cons_cons.mp hr).1 rfl)
      subst c
      have ez : z = x := ze.trans h.1.symm
      rw [ez] at hpath hz
      have rv := hr.infix (show (e, b) :: v <:+: (e, b) :: (u ++ (e, b) :: v) from
        ⟨(e, b) :: u, [], by simp⟩)
      obtain ⟨a, k, ha, hA, ra, hpow, _⟩ := ih v.length (by simp at hn; omega) v x le_rfl hz
        (InEdges.cons_iff.mp hV).2 rv
      rw [Runs] at ha
      have eq := hpath.forest_unique ha.2 hU' hA hf ru ra
      subst a
      refine ⟨u, k + 1, by rw [Runs]; exact ⟨h.1, hpath⟩, hU', ru, ?_, by simp⟩
      rw [pow_succ', ← hpow, FreeGroup.mul_mk]
      rfl
    · exact ⟨l, 0, h, hl.drop hm, hr.infix ⟨[(e,b)], [], by simp⟩, by simp, by simp⟩

theorem Runs.simple_of_forest {e : E} (h : Runs g x l x) (hl : InEdges P l)
    (hr : FreeGroup.IsCyclicallyReduced l) (hp : Rootless l) (he : e ∈ l.map Prod.fst)
    (hf : Forest g (P \ {e})) : (l.map Prod.fst).Nodup := by
  obtain ⟨u, v, b, rfl, _⟩ := split_edge he
  obtain ⟨y, hu, hv⟩ := Runs.append_iff.mp h
  have h' : Runs g y ((e, b) :: (v ++ u)) y := Runs.append_iff.mpr ⟨x, hv, hu⟩
  obtain ⟨hU, hV⟩ := InEdges.append_iff.mp hl
  have hl' : InEdges P (v ++ u) := InEdges.append_iff.mpr ⟨(InEdges.cons_iff.mp hV).2, hU⟩
  obtain ⟨a, k, ha, hA, ra, hpow, hi⟩ :=
    rooted_cycles hf _ _ _ le_rfl h' hl' (cyclic_rotate hr)
  have hk : k = 0 := by
    by_contra hn
    exact rootless_rotate hp ⟨_, k + 1, by omega, hpow⟩
  rw [List.map_append, List.nodup_append_comm, ← List.map_append, List.cons_append, hi hk]
  rw [Runs] at ha
  exact List.nodup_cons.mpr ⟨fun h ↦ (hA e h).2 rfl, ha.2.no_repeat hA hf ra⟩

section Voltages

def voltage (a : E → ℚ) : Word E → ℚ
  | [] => 0
  | (i, b) :: l => (if b then a i else -a i) + voltage a l

def Exact (g : E → V × V) (P : Set E) (a : E → ℚ) : Prop :=
  ∃ f : V → ℚ, ∀ e ∈ P, a e = f (g e).1 - f (g e).2

theorem voltage_linear (a b : E → ℚ) (c : ℚ) (l : Word E) :
    voltage (fun e ↦ a e + c * b e) l = voltage a l + c * voltage b l := by
  induction l with
  | nil => simp [voltage]
  | cons p l ih => rcases p with ⟨i, _ | _⟩ <;> simp [voltage, ih] <;> ring

theorem voltage_congr (a b : E → ℚ) (l : Word E)
    (h : ∀ e ∈ l.map Prod.fst, a e = b e) : voltage a l = voltage b l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases p
    simp only [List.map_cons, List.mem_cons] at h
    rw [voltage, voltage, h _ (.inl rfl), ih fun i hi ↦ h i (.inr hi)]

theorem voltage_zero (a : E → ℚ) (l : Word E)
    (h : ∀ e ∈ l.map Prod.fst, a e = 0) : voltage a l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases p
    simp only [List.map_cons, List.mem_cons] at h
    rw [voltage, h _ (.inl rfl), ih fun i hi ↦ h i (.inr hi)]
    simp

open Classical in
noncomputable def signal (e i : E) : ℚ := if i = e then 1 else 0

@[simp] theorem signal_self (e : E) : signal e e = 1 := by simp [signal]

theorem signal_off {i e : E} (h : i ≠ e) : signal e i = 0 := by simp [signal, h]

theorem forest_of_exact (hfin : P.Finite) (hex : ∀ a, Exact g P a) : Forest g P := by
  classical
  induction P, hfin using Set.Finite.induction_on with
  | empty => exact fun a ↦ ⟨fun _ ↦ 1, by simp⟩
  | @insert e S he hfin ih =>
    have hs : Forest g S := ih fun a ↦ by
      obtain ⟨f, h⟩ := hex a
      exact ⟨f, fun i hi ↦ h i (Set.mem_insert_of_mem _ hi)⟩
    obtain ⟨k, hk⟩ := hex (signal e)
    have ne : k (g e).1 ≠ k (g e).2 := by
      intro eq
      simpa [eq] using hk e (Set.mem_insert _ _)
    intro D _ a
    obtain ⟨f, hf⟩ := hs a
    let y := (f (g e).1)⁻¹ * a e * f (g e).2
    refine ⟨fun v ↦ f v * (if k v = k (g e).1 then y else 1), ?_⟩
    rintro i (rfl | hi)
    · simp [ne.symm, y, mul_assoc]
    · have ne' : i ≠ e := fun eq ↦ he (eq ▸ hi)
      have eq := hk i (Set.mem_insert_of_mem _ hi)
      rw [signal_off ne'] at eq
      by_cases hh : k (g i).2 = k (g e).1 <;>
        simp [sub_eq_zero.mp eq.symm, hf i hi, mul_assoc, hh]

/-- Suppose a function on the vertices has equal values at the two ends of each edge in `P`.
On a path using only edges in `P`, the value at the final vertex and at the positive origin of
each traversed edge equals the value at the starting vertex. -/
theorem Runs.level {f : V → ℚ} (h : Runs g x l y) (hl : InEdges P l)
    (hk : ∀ e ∈ P, f (g e).1 = f (g e).2) :
    f x = f y ∧ InEdges {e | e ∈ P ∧ f (g e).1 = f x} l := by
  induction l generalizing x with
  | nil => change x = y at h; simp [h, InEdges]
  | cons p l ih =>
    rcases p with ⟨e, b⟩
    rw [Runs] at h
    obtain ⟨he, hl⟩ := InEdges.cons_iff.mp hl
    obtain ⟨h1, h2⟩ := ih h.2 hl
    have h3 := hk e he
    rw [InEdges.cons_iff, h.1]
    cases b <;> simp_all only [↓reduceIte, Bool.false_eq_true, Set.mem_ofPred_eq, and_self]

private theorem occurs_opp {e : E} {b : Bool} {a : V} (f : V → ℚ)
    (hk : ∀ i ∈ P, signal e i = f (g i).1 - f (g i).2)
    (hl : InEdges P ((e, b) :: l)) (h : Runs g a ((e, b) :: l) a) : (e, !b) ∈ l := by
  by_contra no
  have he := hk e (InEdges.cons_iff.mp hl).1
  rw [signal_self] at he
  have H : ∀ (u : Word E) (x y : V), InEdges P u → Runs g x u y → (e, !b) ∉ u →
      if b then f y ≤ f x else f x ≤ f y := by
    intro u
    induction u with
    | nil => intro x y _ eq _; change x = y at eq; simp [eq]
    | cons p u ih =>
      rcases p with ⟨i, c⟩
      intro x y ha hr hn
      rw [Runs] at hr
      obtain ⟨hi, hu⟩ := InEdges.cons_iff.mp ha
      have ht := ih _ _ hu hr.2 (fun h ↦ hn (List.mem_cons_of_mem _ h))
      rw [hr.1]
      have eq := hk i hi
      by_cases hne : i = e
      · subst i
        cases b <;> cases c <;> simp at hn ht ⊢ <;> linarith
      · rw [signal_off hne] at eq
        cases b <;> cases c <;> simp at hn ht ⊢ <;> linarith
  rw [Runs] at h
  have key := H _ _ _ (InEdges.cons_iff.mp hl).2 h.2 no
  rw [h.1] at key
  cases b <;> simp at key <;> linarith

private theorem bridge_obstruction {e : E} (f : V → ℚ)
    (hk : ∀ i ∈ P, signal e i = f (g i).1 - f (g i).2)
    (h : Runs g x l x) (hl : InEdges P l) (hr : FreeGroup.IsCyclicallyReduced l)
    (he : e ∈ l.map Prod.fst) (a : ℚ) (ha : a = f (g e).1 ∨ a = f (g e).2) :
    ¬ Forest g {i | i ∈ P \ {e} ∧ f (g i).1 = a} := by
  intro hf
  obtain ⟨u, v, b, hsplit, _⟩ := split_edge he
  have both : (e, true) ∈ l ∧ (e, false) ∈ l := by
    subst l
    obtain ⟨y, hu, hv⟩ := Runs.append_iff.mp h
    have hr' : Runs g y ((e,b) :: (v ++ u)) y := Runs.append_iff.mpr ⟨x, hv, hu⟩
    obtain ⟨hU, hV⟩ := InEdges.append_iff.mp hl
    have hl' : InEdges P ((e,b) :: (v ++ u)) := InEdges.append_iff.mpr ⟨hV, hU⟩
    have key := occurs_opp f hk hl' hr'
    cases b <;> simp at key ⊢ <;> tauto
  obtain ⟨k, hem, hval⟩ : ∃ k : Bool, (e, k) ∈ l ∧ a = f (if k then (g e).2 else (g e).1) := by
    rcases ha with ha | ha
    · exact ⟨false, both.2, ha⟩
    · exact ⟨true, both.1, ha⟩
  obtain ⟨c, d, rfl⟩ := List.append_of_mem hem
  obtain ⟨y, hc, hd⟩ := Runs.append_iff.mp h
  have h' : Runs g y ((e,k) :: (d ++ c)) y := Runs.append_iff.mpr ⟨x, hd, hc⟩
  have red : FreeGroup.IsReduced ((e,k) :: (d ++ c)) := cyclic_rotate hr
  obtain ⟨hC, hD⟩ := InEdges.append_iff.mp hl
  have in' : InEdges P (d ++ c) := InEdges.append_iff.mpr ⟨(InEdges.cons_iff.mp hD).2, hC⟩
  have hm : e ∈ (d ++ c).map Prod.fst := List.mem_map.mpr ⟨(e, !k),
    occurs_opp f hk (InEdges.cons_iff.mpr ⟨hl _ he, in'⟩) h', rfl⟩
  obtain ⟨m, n, j, heq, hm⟩ := split_edge hm
  rw [heq] at red in' h'
  rw [Runs] at h'
  obtain ⟨z, h1, h2⟩ := Runs.append_iff.mp h'.2
  rw [Runs] at h2
  have hmk := (InEdges.append_iff.mp in').1.drop hm
  have hz := h1.level (f := f) hmk fun i hi ↦ by
    have := hk i hi.1
    rw [signal_off (show i ≠ e from hi.2)] at this
    exact sub_eq_zero.mp this.symm
  have neq : f (g e).1 ≠ f (g e).2 := by
    intro eq
    simpa [eq] using hk e (hl _ he)
  have hkj : k ≠ j := by
    intro eq
    have he := hz.1
    rw [h2.1, eq] at he
    cases j <;> simp [neq, neq.symm] at he
  have eq : z = if k then (g e).2 else (g e).1 := by
    rw [h2.1]; cases k <;> cases j <;> simp_all
  rw [eq] at h1
  rw [hval] at hf
  have hnil := h1.forest_nil hz.2 hf (red.infix ⟨[(e,k)], (e,j) :: n, rfl⟩)
  subst m
  exact hkj ((FreeGroup.isReduced_cons_cons.mp red).1 rfl)

end Voltages

section Collapse

variable {I : Type} [LinearOrder E] {J : Finset I} {w : I → Word E} {lo hi : I → E}

/-- The least and greatest edges of the faces have the same strict order. -/
structure Family (g : E → V × V) (P : Set E) (J : Finset I) (w : I → Word E)
    (lo hi : I → E) : Prop where
  finite : P.Finite
  loop : ∀ i ∈ J, ∃ v, Runs g v (w i) v
  edges : ∀ i ∈ J, InEdges P (w i)
  reduced : ∀ i ∈ J, FreeGroup.IsCyclicallyReduced (w i)
  rootless : ∀ i ∈ J, Rootless (w i)
  low : ∀ i ∈ J, lo i ∈ (w i).map Prod.fst
  high : ∀ i ∈ J, hi i ∈ (w i).map Prod.fst
  bounds : ∀ i ∈ J, ∀ e ∈ (w i).map Prod.fst, lo i ≤ e ∧ e ≤ hi i
  stagger : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
    (lo i < lo j ∧ hi i < hi j) ∨ (lo j < lo i ∧ hi j < hi i)

omit [LinearOrder E] in
def Tight (g : E → V × V) (P : Set E) (J : Finset I) (w : I → Word E) : Prop :=
  ∀ a : E → ℚ, (∀ i ∈ J, voltage a (w i) = 0) → Exact g P a

structure Collapses (g : E → V × V) (P : Set E) (J : Finset I) (w : I → Word E) : Prop where
  simple : ∀ i ∈ J, ((w i).map Prod.fst).Nodup
  exactness : ∀ {H : Type} [Group H] (a : E → H), (∀ i ∈ J, pathProd a (w i) = 1) →
    Potential g P a

theorem Family.restrict (F : Family g P J w lo hi) {K : Finset I} (hK : K ⊆ J)
    {Q : Set E} (hQ : Q ⊆ P) (h : ∀ i ∈ K, InEdges Q (w i)) : Family g Q K w lo hi :=
  ⟨F.finite.subset hQ, fun i hi ↦ F.loop i (hK hi), h,
    fun i hi ↦ F.reduced i (hK hi), fun i hi ↦ F.rootless i (hK hi),
    fun i hi ↦ F.low i (hK hi), fun i hi ↦ F.high i (hK hi),
    fun i hi ↦ F.bounds i (hK hi), fun i hi j hj ↦ F.stagger i (hK hi) j (hK hj)⟩

theorem Family.upper_forest (F : Family g P J w lo hi) (C : Collapses g P J w)
    {Q : Set E} (sub : Q ⊆ P) (away : ∀ j ∈ J, lo j ∉ Q) : Forest g Q := by
  let l : J → Word E := fun j ↦ w j.val
  let p : J → E := fun j ↦ lo j.val
  have ht : Triangular l p := by
    refine ⟨fun i ↦ C.simple _ i.property, fun i ↦ F.low _ i.property, ?_⟩
    let m (j : J) := J.filter (fun i ↦ p j ≤ lo i)
    refine Subrelation.wf ?_ (measure (fun j ↦ (m j).card)).wf
    rintro i j ⟨ne, he⟩
    have lt : p j < p i := by
      have h := (F.bounds j.val j.property _ he).1
      rcases F.stagger i.val i.property j.val j.property (fun e ↦ ne (Subtype.ext e)) with a | b
      · exact (not_lt.mpr h a.1).elim
      · exact b.1
    apply Finset.card_lt_card
    refine ⟨fun k hk ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨hk', h'⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk', lt.le.trans h'⟩
    · exact not_le.mpr lt (Finset.mem_filter.mp (h (show j.val ∈ m j from
        Finset.mem_filter.mpr ⟨j.property, le_rfl⟩))).2
  intro H _ a
  obtain ⟨b, hb, hrel⟩ := ht.solve a (fun _ ↦ 1)
  obtain ⟨f, hf⟩ := C.exactness b fun i h ↦ hrel ⟨i, h⟩
  refine ⟨f, fun e he ↦ ?_⟩
  have ne : e ∉ Set.range p := by
    rintro ⟨j, rfl⟩
    exact away _ j.property he
  rw [← hb e ne, hf e (sub he)]

omit [LinearOrder E] in
theorem lift_potential {e : E} {a : E → A} (h : Potential g (P \ {e}) a)
    (run : Runs g x l x) (rel : pathProd a l = 1) (hl : InEdges P l)
    (he : e ∈ l.map Prod.fst) (hn : (l.map Prod.fst).Nodup) : Potential g P a := by
  obtain ⟨f, hf⟩ := h
  let b (i : E) := f (g i).1 * (f (g i).2)⁻¹
  have hb := run.eq_one hl (show Potential g P b from ⟨f, fun _ _ ↦ rfl⟩)
  obtain ⟨z, hz⟩ := pathProd_solve _ _ hn he b 1
  refine ⟨f, ?_⟩
  intro j hj
  by_cases hje : j = e
  · subst j
    exact ((hz a fun i hi ne ↦ hf _ ⟨hl _ hi, ne⟩).mp rel).trans ((hz b (by simp)).mp hb).symm
  · exact hf _ ⟨hj, hje⟩

omit [LinearOrder E] in
theorem tight_delete {j : I} [DecidableEq I] {e : E} (h : Tight g P J w)
    (nz : voltage (signal e) (w j) ≠ 0)
    (skip : ∀ i ∈ J.erase j, e ∉ (w i).map Prod.fst) : Tight g (P \ {e}) (J.erase j) w := by
  intro a ha
  let c := -voltage a (w j) / voltage (signal e) (w j)
  have he : ∀ i ∈ J, voltage (fun k ↦ a k + c * signal e k) (w i) = 0 := by
    intro i hi
    rw [voltage_linear]
    by_cases eq : i = j
    · subst i
      rw [show c = _ from rfl, div_mul_cancel₀ _ nz, add_neg_cancel]
    · have hem := Finset.mem_erase.mpr ⟨eq, hi⟩
      rw [ha i hem, voltage_zero (signal e) (w i)
        (fun k hk ↦ signal_off (fun he ↦ skip i hem (he ▸ hk)))]
      simp
  obtain ⟨f, hf⟩ := h _ he
  exact ⟨f, fun i hi ↦ by simpa [signal_off (show i ≠ e from hi.2)] using hf i hi.1⟩

omit [LinearOrder E] in
private theorem one_tight_side [DecidableEq I] {j : I} {Q R : Set E}
    (h : Tight g P J w) (hQ : Q ⊆ P) (hR : R ⊆ P) (disj : ∀ i ∈ Q, i ∉ R)
    (faces : ∀ i ∈ J.erase j, (InEdges Q (w i) ∨ ∀ k ∈ (w i).map Prod.fst, k ∉ Q) ∧
      (InEdges R (w i) ∨ ∀ k ∈ (w i).map Prod.fst, k ∉ R)) :
    (∃ K ⊆ J.erase j, (∀ i ∈ K, InEdges Q (w i)) ∧ Tight g Q K w) ∨
    (∃ K ⊆ J.erase j, (∀ i ∈ K, InEdges R (w i)) ∧ Tight g R K w) := by
  classical
  by_contra! bad
  have get {L : Set E} (sub : L ⊆ P)
      (hbad : ∀ K ⊆ J.erase j, (∀ i ∈ K, InEdges L (w i)) → ¬ Tight g L K w)
      (hl : ∀ i ∈ J.erase j, InEdges L (w i) ∨ ∀ k ∈ (w i).map Prod.fst, k ∉ L) :
      ∃ a : E → ℚ, (∀ i ∈ J.erase j, voltage a (w i) = 0) ∧ ¬ Exact g L a ∧
        (∀ k ∉ L, a k = 0) ∧ voltage a (w j) ≠ 0 := by
    let K := (J.erase j).filter fun i ↦ InEdges L (w i)
    have hn := hbad K (Finset.filter_subset _ _) fun _ hi ↦ (Finset.mem_filter.mp hi).2
    unfold Tight at hn
    push Not at hn
    obtain ⟨a, ha, hne⟩ := hn
    let b (k : E) := if k ∈ L then a k else 0
    have h1 : ∀ i ∈ J.erase j, voltage b (w i) = 0 := by
      intro i hi
      rcases hl i hi with ins | out
      · exact (voltage_congr b a (w i) fun k hk ↦ by simp [b, ins k hk]).trans
          (ha _ (Finset.mem_filter.mpr ⟨hi, ins⟩))
      · exact voltage_zero _ _ fun k hk ↦ by simp [b, out k hk]
    have h2 : ¬ Exact g L b := by
      rintro ⟨f, hf⟩
      exact hne ⟨f, fun k hk ↦ by simpa [b, hk] using hf k hk⟩
    refine ⟨b, h1, h2, fun k hk ↦ by simp [b, hk], ?_⟩
    intro eq
    obtain ⟨f, hf⟩ := h b fun i hi ↦ by
      by_cases he : i = j
      · subst i; exact eq
      · exact h1 i (Finset.mem_erase.mpr ⟨he, hi⟩)
    apply h2
    exact ⟨f, fun k hk ↦ hf k (sub hk)⟩
  obtain ⟨a, ha, hne, _, _⟩ := get hQ bad.1 (fun i hi ↦ (faces i hi).1)
  obtain ⟨b, hb, _, hb', nz⟩ := get hR bad.2 (fun i hi ↦ (faces i hi).2)
  let c := -voltage a (w j) / voltage b (w j)
  have hc : ∀ i ∈ J, voltage (fun k ↦ a k + c * b k) (w i) = 0 := by
    intro i hi
    rw [voltage_linear]
    by_cases he : i = j
    · subst i
      unfold c
      rw [div_mul_cancel₀ _ nz, add_neg_cancel]
    · have hi' := Finset.mem_erase.mpr ⟨he, hi⟩
      rw [ha i hi', hb i hi', mul_zero, add_zero]
  obtain ⟨f, hf⟩ := h _ hc
  exact hne ⟨f, fun k hk ↦ by simpa [hb' k (disj k hk)] using hf k (hQ hk)⟩

/-- A finite staggered family of cyclically reduced non-powers, on a finite graph with
no nontrivial rational character vanishing on the faces, has simple faces and trivial
holonomy in every group. -/
theorem Family.collapse (F : Family g P J w lo hi) (h : Tight g P J w) : Collapses g P J w := by
  classical
  induction J using Finset.strongInductionOn generalizing P with
  | _ J ih =>
    by_cases hn : J.Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hn] at h ⊢
      have hf : Forest g P := forest_of_exact F.finite (fun a ↦ h a (by simp))
      exact ⟨by simp, fun a _ ↦ hf a⟩
    obtain ⟨j, hj, max⟩ := J.exists_max_image hi hn
    let e := hi j
    have mem : e ∈ (w j).map Prod.fst := F.high _ hj
    have skip (i : I) (hi' : i ∈ J.erase j) : e ∉ (w i).map Prod.fst ∧ lo i < lo j := by
      obtain ⟨ne, hJ⟩ := Finset.mem_erase.mp hi'
      rcases F.stagger i hJ j hj ne with hlt | hgt
      · exact ⟨fun he ↦ (not_le.mpr hlt.2) (F.bounds i hJ _ he).2, hlt.1⟩
      · exact (not_le.mpr hgt.2 (max i hJ)).elim
    have less := Finset.erase_ssubset hj
    let L := {k | k ∈ P ∧ lo j ≤ k}
    have le : InEdges L (w j) := fun k hk ↦ ⟨F.edges _ hj _ hk, (F.bounds _ hj _ hk).1⟩
    have hdel (i : I) (hi' : i ∈ J.erase j) : InEdges (P \ {e}) (w i) :=
      (F.edges _ (Finset.mem_of_mem_erase hi')).drop (skip _ hi').1
    obtain ⟨x, run⟩ := F.loop _ hj
    by_cases hv : voltage (signal e) (w j) = 0
    · exfalso
      obtain ⟨f, hf⟩ := h (signal e) fun i hi' ↦ by
        by_cases he : i = j
        · exact he.symm ▸ hv
        · exact voltage_zero _ _ fun k hk ↦ signal_off fun eq ↦
            (skip i (Finset.mem_erase.mpr ⟨he, hi'⟩)).1 (eq ▸ hk)
      let B (a : ℚ) := {k | k ∈ P \ {e} ∧ f (g k).1 = a}
      have sides (a : ℚ) (i : I) (hi' : i ∈ J.erase j) :
          InEdges (B a) (w i) ∨ ∀ k ∈ (w i).map Prod.fst, k ∉ B a := by
        obtain ⟨z, hz⟩ := F.loop i (Finset.mem_of_mem_erase hi')
        have key := (hz.level (f := f) (hdel i hi') (fun k hk ↦ by
          have eq := hf k hk.1
          rw [signal_off (show k ≠ e from hk.2)] at eq
          exact sub_eq_zero.mp eq.symm)).2
        by_cases eq : f z = a
        · subst a; exact .inl key
        · exact .inr fun k hk hka ↦ eq ((key k hk).2.symm.trans hka.2)
      have ne : f (g e).1 ≠ f (g e).2 := by
        intro eq
        simpa [eq] using hf e (F.edges _ hj e mem)
      have impossible (a : ℚ) (ha : a = f (g e).1 ∨ a = f (g e).2)
          (K : Finset I) (hK : K ⊆ J.erase j) (hk : ∀ i ∈ K, InEdges (B a) (w i))
          (ht : Tight g (B a) K w) : False := by
        have sub : K ⊆ J := hK.trans less.1
        have HK : K ⊂ J := ⟨sub, fun rev ↦ less.2 (rev.trans hK)⟩
        have FF := F.restrict (Q := B a) sub (fun k h ↦ h.1.1) hk
        have C := ih K HK FF ht
        apply bridge_obstruction (P := L) f (fun k hk ↦ hf k hk.1) run le (F.reduced j hj) mem a ha
        exact FF.upper_forest (Q := {i | i ∈ L \ {e} ∧ f (g i).1 = a}) C
          (fun _ hk ↦ ⟨⟨hk.1.1.1, hk.1.2⟩, hk.2⟩)
          fun i hi' h' ↦ not_le.mpr (skip i (hK hi')).2 h'.1.1.2
      rcases one_tight_side (j := j) (Q := B (f (g e).1)) (R := B (f (g e).2)) h
          (fun _ h ↦ h.1.1) (fun _ h ↦ h.1.1) (fun k hk hk' ↦ ne (hk.2.symm.trans hk'.2))
          (fun i hi' ↦ ⟨sides _ i hi', sides _ i hi'⟩) with ⟨K, hK, hk, ht⟩ | ⟨K, hK, hk, ht⟩
      · exact impossible _ (.inl rfl) K hK hk ht
      · exact impossible _ (.inr rfl) K hK hk ht
    · have FF := F.restrict less.1 Set.sdiff_subset hdel
      have C := ih _ less FF (tight_delete h hv fun i hi' ↦ (skip i hi').1)
      have forest : Forest g (L \ {e}) := FF.upper_forest (Q := L \ {e}) C
        (fun k hk ↦ ⟨hk.1.1, hk.2⟩) fun i hi' h' ↦ not_le.mpr (skip i hi').2 h'.1.2
      have simple := run.simple_of_forest le (F.reduced j hj) (F.rootless j hj) mem forest
      refine ⟨?_, ?_⟩
      · intro i hi'
        by_cases eq : i = j
        · subst i; exact simple
        · exact C.simple i (Finset.mem_erase.mpr ⟨eq, hi'⟩)
      · intro D _ a ha
        exact lift_potential (C.exactness a fun i hi' ↦ ha i (Finset.mem_of_mem_erase hi'))
          run (ha j hj) (F.edges j hj) mem simple

end Collapse

end Staggered
end FiniteCovers
end MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted
