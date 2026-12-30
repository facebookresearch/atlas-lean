/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterGroup.Encoding
public import CSLibExt.TheoryOfComputation.CounterGroup.Triangle
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Finite approximations by relations

Each identity in the image of a free group holds in every sufficiently large finite
approximation. This applies uniformly to the local identities of a fixed program.
-/

@[expose] public noncomputable section

namespace CounterGroup

open Subgroup Filter MulAut Cslib.Decidability

abbrev F (n : ℕ) := FreeGroup (Fin n)

variable {n : ℕ} {H : Type} [Group H] (ρ : F n →* H)

open Classical in
def rels (r : Finset (F n)) := r.filter (fun w => ρ w = 1)

abbrev Approx (r : Finset (F n)) := F n ⧸ normalClosure (rels ρ r : Set (F n))

abbrev project (r : Finset (F n)) : F n →* Approx ρ r :=
  QuotientGroup.mk' (normalClosure (rels ρ r : Set (F n)))

theorem reflect (r : Finset (F n)) (w : F n) (hw : project ρ r w = 1) : ρ w = 1 := by
  classical
  have h : normalClosure (rels ρ r : Set (F n)) ≤ ρ.ker := by
    apply normalClosure_le_normal
    exact fun x hx => (Finset.mem_filter.mp hx).2
  exact h ((QuotientGroup.eq_one_iff _).mp hw)

theorem force {x y : F n} (h : ρ x = ρ y) :
    ∀ᶠ r in atTop, project ρ r x = project ρ r y := by
  classical
  filter_upwards [eventually_ge_atTop ({x * y⁻¹} : Finset (F n))] with r hr
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply subset_normalClosure
  exact Finset.mem_filter.mpr ⟨hr (Finset.mem_singleton_self _), by simp [h]⟩

theorem force_commute {x y : F n} (h : Commute (ρ x) (ρ y)) :
    ∀ᶠ r in atTop, Commute (project ρ r x) (project ρ r y) := by
  simpa only [map_mul, Commute, SemiconjBy] using
    force ρ (x := x*y) (y := y*x) (by simp only [map_mul, h.eq])

theorem force_abelian {S : Set (F n)} (hf : S.Finite)
    (h : ∀ a ∈ S, ∀ b ∈ S, Commute (ρ a) (ρ b)) :
    ∀ᶠ r in atTop, Abelian (closure (project ρ r '' S)) := by
  have he : ∀ᶠ r in atTop, ∀ a ∈ S, ∀ b ∈ S, Commute (project ρ r a) (project ρ r b) :=
    (eventually_all_finite hf).mpr fun a ha => (eventually_all_finite hf).mpr fun b hb =>
      force_commute ρ (h a ha b hb)
  filter_upwards [he] with r hr
  have := isMulCommutative_closure (k := project ρ r '' S) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
    exact hr _ ha _ hb)
  exact fun _ hx _ hy => setLike_mul_comm hx hy

theorem map_conjugate {G : Type} [Group G] (φ : G →* H) (x y : G) :
    φ (conj x y) = conj (φ x) (φ y) := by simp [conj_apply]

theorem force_triangle {t s x : F n} (h : Triangle (ρ t) (ρ s) (ρ x)) :
    ∀ᶠ r in atTop, Triangle (project ρ r t) (project ρ r s) (project ρ r x) := by
  simpa only [Triangle, map_mul, map_conjugate] using
    force ρ (x := conj s x) (y := x * conj t x) (by rw [map_conjugate, map_mul, map_conjugate, h])

theorem force_compatible {t s x y : F n} (h : Compatible (ρ t) (ρ s) (ρ x) (ρ y)) :
    ∀ᶠ r in atTop, Compatible (project ρ r t) (project ρ r s) (project ρ r x) (project ρ r y) := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · filter_upwards [force_commute ρ a, force_commute ρ b] with _ ha hb using Or.inl ⟨ha,hb⟩
  · filter_upwards [force_commute ρ a, force_commute ρ b] with _ ha hb using Or.inr (.inl ⟨ha,hb⟩)
  · filter_upwards [force_triangle ρ a, force_triangle ρ b] with _ ha hb using Or.inr (.inr ⟨ha,hb⟩)

theorem force_rule (A : Tape (F n)) (j : ℕ) (a : CounterInstr) (h : (A.map ρ).rule j a) :
    ∀ᶠ r in atTop, (A.map (project ρ r)).rule j a := by
  have ht (i k) (φ : F n →* H) : φ (A.tick i (A.q k)) = (A.map φ).tick i ((A.map φ).q k) :=
    Tape.map_diff _ _ _ _
  have hc (i k) (φ : F n →* H) : φ (A.close i (A.q k)) = (A.map φ).close i ((A.map φ).q k) := by
    rw [Tape.close, Tape.map_diff, map_one]; rfl
  cases a with
  | inc i =>
    have e := force ρ (x := A.q j) (y := A.tick i (A.q (j+1))) (by rw [ht]; exact h)
    simpa only [Tape.rule, Tape.map, Function.comp_apply, Tape.tick, Tape.map_diff] using e
  | dec i =>
    have e := force ρ (x := A.close i (A.q j)) (y := A.close i (A.q (j+1)))
      (by rw [hc, hc]; exact h.1)
    have e' := force ρ (x := A.tick i (A.q j)) (y := A.q (j+1)) (by rw [ht]; exact h.2)
    simpa only [Tape.rule, Tape.map, Function.comp_apply, Tape.tick, Tape.close, Tape.map_diff,
      map_one] using e.and e'
  | jz i k =>
    have e := force ρ (x := A.close i (A.q j)) (y := A.close i (A.q k))
      (by rw [hc, hc]; exact h.1)
    have e' := force ρ (x := A.tick i (A.q j)) (y := A.tick i (A.q (j+1)))
      (by rw [ht, ht]; exact h.2)
    simpa only [Tape.rule, Tape.map, Function.comp_apply, Tape.tick, Tape.close, Tape.map_diff,
      map_one] using e.and e'

theorem force_rules (A : Tape (F n)) (p : List CounterInstr) (h : (A.map ρ).rules p)
    (halt : ∀ j, p.length ≤ j → A.q j = 1) :
    ∀ᶠ r in atTop, (A.map (project ρ r)).rules p := by
  have he : ∀ᶠ r in atTop, ∀ j : Fin p.length, (A.map (project ρ r)).rule j p[j] := by
    apply eventually_all.mpr; intro j
    exact force_rule ρ _ _ _ (h.1 _ _ (List.getElem?_eq_getElem j.isLt))
  filter_upwards [he] with r hr
  constructor
  · intro j a ha
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    exact hr ⟨j,hj⟩
  · intro j hj; simp [Tape.map, halt _ hj]

def mapped {G : Type} [Group G] (φ : G →* H) (l : List (G × G)) :=
  l.map fun d => (φ d.1, φ d.2)

theorem mapped_lines {G : Type} [Group G] (φ : G →* H) (l : List (G × G)) :
    lines (mapped φ l) = φ '' (lines l) := by
  induction l with
  | nil => simp [mapped, lines]
  | cons a l ih =>
    change lines ((φ a.1, φ a.2) :: mapped φ l) = _
    rw [lines, ih, lines, Set.image_insert_eq, Set.image_insert_eq]

theorem finite_lines {G : Type} (l : List (G × G)) : (lines l).Finite := by
  induction l with
  | nil => exact Set.finite_empty
  | cons a l ih => exact (ih.insert _).insert _

theorem Compatible.flip {x y t s : H} (h : Compatible t s x y) : Compatible t s y x := by
  unfold Compatible at *; tauto

theorem Grid.flip {x y : H} {l : List (H × H)} (h : Grid l x y) : Grid l y x := by
  intro g hg
  simpa only [inv_inv] using commute_conj_flip (h g⁻¹ (inv_mem hg))

theorem Grid.rest {x y t s : H} {l : List (H × H)} (h : Grid ((t,s)::l) x y) :
    Grid l x y ∧ Grid l x (conj t y) := by
  have sub : closure (lines l) ≤ closure (lines ((t,s)::l)) :=
    closure_mono fun a ha => by simp [lines, ha]
  refine ⟨fun g hg => h g (sub hg), fun g hg => ?_⟩
  rw [← MulAut.mul_apply, ← map_mul]
  exact h _ (mul_mem (sub hg) (subset_closure (by simp [lines])))

theorem force_grid (l : List (F n × F n)) (x y : F n)
    (ha : Abelian (closure (lines (mapped ρ l))))
    (hc : ∀ d ∈ l, Compatible (ρ d.1) (ρ d.2) (ρ x) (ρ y))
    (hg : Grid (mapped ρ l) (ρ x) (ρ y)) :
    ∀ᶠ r in atTop, Grid (mapped (project ρ r) l) (project ρ r x) (project ρ r y) := by
  induction l generalizing x y with
  | nil =>
    have he : Commute (ρ x) (ρ y) := by simpa using hg _ (one_mem _)
    filter_upwards [force_commute ρ he] with r hr
    intro g h; simp [mapped, lines] at h; subst g; simpa
  | cons d l ih =>
    obtain ⟨t,s⟩ := d
    have he : ∀ᶠ r in atTop, Abelian (closure (lines (mapped (project ρ r) ((t,s)::l)))) := by
      simp only [mapped_lines] at ha ⊢
      apply force_abelian ρ (finite_lines _)
      exact fun a ha' b hb' => ha _ (subset_closure ⟨a,ha',rfl⟩) _ (subset_closure ⟨b,hb',rfl⟩)
    change Abelian (closure (insert (ρ t) (insert (ρ s) (lines (mapped ρ l))))) at ha
    have sub : closure (lines (mapped ρ l)) ≤ closure (insert (ρ t) (insert (ρ s)
        (lines (mapped ρ l)))) := closure_mono fun a ha' => by simp [ha']
    have ha' : Abelian (closure (lines (mapped ρ l))) := fun _ h _ k => ha _ (sub h) _ (sub k)
    have hc' := fun d (hd : d ∈ l) => hc d (List.mem_cons_of_mem _ hd)
    have hct (d) (hd : d ∈ l) : Commute (ρ d.1) (ρ t) ∧ Commute (ρ d.2) (ρ t) := by
      have hd' : ρ d.1 ∈ lines (mapped ρ l) ∧ ρ d.2 ∈ lines (mapped ρ l) := by
        clear hc' hc ha' sub ha hg ih he
        induction l with
        | nil => simp at hd
        | cons a l ih =>
          change ρ d.1 ∈ insert (ρ a.1) (insert (ρ a.2) (lines (mapped ρ l))) ∧
            ρ d.2 ∈ insert (ρ a.1) (insert (ρ a.2) (lines (mapped ρ l)))
          rcases List.mem_cons.mp hd with rfl | h
          · simp
          · simp [(ih h).1, (ih h).2]
      exact ⟨ha _ (sub (subset_closure hd'.1)) _ (subset_closure (by simp)),
        ha _ (sub (subset_closure hd'.2)) _ (subset_closure (by simp))⟩
    change Grid ((ρ t, ρ s)::mapped ρ l) (ρ x) (ρ y) at hg
    have b := ih x (conj t y) ha' (by
      rw [map_conjugate]; exact fun d hd => (hc' d hd).move (hct d hd).1 (hct d hd).2)
      (by rw [map_conjugate]; exact hg.rest.2)
    have c := ih y (conj t x) ha' (by
      rw [map_conjugate]; exact fun d hd => (hc' d hd).flip.move (hct d hd).1 (hct d hd).2)
      (by rw [map_conjugate]; exact hg.flip.rest.2)
    filter_upwards [he, force_compatible ρ (hc (t,s) (by simp)), ih x y ha' hc' hg.rest.1, b,c]
      with r hr h₁ h₂ h₃ h₄
    rw [map_conjugate] at h₃ h₄
    exact grid_cons hr h₁ h₂ h₃ h₄

end CounterGroup
