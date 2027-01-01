/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterGroup.Certificate

/-!
# Finite presentations for counter programs

For each counter program there is a finite presentation of derived length at most four
in which an initial word represents the identity precisely for a halting input.
-/

@[expose] public noncomputable section

namespace CounterGroup

open Model Subgroup Filter Cslib.Decidability
open MathlibExt.GroupTheory.WordProblemSolvableShared

section Alphabet

variable {G I J : Type} [Group G]

abbrev Alphabet (I J : Type) :=
  (I × Bool × Bool × Bool) ⊕ I ⊕ (I × Bool) ⊕ (J × (I → Bool))

def Frame.spell (A : Frame I J G) : Alphabet I J → G
  | .inl (i,a,d,e) => A.t i a d e
  | .inr (.inl i) => A.s i
  | .inr (.inr (.inl (i,a))) => A.b i a
  | .inr (.inr (.inr (j,v))) => A.q j v

def letters (f : Alphabet I J → G) : Frame I J G where
  t i a d e := f (.inl (i,a,d,e))
  s i := f (.inr (.inl i))
  b i a := f (.inr (.inr (.inl (i,a))))
  q j v := f (.inr (.inr (.inr (j,v))))

theorem letters_gen (f : Alphabet I J → G) (a : Alphabet I J) :
    f a ∈ (letters f).N ⊔ (letters f).B ⊔ (letters f).S ⊔ (letters f).T := by
  rcases a with ⟨i,a,d,e⟩ | i | ⟨i,a⟩ | ⟨j,v⟩
  · exact mem_sup_right ((letters f).t_mem i a d e)
  · exact mem_sup_left (mem_sup_right (show (letters f).s i ∈ (letters f).S from
      subset_closure (sweep_base _ ⟨i,rfl⟩)))
  · exact mem_sup_left (mem_sup_left (mem_sup_right ((letters f).b_mem i a)))
  · exact mem_sup_left (mem_sup_left (mem_sup_left ((letters f).q_mem j v)))

theorem project_gen {n : ℕ} (e : Alphabet I J ≃ Fin n) (ρ : F n →* G) (r : Finset (F n)) :
    let E := (letters (FreeGroup.of ∘ e)).map (project ρ r)
    ⊤ ≤ E.N ⊔ E.B ⊔ E.S ⊔ E.T := by
  intro E x hx
  clear hx
  have surj : Function.Surjective (project ρ r) := QuotientGroup.mk'_surjective _
  obtain ⟨w,rfl⟩ := surj x
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    obtain ⟨a,rfl⟩ := e.surjective i
    exact letters_gen (project ρ r ∘ (FreeGroup.of ∘ e)) a
  | inv_of _ ih => rw [map_inv]; exact inv_mem ih
  | mul _ _ ih jh => rw [map_mul]; exact mul_mem ih jh

theorem free_frame [Finite I] [Finite J] (D : Frame I J G) :
    ∃ (n : ℕ) (A : Frame I J (F n)) (ρ : F n →* G), A.map ρ = D ∧
      ∀ r, let E := A.map (project ρ r); ⊤ ≤ E.N ⊔ E.B ⊔ E.S ⊔ E.T := by
  classical
  let _ := Fintype.ofFinite (Alphabet I J)
  let e := Fintype.equivFin (Alphabet I J)
  let f := FreeGroup.of ∘ e
  let ρ := FreeGroup.lift (D.spell ∘ e.symm)
  refine ⟨_,letters f,ρ,?_,?_⟩
  · have h : ρ ∘ f = D.spell := by funext a; simp [f,ρ]
    change letters (ρ ∘ f) = D
    rw [h]; rfl
  · exact project_gen e ρ

end Alphabet

variable {G H : Type} [Group G] [Group H] {p : List CounterInstr}

abbrev ProgramFrame (p : List CounterInstr) (G : Type) := Frame (Axis p) (Fin p.length) G

def machine (A : ProgramFrame p G) : Tape G where
  q j := if h : j < p.length then A.q ⟨j,h⟩ (fun _ => false) else 1
  t i := if h : i ∈ axes p then A.t ⟨i,h⟩ false true false else 1
  u i := if h : i ∈ axes p then A.t ⟨i,h⟩ false false false else 1
  c i := if h : i ∈ axes p then A.b ⟨i,h⟩ false else 1

theorem machine_map (A : ProgramFrame p G) (φ : G →* H) :
    (machine A).map φ = machine (A.map φ) := by
  simp only [machine, Frame.map, Tape.map, Function.comp_def, apply_dite φ, map_one]

theorem machine_halt (A : ProgramFrame p G) (j : ℕ) (hj : p.length ≤ j) :
    (machine A).q j = 1 := by simp [machine, not_lt.mpr hj]

theorem machine_q (p : List CounterInstr) (j : ℕ) :
    (machine (frame p)).q j = (tape p).q j := by
  by_cases h : j < p.length
  · have e : color (p := p) (fun _ => false) = fun _ => false := by funext i; simp [color]
    simp [machine, frame, tape, main, e, h]
  · rw [machine_halt _ j (not_lt.mp h), (Model.rules p).2 j (not_lt.mp h)]

theorem machine_ops {i : ℕ} (hi : i ∈ axes p) :
    (machine (frame p)).tick i = (tape p).tick i ∧
    (machine (frame p)).close i = (tape p).close i := by
  simp only [Tape.tick, Tape.close, machine, hi, ↓reduceDIte]; exact ⟨rfl,rfl⟩

theorem machine_rules (p : List CounterInstr) : (machine (frame p)).rules p := by
  refine ⟨?_, machine_halt _⟩
  intro j a ha
  have e := machine_ops (mem_axes ha)
  have h := (Model.rules p).1 j a ha
  cases a <;> simp only [reg] at e <;> simp only [Tape.rule, machine_q, e.1, e.2] <;> exact h

theorem machine_encode (p : List CounterInstr) (s : CounterState) :
    (machine (frame p)).encode p s = (tape p).encode p s := by
  unfold Tape.encode; rw [machine_q]
  suffices ∀ l : List ℕ, l ⊆ axes p → (machine (frame p)).run s.regs l ((tape p).q s.pc) =
      (tape p).run s.regs l ((tape p).q s.pc) from this _ (List.Subset.refl _)
  intro l hl
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.cons_subset.mp hl
    have e := machine_ops hi
    simp only [Tape.run] at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, ih ht, Tape.block, Tape.block, e.1, e.2]

def Separate (D : Tape G) (p : List CounterInstr) :=
  ∀ i ∈ axes p, ∀ j ∈ axes p, i ≠ j →
    ∀ a ∈ D.actions i, ∀ b ∈ D.actions j, Commute a b

theorem machine_separate (p : List CounterInstr) : Separate (machine (frame p)) p := by
  intro i hi j hj hne
  let r : Axis p := ⟨i,hi⟩
  let s : Axis p := ⟨j,hj⟩
  have tt (d e) : Commute (op (i,false) d false) (op (j,false) e false) :=
    abelianT p _ ((frame p).t_mem r false d false) _ ((frame p).t_mem s false e false)
  have tb (d) : Commute (op (i,false) d false) (move (j,false) (-1)) :=
    op_move (by simp [hne]) _ _ _
  have bt (d) : Commute (move (i,false) (-1)) (op (j,false) d false) :=
    (op_move (by simp [hne.symm]) _ _ _).symm
  simp only [Tape.actions, machine, hi, hj, ↓reduceDIte, frame, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rintro a (rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl)
  · exact tt _ _
  · exact tt _ _
  · exact tb _
  · exact Commute.one_right _
  · exact tt _ _
  · exact tt _ _
  · exact tb _
  · exact Commute.one_right _
  · exact bt _
  · exact bt _
  · exact moves _ _ _ _
  · exact Commute.one_right _
  all_goals exact Commute.one_left _

theorem force_separate {n : ℕ} (ρ : F n →* H) (D : Tape (F n))
    (h : Separate (D.map ρ) p) : ∀ᶠ r in atTop, Separate (D.map (project ρ r)) p := by
  have e {K : Type} [Group K] (φ : F n →* K) (i) :
      (D.map φ).actions i = φ '' (D.actions i) := by simp [Tape.actions, Tape.map]
  have fa (i) : (D.actions i).Finite := by simp [Tape.actions]
  have l : {i | i ∈ axes p}.Finite := List.finite_toSet _
  unfold Separate at *
  refine (eventually_all_finite l).mpr fun i hi => (eventually_all_finite l).mpr fun j hj =>
    eventually_all.mpr fun hn => ?_
  have h' := h i hi j hj hn
  simp only [e, Set.forall_mem_image] at h' ⊢
  exact (eventually_all_finite (fa i)).mpr fun a ha => (eventually_all_finite (fa j)).mpr
    fun b hb => force_commute ρ (h' ha hb)

theorem finite_machine (p : List CounterInstr) :
    ∃ (n : ℕ) (ρ : F n →* Perms) (r : Finset (F n)) (D : Tape (F n)),
      Subgroup.derivedSeries (Approx ρ r) 4 = ⊥ ∧ (D.map (project ρ r)).rules p ∧
      (D.map (project ρ r)).Independent p
        (Subgroup.normalClosure (Set.range (D.map (project ρ r)).q)) ∧
      D.map ρ = machine (frame p) := by
  obtain ⟨n,A,ρ,hρ,gen⟩ := free_frame (frame p)
  have hm : (machine A).map ρ = machine (frame p) := by rw [machine_map, hρ]
  have hr := force_rules ρ (machine A) p (by rw [hm]; exact machine_rules p) (machine_halt _)
  have hs := force_separate (p := p) ρ (machine A) (by rw [hm]; exact machine_separate p)
  have hf := A.force_laws ρ (by rw [hρ]; exact certified p)
  obtain ⟨r, ⟨hr,hs⟩,hf⟩ := ((hr.and hs).and hf).exists
  obtain ⟨ha,hn,hd⟩ := hf.normal (gen r)
  refine ⟨n,ρ,r,machine A,hd,hr,?_,hm⟩
  let E := A.map (project ρ r)
  have hq (j) : ((machine A).map (project ρ r)).q j ∈ E.N := by
    rw [machine_map, machine]; simp only
    split
    · exact E.q_mem _ _
    · exact one_mem _
  have sub : normalClosure (Set.range ((machine A).map (project ρ r)).q) ≤ E.N := by
    apply normalClosure_le_normal
    rintro _ ⟨j,rfl⟩; exact hq j
  exact ⟨inferInstance, fun x hx y hy => ha x (sub hx) y (sub hy),
    fun j => subset_normalClosure ⟨j,rfl⟩,hs⟩

theorem reduction (p : List CounterInstr) :
    ∃ (n : ℕ) (R : Finset (F n)) (f : ℕ → Word n),
      Subgroup.derivedSeries (F n ⧸ normalClosure (R : Set (F n))) 4 = ⊥ ∧ Computable f ∧
      ∀ x, (counterEval p [x]).Dom ↔ QuotientGroup.mk' (normalClosure (R : Set (F n)))
        (FreeGroup.mk (f x)) = 1 := by
  obtain ⟨n,ρ,r,D,hd,hr,hi,hm⟩ := finite_machine p
  obtain ⟨f,hc,hf⟩ := Tape.initial_words D p
  refine ⟨n,rels ρ r,f,hd,hc,fun x => ?_⟩
  rw [counterEval_dom_iff, hf]
  constructor
  · rintro ⟨t,ht⟩
    rw [Tape.map_encode]
    have e (m) : (D.map (project ρ r)).encode p (counterExecN p m (counterInit [x])) =
        (D.map (project ρ r)).encode p (counterInit [x]) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [counterExecN, Function.iterate_succ_apply', ← counterExecN]
        by_cases h : (counterExecN p m (counterInit [x])).pc < p.length
        · rw [← hi.step hr _ h, ih]
        · rw [counterStep_sticky (not_lt.mp h), ih]
    exact (e t).symm.trans (Tape.halted _ hr _ ht)
  · intro h
    have e := reflect ρ r _ h
    rw [Tape.map_encode, hm, machine_encode] at e
    exact sound p x e

end CounterGroup
