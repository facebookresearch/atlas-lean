/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrenexSentenceShared
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Option

/-!
# Building open group formulas in prenex form

Use the sentence coding also at a nonzero starting index. Earlier slots hold the free variables.
A semantic bound on the matrix lets us concatenate prefixes without variable capture. Only
the extension of a path by a single step will need an effective operation on *varying* codes.
-/

@[expose] public section

namespace Cslib.GroupInterpretation.Prenex

open MathlibExt.GroupTheory.PrenexSentenceShared

variable {G : Type} [Group G] {A : Type}

/-- Two assignments agree on the first `k` slots. -/
def Agree (k : ℕ) (x y : ℕ → G) : Prop := ∀ i, i < k → x i = y i

/-- No variable at or beyond the given bound affects truth of the matrix. -/
def Bound (k : ℕ) (m : CNF) : Prop := ∀ (H : Type) [Group H] (x y : ℕ → H),
  Agree k x y → (m.HoldsAt x ↔ m.HoldsAt y)

/-- An open formula evaluated with the first `k` slots assigned. -/
def Eval (s : PrenexSentence) (k : ℕ) (x : ℕ → G) := realizePrenex s.2 s.1 k x

/-- A group predicate has a fixed prenex expression for each allocation of free variables.
The allocation need not be injective. -/
def Express (P : ∀ H : Type, [Group H] → (A → H) → Prop) : Prop :=
  ∀ (k : ℕ) (v : A → ℕ), (∀ a, v a < k) → ∃ s : PrenexSentence,
    Bound (k + s.1.length) s.2 ∧ ∀ (H : Type) [Group H] (x : ℕ → H),
      Eval s k x ↔ P H (x ∘ v)

/-- Distribute disjunction over two conjunctions. -/
def disj (m n : CNF) : CNF := m.flatMap fun c ↦ n.map fun d ↦ c ++ d

private def Sat (x : ℕ → G) (c : List (Bool × Word)) :=
  ∃ l ∈ c, evalWord x l.2 = 1 ↔ l.1 = true

private theorem sat_append (x : ℕ → G) (c d : List (Bool × Word)) :
    Sat x (c ++ d) ↔ Sat x c ∨ Sat x d := by
  simp only [Sat, List.mem_append, or_and_right, exists_or]

theorem holds_disj (m n : CNF) (x : ℕ → G) :
    CNF.HoldsAt (disj m n) x ↔ m.HoldsAt x ∨ n.HoldsAt x := by
  change (∀ c ∈ disj m n, Sat x c) ↔ (∀ c ∈ m, Sat x c) ∨ (∀ d ∈ n, Sat x d)
  constructor
  · intro h
    by_cases hm : ∀ c ∈ m, Sat x c
    · exact .inl hm
    push Not at hm
    obtain ⟨c, hc, hnc⟩ := hm
    exact .inr fun d hd ↦ (sat_append x c d).mp
      (h _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d, hd, rfl⟩⟩)) |>.resolve_left hnc
  · intro h e he
    obtain ⟨c, hc, h'⟩ := List.mem_flatMap.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h'
    exact (sat_append x c d).mpr (h.imp (fun f ↦ f c hc) (fun f ↦ f d hd))

/-- Negate a conjunction by disjoining the negations of its clauses. -/
def negate : CNF → CNF
  | [] => [[]]
  | c :: m => disj (c.map fun l ↦ [(!l.1, l.2)]) (negate m)

private theorem holds_negate (m : CNF) (x : ℕ → G) :
    CNF.HoldsAt (negate m) x ↔ ¬ m.HoldsAt x := by
  induction m with
  | nil => simp [negate, CNF.HoldsAt]
  | cons c m ih =>
    rw [negate, holds_disj, ih]
    have h : CNF.HoldsAt (c.map fun l ↦ [(!l.1, l.2)]) x ↔ ¬ Sat x c := by
      simp only [CNF.HoldsAt, Sat, List.forall_mem_map, List.mem_singleton, exists_eq_left,
        not_exists, not_and]
      refine forall_congr' fun l ↦ forall_congr' fun _ ↦ ?_
      cases l with | mk b w => cases b <;> simp
    rw [h]
    change _ ↔ ¬ ∀ d ∈ c :: m, Sat x d
    rw [List.forall_mem_cons, not_and_or]
    rfl

/-- Flip the quantifiers and complement the matrix. -/
def neg (s : PrenexSentence) : PrenexSentence := (s.1.map (!·), negate s.2)

theorem eval_neg (s : PrenexSentence) (k : ℕ) (x : ℕ → G) : Eval (neg s) k x ↔ ¬ Eval s k x := by
  obtain ⟨q, m⟩ := s
  simp only [neg, Eval]
  induction q generalizing k x with
  | nil => exact holds_negate m x
  | cons b q ih => cases b <;> simp [realizePrenex, ih]

private theorem left (m n : CNF) (q : List Bool) (k : ℕ) (x : ℕ → G) (h : Bound k m) :
    realizePrenex (disj m n) q k x ↔ m.HoldsAt x ∨ realizePrenex n q k x := by
  induction q generalizing k x with
  | nil => exact holds_disj m n x
  | cons b q ih =>
    have h' : Bound (k + 1) m := fun H _ u v e ↦ h H u v fun i hi ↦ e i (by omega)
    have eq (a : G) : m.HoldsAt (Function.update x k a) ↔ m.HoldsAt x :=
      h G _ _ fun i hi ↦ Function.update_of_ne (ne_of_lt hi) _ _
    cases b <;> simp only [realizePrenex, ih _ _ h', eq]
    · simp [exists_or]
    · exact forall_or_left

private theorem append (m n : CNF) (q r : List Bool) (k : ℕ) (x : ℕ → G)
    (h : Bound (k + q.length) m) (P : (ℕ → G) → Prop)
    (hp : ∀ y, realizePrenex n r (k + q.length) y ↔ P y)
    (he : ∀ y z, Agree k y z → (P y ↔ P z)) :
    realizePrenex (disj m n) (q ++ r) k x ↔ realizePrenex m q k x ∨ P x := by
  induction q generalizing k x with
  | nil => exact (left m n r k x h).trans (or_congr_right (hp x))
  | cons b q ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at h hp
    have he' : ∀ y z, Agree (k + 1) y z → (P y ↔ P z) :=
      fun y z e ↦ he y z fun i hi ↦ e i (by omega)
    have eq (a : G) : P (Function.update x k a) ↔ P x :=
      he _ _ fun i hi ↦ Function.update_of_ne (ne_of_lt hi) _ _
    cases b <;> simp only [List.cons_append, realizePrenex, ih _ _ h hp he', eq]
    · simp [exists_or]
    · exact forall_or_right

namespace Express

variable {P Q : ∀ H : Type, [Group H] → (A → H) → Prop}

theorem congr (h : Express P) (e : ∀ (H : Type) [Group H] (x : A → H), P H x ↔ Q H x) :
    Express Q := by
  intro k v hv
  obtain ⟨s, hs, he⟩ := h k v hv
  exact ⟨s, hs, fun H _ x ↦ (he H x).trans (e H _)⟩

theorem falsum : Express (A := A) (fun _ _ _ ↦ False) := by
  intro k v hv
  exact ⟨([], [[]]), by intro H _ x y h; simp [CNF.HoldsAt],
    by intro H _ x; simp [Eval, realizePrenex, CNF.HoldsAt]⟩

theorem comm (a b : A) : Express (fun _ _ x ↦ Commute (x a) (x b)) := by
  intro k v hv
  let m : CNF := [[(true, [(v a, true), (v b, true), (v a, false), (v b, false)])]]
  have eq (H : Type) [Group H] (x : ℕ → H) : m.HoldsAt x ↔ Commute (x (v a)) (x (v b)) := by
    simp [m, CNF.HoldsAt, evalWord, FreeGroup.lift_mk, ← mul_assoc, mul_inv_eq_iff_eq_mul,
      Commute, SemiconjBy]
  refine ⟨([], m), ?_, fun H _ x ↦ eq H x⟩
  intro H _ x y h
  rw [eq, eq, h _ (hv a), h _ (hv b)]

theorem not (h : Express P) : Express (fun H _ x ↦ ¬ P H x) := by
  intro k v hv
  obtain ⟨s, hs, he⟩ := h k v hv
  refine ⟨neg s, ?_, fun H _ x ↦ (eval_neg s k x).trans (not_congr (he H x))⟩
  simp only [neg, List.length_map]
  intro H _ x y hxy
  rw [holds_negate, holds_negate, hs H x y hxy]

theorem or (h : Express P) (h' : Express Q) : Express (fun H _ x ↦ P H x ∨ Q H x) := by
  intro k v hv
  obtain ⟨s, hs, he⟩ := h k v hv
  obtain ⟨t, ht, hf⟩ := h' (k + s.1.length) v fun a ↦ Nat.lt_add_right _ (hv a)
  refine ⟨(s.1 ++ t.1, disj s.2 t.2), ?_, ?_⟩
  · simp only [List.length_append, ← Nat.add_assoc]
    intro H _ x y hxy
    rw [holds_disj, holds_disj, ht H x y hxy, hs H x y (fun i hi ↦ hxy i (by omega))]
  · intro H _ x
    refine (append _ _ _ _ k x hs (fun y ↦ Q H (y ∘ v)) (hf H) ?_).trans
      (or_congr (he H x) Iff.rfl)
    intro y z hyz
    rw [show y ∘ v = z ∘ v from funext fun a ↦ hyz _ (hv a)]

theorem and (h : Express P) (h' : Express Q) : Express (fun H _ x ↦ P H x ∧ Q H x) :=
  (h.not.or h'.not).not.congr fun _ _ _ ↦ by simp

theorem imp (h : Express P) (h' : Express Q) : Express (fun H _ x ↦ P H x → Q H x) :=
  (h.not.or h').congr fun _ _ _ ↦ or_iff_not_imp_left.trans (by simp)

theorem all {F : ∀ H : Type, [Group H] → (A → H) → H → Prop}
    (h : Express (fun H _ (x : Option A → H) ↦ F H (x ∘ some) (x none))) :
    Express (fun H _ x ↦ ∀ y, F H x y) := by
  intro k v hv
  let w : Option A → ℕ := fun i ↦ i.elim k v
  have hw (i) : w i < k + 1 := by cases i <;> simp [w, Nat.lt_succ_of_lt (hv _)]
  obtain ⟨s, hs, he⟩ := h (k + 1) w hw
  refine ⟨(true :: s.1, s.2), ?_, ?_⟩
  · simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm k s.1.length] using hs
  · intro H _ x
    refine forall_congr' fun y ↦ (he H (Function.update x k y)).trans ?_
    have e : (Function.update x k y ∘ w) ∘ some = x ∘ v :=
      funext fun a ↦ Function.update_of_ne (hv a).ne _ _
    dsimp only
    rw [e]
    simp [w]

theorem ex {F : ∀ H : Type, [Group H] → (A → H) → H → Prop}
    (h : Express (fun H _ (x : Option A → H) ↦ F H (x ∘ some) (x none))) :
    Express (fun H _ x ↦ ∃ y, F H x y) :=
  (all (F := fun H _ v y ↦ ¬ F H v y) h.not).not.congr fun _ _ _ ↦ by simp

end Express

/-! ### Finite conjunction and blocks of variables -/

theorem Express.finite {J : Type} [Finite J]
    {P : ∀ H : Type, [Group H] → (A → H) → J → Prop}
    (h : ∀ j, Express (fun H _ v ↦ P H v j)) : Express (fun H _ v ↦ ∀ j, P H v j) := by
  classical
  let _ := Fintype.ofFinite J
  suffices ∀ s : Finset J, Express (fun H _ v ↦ ∀ j ∈ s, P H v j) from
    (this Finset.univ).congr fun _ _ _ ↦ by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact Express.falsum.not.congr fun _ _ _ ↦ by simp
  | insert a s _ ih => exact ((h a).and ih).congr fun _ _ _ ↦ by simp

/-- A universal block ranges over exactly the extensions of the earlier assignment, as far
as a predicate depending only on the first `k + n` variables can tell. -/
theorem block (s : PrenexSentence) (n k : ℕ) (x : ℕ → G) (P : (ℕ → G) → Prop)
    (he : ∀ y, Eval s (k + n) y ↔ P y)
    (hp : ∀ y z, Agree (k + n) y z → (P y ↔ P z)) :
    Eval (List.replicate n true ++ s.1, s.2) k x ↔ ∀ y, Agree k x y → P y := by
  induction n generalizing k x with
  | zero =>
    refine (he x).trans ⟨fun h y e ↦ (hp x y e).mp h, fun h ↦ h x (fun _ _ ↦ rfl)⟩
  | succ n ih =>
    rw [show k + (n + 1) = k + 1 + n by omega] at he hp
    rw [List.replicate_succ, List.cons_append]
    constructor
    · intro h y e
      apply (ih (k + 1) _ he hp).mp (h (y k)) y
      intro i hi
      by_cases hik : i = k
      · subst i; simp
      · rw [Function.update_of_ne hik, e i (by omega)]
    · intro h a
      refine (ih (k + 1) _ he hp).mpr fun y e ↦ h y fun i hi ↦ ?_
      rw [← e i (by omega), Function.update_of_ne hi.ne]

/-- Quantify all entries of a finite tuple in a single universal block. -/
theorem Express.tuple {J : Type} [Finite J]
    {F : ∀ H : Type, [Group H] → (A → H) → (J → H) → Prop}
    (h : Express (fun H _ (x : A ⊕ J → H) ↦ F H (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Express (fun H _ v ↦ ∀ y, F H v y) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  intro k v hv
  let w (j : J) := k + (e j).val
  have hw (j : J) : w j < k + n := Nat.add_lt_add_left (e j).isLt k
  obtain ⟨s, hs, he⟩ := h (k + n) (Sum.elim v w) (by
    rintro (a | j)
    · exact Nat.lt_add_right _ (hv a)
    · exact hw j)
  refine ⟨(List.replicate n true ++ s.1, s.2), ?_, ?_⟩
  · simpa only [List.length_append, List.length_replicate, ← Nat.add_assoc] using hs
  intro H _ x
  have stable (y z : ℕ → H) (hyz : Agree (k + n) y z) :
      F H (y ∘ v) (y ∘ w) ↔ F H (z ∘ v) (z ∘ w) := by
    rw [show y ∘ v = z ∘ v from funext fun a ↦ hyz _ (Nat.lt_add_right _ (hv a)),
      show y ∘ w = z ∘ w from funext fun j ↦ hyz _ (hw j)]
  rw [block s n k x (fun y ↦ F H (y ∘ v) (y ∘ w)) (he H) stable]
  constructor
  · intro hall t
    let y (i : ℕ) := if i < k then x i else if h : i - k < n then t (e.symm ⟨i - k, h⟩) else 1
    have hy : Agree k x y := fun i hi ↦ by simp [y, hi]
    have hyw : y ∘ w = t := by
      funext j
      simp [y, w, (e j).isLt]
    have h' := hall y hy
    rwa [show y ∘ v = x ∘ v from funext fun a ↦ (hy _ (hv a)).symm, hyw] at h'
  · intro hall y hy
    rw [show y ∘ v = x ∘ v from funext fun a ↦ (hy _ (hv a)).symm]
    exact hall _

/-! ### Effective substitution and iteration -/

private def reindex (ρ : ℕ → ℕ) (m : CNF) : CNF :=
  m.map (List.map fun l ↦ (l.1, l.2.map fun a ↦ (ρ a.1, a.2)))

private theorem holds_reindex (ρ : ℕ → ℕ) (m : CNF) (x : ℕ → G) :
    CNF.HoldsAt (reindex ρ m) x ↔ m.HoldsAt (x ∘ ρ) := by
  simp [CNF.HoldsAt, reindex, evalWord, FreeGroup.lift_mk, Function.comp_def]

private theorem subst_slots (ρ : ℕ → ℕ) (m : CNF) (q : List Bool) (k l : ℕ)
    (hl : ∀ i, i < k → ρ i < l) (hr : ∀ i, k ≤ i → ρ i = l + (i - k)) (x : ℕ → G) :
    realizePrenex (reindex ρ m) q l x ↔ realizePrenex m q k (x ∘ ρ) := by
  induction q generalizing k l x with
  | nil => exact holds_reindex ρ m x
  | cons b q ih =>
    have hl' (i) (h : i < k + 1) : ρ i < l + 1 := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi | rfl
      · exact Nat.lt_succ_of_lt (hl _ hi)
      · simp [hr i le_rfl]
    have hr' (i) (h : k + 1 ≤ i) : ρ i = l + 1 + (i - (k + 1)) := by
      rw [hr i (by omega)]; omega
    have update (y : G) : Function.update x l y ∘ ρ = Function.update (x ∘ ρ) k y := by
      funext i
      have eq : ρ i = l ↔ i = k := by
        by_cases h : i < k
        · exact iff_of_false (hl i h).ne h.ne
        · rw [hr i (by omega)]; omega
      simp [Function.update_apply, eq]
    cases b <;> simp only [realizePrenex, ih _ _ hl' hr', update]

-- Keep the first k parameters, send the endpoint to z, and start the bound variables at l.
private def move (k l z i : ℕ) :=
  if i < k then i else if i < k + 1 then z else l + (i - (k + 1))

private theorem eval_move (s : PrenexSentence) {k l z : ℕ} (h : k ≤ l) (hz : z < l)
    (x : ℕ → G) : realizePrenex (reindex (move k l z) s.2) s.1 l x ↔
      Eval s (k + 1) (x ∘ move k l z) := by
  refine subst_slots _ _ _ _ _ (fun i hi ↦ ?_) (fun i hi ↦ ?_) x
  · by_cases hik : i < k
    · simpa [move, hik] using hik.trans_le h
    · simpa [move, hik, hi] using hz
  · simp [move, Nat.not_lt_of_ge hi, show ¬ i < k by omega]

private theorem primrec_move (k l z : ℕ) : Primrec (move k l z) := by
  unfold move
  exact Primrec.ite (Primrec.nat_lt.comp .id (.const k)) .id
    (Primrec.ite (Primrec.nat_lt.comp .id (.const (k + 1))) (.const z)
      (Primrec.nat_add.comp (.const l) (Primrec.nat_sub.comp .id (.const (k + 1)))))

private theorem map_fixed {X Y : Type} [Primcodable X] [Primcodable Y] {f : X → Y}
    (hf : Primrec f) : Primrec (List.map f) :=
  Primrec.list_map (g := fun _ ↦ f) .id (.mk (hf.comp .snd))

private theorem primrec_reindex {ρ : ℕ → ℕ} (h : Primrec ρ) : Primrec (reindex ρ) := by
  unfold reindex
  exact map_fixed (map_fixed (.pair .fst
    ((map_fixed (.pair (h.comp .fst) .snd)).comp .snd)))

private theorem primrec_disj (m : CNF) : Primrec (disj m) := by
  induction m with
  | nil => exact Primrec.const []
  | cons c m ih =>
    exact Primrec.list_append.comp (map_fixed (Primrec.list_append.comp (.const c) .id)) ih

-- The new universal variable is the first slot after the old endpoint. The fixed edge
-- predicate comes next. Only then can the bound variables of the previous test begin.
private def extend (k : ℕ) (edge s : PrenexSentence) : PrenexSentence :=
  (true :: (edge.1 ++ s.1),
    disj edge.2 (reindex (move k (k + 2 + edge.1.length) (k + 1)) s.2))

private theorem primrec_extend (k : ℕ) (edge : PrenexSentence) : Primrec (extend k edge) := by
  unfold extend
  exact Primrec.pair (Primrec.list_cons.comp (.const true)
    (Primrec.list_append.comp (.const edge.1) .fst))
    ((primrec_disj edge.2).comp ((primrec_reindex (primrec_move _ _ _)).comp .snd))

private theorem eval_extend (k : ℕ) (edge s : PrenexSentence)
    (hm : Bound (k + 2 + edge.1.length) edge.2) (P : (ℕ → G) → G → Prop)
    (hs : ∀ y, Eval s (k + 1) y ↔ P y (y k))
    (hp : ∀ y z, Agree k y z → ∀ a, P y a ↔ P z a) (x : ℕ → G) :
    Eval (extend k edge s) (k + 1) x ↔
      ∀ a, Eval edge (k + 2) (Function.update x (k + 1) a) ∨ P x a := by
  let l := k + 2 + edge.1.length
  have h (y : ℕ → G) : realizePrenex (reindex (move k l (k + 1)) s.2) s.1 l y ↔
      P y (y (k + 1)) := by
    refine (eval_move s (k := k) (l := l) (z := k + 1) (by unfold l; omega)
      (by unfold l; omega) y).trans ((hs _).trans ?_)
    have eq : (y ∘ move k l (k + 1)) k = y (k + 1) := by simp [move]
    rw [eq]
    exact hp _ _ (fun i hi ↦ by simp [move, hi]) _
  have stab (y z : ℕ → G) (e : Agree (k + 2) y z) : P y (y (k + 1)) ↔ P z (z (k + 1)) := by
    rw [e _ (by omega)]
    exact hp _ _ (fun i hi ↦ e i (by omega)) _
  refine forall_congr' fun a ↦ (append _ _ _ _ _ _ hm (fun y ↦ P y (y (k + 1))) h stab).trans
    (or_congr_right ?_)
  rw [Function.update_self]
  exact hp _ _ (fun i hi ↦ Function.update_of_ne (by omega) _ _) _

/-- Compile a variable-length universal path test. The parameter set `A` includes the starting
vertex `z`. Only the number of steps is input to the primitive recursive function. -/
theorem compile [Finite A] (z : A)
    (P : ℕ → ∀ H : Type, [Group H] → (A → H) → H → Prop)
    (R : ∀ H : Type, [Group H] → (A → H) → H → H → Prop)
    (base : Express (fun H _ (v : Option A → H) ↦ P 0 H (v ∘ some) (v none)))
    (step : Express (fun H _ (v : Option (Option A) → H) ↦
      R H (fun i ↦ v (some (some i))) (v (some none)) (v none)))
    (rec : ∀ n (H : Type) [Group H] (v : A → H) x,
      P (n + 1) H v x ↔ ∀ y, R H v x y ∨ P n H v y) :
    ∃ f : ℕ → PrenexSentence, Primrec f ∧ ∀ n (H : Type) [Group H],
      (f n).HoldsIn H ↔ ∀ v, P n H v (v z) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  let v (a : A) := (e a).val
  have hv (a : A) : v a < k := (e a).isLt
  let w (i : Option A) := i.elim k v
  have hw (i) : w i < k + 1 := by cases i <;> simp [w, Nat.lt_succ_of_lt (hv _)]
  obtain ⟨s, -, hs⟩ := base (k + 1) w hw
  obtain ⟨edge, hm, he⟩ := step (k + 2) (fun i ↦ i.elim (k + 1) w) (by
    rintro (_ | i)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hw i))
  let seq : ℕ → PrenexSentence := Nat.rec s (fun _ ↦ extend k edge)
  have hseq : Primrec seq :=
    Primrec.nat_rec₁ s (.mk ((primrec_extend k edge).comp .snd))
  let ρ := move k k (v z)
  refine ⟨fun n ↦ (List.replicate k true ++ (seq n).1, reindex ρ (seq n).2),
    Primrec.pair (Primrec.list_append.comp (.const _) (Primrec.fst.comp hseq))
      ((primrec_reindex (primrec_move _ _ _)).comp (Primrec.snd.comp hseq)), ?_⟩
  intro n H _
  have stable (m : ℕ) (y t : ℕ → H) (h : Agree k y t) (a : H) :
      P m H (y ∘ v) a ↔ P m H (t ∘ v) a := by
    rw [show y ∘ v = t ∘ v from funext fun i ↦ h _ (hv i)]
  have seq_ok (m : ℕ) (x : ℕ → H) : Eval (seq m) (k + 1) x ↔ P m H (x ∘ v) (x k) := by
    induction m generalizing x with
    | zero => exact hs H x
    | succ m ih =>
      rw [rec]
      refine (eval_extend k edge (seq m) hm (fun y a ↦ P m H (y ∘ v) a) ih
        (stable m) x).trans (forall_congr' fun a ↦ or_congr_left ?_)
      refine (he H _).trans ?_
      have h₁ : (fun i ↦ Function.update x (k + 1) a (v i)) = x ∘ v :=
        funext fun i ↦ Function.update_of_ne (Nat.lt_succ_of_lt (hv i)).ne _ _
      change R H (fun i ↦ Function.update x (k + 1) a (v i))
        (Function.update x (k + 1) a k) (Function.update x (k + 1) a (k + 1)) ↔ _
      rw [h₁, Function.update_self, Function.update_of_ne (Nat.lt_succ_self k).ne]
  let t : PrenexSentence := ((seq n).1, reindex ρ (seq n).2)
  have ht (y : ℕ → H) : Eval t (0 + k) y ↔ P n H (y ∘ v) (y (v z)) := by
    rw [zero_add]
    refine (eval_move (seq n) le_rfl (hv z) y).trans ((seq_ok n _).trans ?_)
    have hρ : (y ∘ move k k (v z)) k = y (v z) := by simp [move]
    rw [hρ]
    exact stable n _ _ (fun i hi ↦ by simp [move, hi]) _
  have hdep (y u : ℕ → H) (h : Agree (0 + k) y u) :
      P n H (y ∘ v) (y (v z)) ↔ P n H (u ∘ v) (u (v z)) := by
    rw [zero_add] at h
    rw [h _ (hv z)]
    exact stable n y u h _
  refine (block t k 0 (fun _ ↦ 1) (fun y ↦ P n H (y ∘ v) (y (v z))) ht hdep).trans ?_
  constructor
  · intro hall u
    let y (i : ℕ) := if hi : i < k then u (e.symm ⟨i, hi⟩) else 1
    have h : y ∘ v = u := by funext a; simp [y, v]
    have h' : P n H (y ∘ v) ((y ∘ v) z) := hall y (fun i hi ↦ (Nat.not_lt_zero i hi).elim)
    rwa [h] at h'
  · exact fun h y _ ↦ h (y ∘ v)

end Cslib.GroupInterpretation.Prenex
