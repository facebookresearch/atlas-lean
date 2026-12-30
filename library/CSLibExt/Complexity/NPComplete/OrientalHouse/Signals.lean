/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Coloring

/-!
# Why occurrences of a signal must agree

Erasing the endpoint sign gives a common Boolean at the two ends of a
cable. For each repeated name in a layer the cable has a junction with
an earlier one of that name. The junction is not a constraint and the
signs there agree. Induction in the order of the drawn segments therefore
identifies the sign-adjusted values without assuming that repeated names
represent the same signal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

/-- Location and signed literal at the indicated end. -/
def Cable.pin (c : Cable) (b : Bool) : Point × Literal :=
  if b then (c.edge.b, c.dst) else (c.edge.a, c.src)

/-- Two run endpoints meet away from constraints, with identical sign and name. -/
def share (g : List Point) (c d : Cable) (x y : Bool) : Prop :=
  c.pin x = d.pin y ∧ (c.pin x).1 ∉ g

instance instDecidableShare (g : List Point) (c d : Cable) (x y : Bool) :
    Decidable (share g c d x y) := by unfold share; infer_instance

/-- The current cable is new, or can be joined to an earlier one with the
same name without passing through an exact-one constraint. -/
def followsEarlier (g : List Point) (prev : List Cable) (c : Cable) : Bool :=
  c.src.1 == c.dst.1 && ((prev.all (fun d => c.src.1 != d.src.1)) ||
    prev.any (fun d => c.src.1 == d.src.1 && decide (∃ x y, share g c d x y)))

/-- A spanning check in order of insertion. -/
def span (g : List Point) : List Cable → List Cable → Bool
  | _, [] => true
  | prev, c :: cs => followsEarlier g prev c && span g (c :: prev) cs

/-- Every legal layer connects all occurrences of each signed name. -/
theorem span_ok {k : ℕ} {op : Option Logic.Op} (h : legal k op) :
    span ((equations k op).map Prod.fst) [] (cables k op) := by
  let good (k : ℕ) (o : Option Logic.Op) :=
    span ((equations k o).map Prod.fst) [] (cables k o)
  rcases op with _ | ⟨j⟩ | ⟨j⟩
  · have ok : ∀ a : Fin 6, legal a.val none → good a.val none := by
      unfold good
      decide +kernel
    exact ok ⟨k, by simp [legal] at h; omega⟩ h
  · have ok : ∀ a : Fin 5, ∀ b : Fin 4, legal a.val (some (.dup b.val)) →
        good a.val (some (.dup b.val)) := by unfold good; decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h
  · have ok : ∀ a : Fin 6, ∀ b : Fin 4, legal a.val (some (.nand b.val)) →
        good a.val (some (.nand b.val)) := by unfold good; decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h

/-- Boolean values on geometric ports, before erasing signs. -/
abbrev Coloring := Point → Point → Bool

/-- Value at an end of a cable in a geometric coloring. -/
def Cable.read (c : Cable) (a : Coloring) (b : Bool) := a (c.pin b).1 (c.pin (!b)).1

/-- Each wire transmits its bit, with a negation for different end signs.
All incident ports of a non-constraint node are equal. -/
def Agrees (g : List Point) (cs : List Cable) (a : Coloring) :=
  (∀ c ∈ cs, c.read a true = (c.read a false ^^ (c.src.2 ^^ c.dst.2))) ∧
  ∀ c ∈ cs, ∀ d ∈ cs, ∀ x y, (c.pin x).1 = (d.pin y).1 → (c.pin x).1 ∉ g →
    c.read a x = d.read a y

theorem same_name {g : List Point} {cs prev : List Cable} (h : span g prev cs) :
    ∀ c ∈ cs, c.src.1 = c.dst.1 := by
  induction cs generalizing prev with
  | nil => simp
  | cons a cs ih =>
    rw [span, Bool.and_eq_true] at h
    rw [List.forall_mem_cons]
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.1).1, ih h.2⟩

private theorem span_induction (g : List Point) (f : Cable → Bool) (prev cs : List Cable)
    (h : span g prev cs) (seed : ∀ c ∈ prev, ∀ d ∈ prev, c.src.1 = d.src.1 → f c = f d)
    (join : ∀ c ∈ cs ++ prev, ∀ d ∈ cs ++ prev, ∀ x y, share g c d x y → f c = f d) :
    ∀ c ∈ cs ++ prev, ∀ d ∈ cs ++ prev, c.src.1 = d.src.1 → f c = f d := by
  induction cs generalizing prev with
  | nil => exact seed
  | cons a cs ih =>
    rw [span, Bool.and_eq_true] at h
    have agree (d : Cable) (hd : d ∈ prev) (eq : a.src.1 = d.src.1) : f a = f d := by
      have old := (Bool.and_eq_true_iff.mp h.1).2
      simp only [Bool.or_eq_true, List.all_eq_true, bne_iff_ne, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at old
      rcases old with fresh | ⟨c, hc, he, x, y, link⟩
      · exact (fresh d hd eq).elim
      · exact (join a (by simp) c (by simp [hc]) x y link).trans (seed c hc d hd (he.symm.trans eq))
    have extend : ∀ c ∈ a :: prev, ∀ d ∈ a :: prev, c.src.1 = d.src.1 → f c = f d := by
      simp only [List.forall_mem_cons]
      exact ⟨⟨fun _ => trivial, agree⟩, fun c hc =>
        ⟨fun e => (agree c hc e.symm).symm, seed c hc⟩⟩
    have eq (b : Cable) : b ∈ (a :: cs) ++ prev ↔ b ∈ cs ++ (a :: prev) := by
      simp only [List.mem_append, List.mem_cons]; tauto
    simp only [eq] at join ⊢
    exact ih _ h.2 extend join

/-- The sign-adjusted endpoint values in a legal layer factor through
a valuation of its signal names. -/
theorem factor {k : ℕ} {op : Option Logic.Op} (h : legal k op) {a : Coloring}
    (ha : Agrees ((equations k op).map Prod.fst) (cables k op) a) :
    ∃ v, ∀ c ∈ cables k op, ∀ b, c.read a b = value v (c.pin b).2 := by
  classical
  let f (c : Cable) := c.read a false ^^ c.src.2
  have shared (c) (hc : c ∈ cables k op) (b) : c.read a b = (f c ^^ (c.pin b).2.2) := by
    cases b
    · change c.read a false = ((c.read a false ^^ c.src.2) ^^ c.src.2)
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · change c.read a true = ((c.read a false ^^ c.src.2) ^^ c.dst.2)
      rw [Bool.xor_assoc]
      exact ha.1 c hc
  have key : ∀ c ∈ cables k op, ∀ d ∈ cables k op, c.src.1 = d.src.1 → f c = f d := by
    have aux := span_induction _ f _ _ (span_ok h) (by simp)
    simp only [List.append_nil] at aux
    apply aux
    rintro c hc d hd x y ⟨e, ne⟩
    have eq := ha.2 c hc d hd x y (congrArg Prod.fst e) ne
    rw [shared c hc, shared d hd, e] at eq
    cases e₁ : f c <;> cases e₂ : f d <;> simp [e₁, e₂] at eq ⊢
  let v (i : ℕ) := decide (∃ c ∈ cables k op, c.src.1 = i ∧ f c = true)
  refine ⟨v, fun c hc b => ?_⟩
  have eval : v c.src.1 = f c := by
    rw [Bool.eq_iff_iff]
    unfold v
    rw [decide_eq_true_eq]
    exact ⟨fun ⟨d, hd, eq, h₁⟩ => (key c hc d hd eq.symm).trans h₁,
      fun h₁ => ⟨c, hc, rfl, h₁⟩⟩
  have name : (c.pin b).2.1 = c.src.1 := by
    cases b
    · rfl
    · exact (same_name (span_ok h) c hc).symm
  rw [shared c hc, value, name, eval]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing
