/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Two sheets of a labelled graph

Each edge has its own index, so loops and parallel edges lift without identification. A
walk reads involutions in traversal order. Its starting bit determines the lifted walk
and its word of sections. For a full diagram with finite edge set, fix a replacement
loop label. If a marking cannot be written as a vertex difference plus a character
vanishing on that label, some edge in its support can be replaced by such a loop at any
vertex while retaining full parity.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

/-- The four involution symbols and an empty step. -/
inductive Letter where
  /-- No change. -/
  | idle
  /-- Interchange the two sheets. -/
  | a
  /-- Sections `a, c`. -/
  | b
  /-- Sections `a, d`. -/
  | c
  /-- Sections `idle, b`. -/
  | d
  deriving DecidableEq

open Letter

instance : Finite Letter :=
  Finite.of_surjective (fun i : Fin 5 => [idle, a, b, c, d][i.val]'i.isLt) (by
    rintro (_ | _ | _ | _ | _)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩)

/-- A choice of the three bits on `a, b, c`, with the bit on `d` their last two bits' sum. -/
abbrev Bits := Bool × Bool × Bool

/-- The zero character. -/
def zeroBits : Bits := (false, false, false)

/-- Evaluate a character at one letter. -/
def Letter.bit (χ : Bits) : Letter → Bool
  | idle => false
  | a => χ.1
  | b => χ.2.1
  | c => χ.2.2
  | d => χ.2.1 ^^ χ.2.2

/-- Only the three directed generators contribute to the cost. -/
def Letter.live : Letter → Bool
  | b | c | d => true
  | _ => false

/-- Moving across the given letter starting on sheet `i`. -/
def Letter.pass : Letter → Bool → Bool
  | a, i => !i
  | _, i => i

/-- The section at the starting sheet, reading from output to input. -/
def Letter.part : Letter → Bool → Letter
  | b, false | c, false => a
  | b, true => c
  | c, true => d
  | d, true => b
  | _, _ => idle

/-- Each letter acts on sheets by an involution. -/
theorem Letter.pass_pass (x : Letter) (i : Bool) : x.pass (x.pass i) = i := by
  cases x <;> simp [pass]

/-- Reversing an edge does not change the section label. -/
theorem Letter.part_pass (x : Letter) (i : Bool) : x.part (x.pass i) = x.part i := by
  cases x <;> cases i <;> rfl

/-- A lift contributes to cost exactly on sheet one of a positive-cost edge. -/
theorem Letter.part_live (x : Letter) (i : Bool) :
    (x.part i).live = true ↔ x.live = true ∧ i = true := by
  cases x <;> cases i <;> decide

/-- End sheet after reading a word from left to right. -/
def finish : List Letter → Bool → Bool
  | [], i => i
  | x :: w, i => finish w (x.pass i)

/-- Section word, keeping empty steps to retain the edge indices. -/
def parts : List Letter → Bool → List Letter
  | [], _ => []
  | x :: w, i => x.part i :: parts w (x.pass i)

/-- Undirected incidences indexed by `E`. The order of the two endpoints just
specifies which end indexes a lift. -/
structure Diagram (V E : Type) where
  /-- First endpoint. -/
  src : E → V
  /-- Second endpoint. -/
  dst : E → V
  /-- Label in either direction. -/
  lab : E → Letter

namespace Diagram

variable {V E : Type} (G : Diagram V E)

/-- The two-sheet diagram, with one copy of each edge for each starting bit. -/
def lift : Diagram (V × Bool) (E × Bool) where
  src p := (G.src p.1, p.2)
  dst p := (G.dst p.1, (G.lab p.1).pass p.2)
  lab p := (G.lab p.1).part p.2

/-- A single traversal of an indexed edge in either direction. -/
inductive Step : V → Letter → V → Prop where
  /-- Traverse from the first endpoint. -/
  | fwd (e : E) : Step (G.src e) (G.lab e) (G.dst e)
  /-- Traverse from the second endpoint. -/
  | rev (e : E) : Step (G.dst e) (G.lab e) (G.src e)

/-- Words read on walks, including the empty walk. -/
inductive Read : V → List Letter → V → Prop where
  /-- Stay at the given vertex. -/
  | nil (u : V) : Read u [] u
  /-- Prepend an edge traversal. -/
  | cons {u v z : V} {x : Letter} {w : List Letter} :
      G.Step u x v → Read v w z → Read u (x :: w) z

variable {G}

/-- Lift a single step, including a reverse traversal of a crossing edge. -/
theorem Step.lift {u v : V} {x : Letter} (h : G.Step u x v) (i : Bool) :
    G.lift.Step (u, i) (x.part i) (v, x.pass i) := by
  cases h with
  | fwd e => exact Step.fwd (G := G.lift) (e, i)
  | rev e =>
    simpa [Diagram.lift, Letter.part_pass, Letter.pass_pass] using
      Step.rev (G := G.lift) (e, (G.lab e).pass i)

/-- The lift of a walk from sheet `i` reads the section word at `i`. -/
theorem Read.lift {u v : V} {w : List Letter} (h : G.Read u w v) (i : Bool) :
    G.lift.Read (u, i) (parts w i) (v, finish w i) := by
  induction h generalizing i with
  | nil u => exact Read.nil _
  | cons h _ ih => exact Read.cons (h.lift i) (ih _)

private theorem project_step {p q : V × Bool} {y : Letter} (h : G.lift.Step p y q) :
    ∃ x : Letter, G.Step p.1 x q.1 ∧ x.pass p.2 = q.2 ∧ x.part p.2 = y := by
  cases h with
  | fwd e => exact ⟨_, Step.fwd e.1, rfl, rfl⟩
  | rev e => exact ⟨_, Step.rev e.1, Letter.pass_pass _ _, Letter.part_pass _ _⟩

/-- Project any walk of the lift to a walk with the prescribed end sheet
and the given section word. -/
theorem Read.project {p q : V × Bool} {z : List Letter} (h : G.lift.Read p z q) :
    ∃ w, G.Read p.1 w q.1 ∧ finish w p.2 = q.2 ∧ parts w p.2 = z := by
  induction h with
  | nil u => exact ⟨[], Read.nil _, rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨x, hx, h₁, h₂⟩ := project_step h
    obtain ⟨w, hw, h₃, h₄⟩ := ih
    exact ⟨x :: w, Read.cons hx hw, by rw [finish, h₁, h₃], by rw [parts, h₁, h₂, h₄]⟩

/-- The number of edge indices carrying `b, c, d`, with value zero for an
infinite set of such indices. -/
noncomputable def cost (G : Diagram V E) : ℕ := Nat.card {e // (G.lab e).live = true}

/-- The lift preserves cost, including all copies of repeated edges and loops. -/
theorem cost_lift (G : Diagram V E) : G.lift.cost = G.cost := by
  apply Nat.card_congr
  exact {
    toFun := fun p => ⟨p.val.1, ((Letter.part_live _ _).mp p.property).1⟩
    invFun := fun e => ⟨(e.val, true), (Letter.part_live _ _).mpr ⟨e.property, rfl⟩⟩
    left_inv := fun p => Subtype.ext (Prod.ext rfl ((Letter.part_live _ _).mp p.property).2.symm)
    right_inv := fun _ => rfl }

/-- The marking given by a character plus the difference of the two vertex colors. -/
def mark (G : Diagram V E) (χ : Bits) (f : V → Bool) (e : E) : Bool :=
  (G.lab e).bit χ ^^ (f (G.src e) ^^ f (G.dst e))

/-- Only the zero character with a constant potential gives the all-zero marking. -/
def Full (G : Diagram V E) : Prop :=
  ∀ (χ : Bits) (f : V → Bool), (∀ e, G.mark χ f e = false) →
    χ = zeroBits ∧ ∀ u v, f u = f v

private def transfer (χ : Bits) : Bits :=
  (false, χ.1 ^^ χ.2.2, χ.1 ^^ (χ.2.1 ^^ χ.2.2))

private lemma add_sheets (x : Letter) (χ : Bits) (u v : Bool → Bool) :
    (x.bit (transfer χ) ^^ ((u false ^^ u true) ^^ (v false ^^ v true))) = (
    ((x.part false).bit χ ^^ (u false ^^ v (x.pass false))) ^^
    ((x.part true).bit χ ^^ (u true ^^ v (x.pass true)))) := by
  cases x <;> simp [Letter.bit, Letter.part, Letter.pass, transfer,
    Bool.xor_comm, Bool.xor_left_comm]

private lemma read_first (x : Letter) (χ : Bits) (u v : Bool → Bool) (k : Bool)
    (hv : (v false ^^ v true) = k) :
    (x.bit (k, χ.1, χ.1) ^^ (u false ^^ v false)) = (
    (x.part false).bit χ ^^ (u false ^^ v (x.pass false))) := by
  subst k
  cases x <;> simp [Letter.bit, Letter.part, Letter.pass, Bool.xor_comm,
    Bool.xor_left_comm]

/-- A potential on the vertices realizes the given label character. -/
def Fits (G : Diagram V E) (χ : Bits) : Prop :=
  ∃ f, ∀ e, G.mark χ f e = false

/-- No potential accounts for the parity of the sheet crossings. -/
def Active (G : Diagram V E) : Prop := ¬ G.Fits (true, false, false)

private theorem pull {χ : Bits} {f : V × Bool → Bool} (hf : ∀ e, G.lift.mark χ f e = false)
    (e : E) : G.mark (transfer χ) (fun v => f (v, false) ^^ f (v, true)) e = false := by
  let g (v : V) (i : Bool) := f (v, i)
  refine (add_sheets (G.lab e) χ (g (G.src e)) (g (G.dst e))).trans ?_
  exact (congrArg₂ Bool.xor (hf (e, false)) (hf (e, true))).trans rfl

private theorem Fits.pullback {χ : Bits} (h : G.lift.Fits χ) : G.Fits (transfer χ) := by
  obtain ⟨_, hf⟩ := h
  exact ⟨_, pull hf⟩

private theorem full_lift_of
    (ht : ∀ (χ : Bits) (f : V → Bool), (∀ e, G.mark (transfer χ) f e = false) →
      transfer χ = zeroBits ∧ ∀ u v, f u = f v)
    (hk' : ∀ (k y : Bool) (f : V → Bool), (∀ e, G.mark (k, y, y) f e = false) →
      (k, y, y) = zeroBits ∧ ∀ u v, f u = f v) : G.lift.Full := by
  intro χ f hf
  let g (v : V) (i : Bool) := f (v, i)
  obtain ⟨hχ, hg⟩ := ht χ _ (pull hf)
  by_cases he : Nonempty V
  · obtain ⟨v⟩ := he
    let k := g v false ^^ g v true
    obtain ⟨hk, h₀⟩ := hk' k χ.1 (fun u => g u false) fun e => by
      exact (read_first (G.lab e) χ (g (G.src e)) (g (G.dst e)) k (hg _ v)).trans (hf (e, false))
    have h₁ (u : V) : g u false = g u true := by
      have hu : (g u false ^^ g u true) = false := (hg u v).trans (congrArg Prod.fst hk)
      have eq : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
      exact eq _ _ hu
    refine ⟨?_, ?_⟩
    · have hz : ∀ d : Bits, transfer d = zeroBits → d.1 = false → d = zeroBits := by decide
      exact hz χ hχ (congrArg (fun p : Bits => p.2.1) hk)
    · rintro ⟨u, i⟩ ⟨w, j⟩
      change g u i = g w j
      cases i <;> cases j <;> (try simp only [← h₁]) <;> exact h₀ u w
  · have hc := (hk' true false (fun _ => false)
      (fun e => (he ⟨G.src e⟩).elim)).1
    contradiction

/-- Full parity passes to the two-sheet lift. Summing the equations on the
two sheets first makes the difference between the two potentials constant. -/
theorem Full.lift (h : G.Full) : G.lift.Full :=
  full_lift_of (fun _ => h _) (fun _ _ => h _)

/-- Replace a single indexed edge by a loop at `v` labelled `x`. -/
noncomputable def replace (G : Diagram V E) (e : E) (v : V) (x : Letter) : Diagram V E := by
  classical
  exact ⟨fun j => if j = e then v else G.src j,
    fun j => if j = e then v else G.dst j, fun j => if j = e then x else G.lab j⟩

/-- On a finite edge index, losing a positive edge and gaining none
strictly decreases cost. -/
theorem cost_lt [Finite E] {U : Type} {J : Diagram U E} {e : E}
    (hs : ∀ j, (J.lab j).live = true → (G.lab j).live = true)
    (he : (G.lab e).live = true) (hj : (J.lab e).live = false) :
    J.cost < G.cost := by
  let := Fintype.ofFinite E
  let i : {j // (J.lab j).live = true} → {j // (G.lab j).live = true} :=
    fun j => ⟨j.val, hs _ j.property⟩
  rw [cost, cost, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem i
    (fun _ _ h => Subtype.ext (congrArg (fun z : {j // (G.lab j).live = true} => z.val) h))
    (b := ⟨e, he⟩) ?_
  rintro ⟨j, h⟩
  have h' : j.val = e := congrArg Subtype.val h
  exact Bool.false_ne_true (hj.symm.trans (h' ▸ j.property))

/-- With finitely many edge indices, replacing a live edge by an empty loop strictly reduces
cost. -/
theorem cost_replace_idle [Finite E] {e : E} (he : (G.lab e).live = true) (v : V) :
    (G.replace e v idle).cost < G.cost := by
  apply cost_lt _ he (by simp [replace, Letter.live])
  intro j
  by_cases hj : j = e <;> simp [replace, hj, Letter.live]

private def add (χ ψ : Bits) : Bits :=
  (χ.1 ^^ ψ.1, χ.2.1 ^^ ψ.2.1, χ.2.2 ^^ ψ.2.2)

private lemma mark_add (χ ψ : Bits) (f g : V → Bool) (e : E) :
    G.mark (add χ ψ) (fun v => f v ^^ g v) e = (G.mark χ f e ^^ G.mark ψ g e) := by
  unfold mark
  cases G.lab e <;> simp [add, Letter.bit, Bool.xor_comm, Bool.xor_left_comm]

private def Possible (G : Diagram V E) (x : Letter) (t : E → Bool) : Prop :=
  ∃ (χ : Bits) (f : V → Bool), x.bit χ = false ∧ ∀ e, G.mark χ f e = t e

private lemma Possible.sum {x : Letter} {p q : E → Bool}
    (hp : G.Possible x p) (hq : G.Possible x q) :
    G.Possible x (fun e => p e ^^ q e) := by
  obtain ⟨χ, f, hχ, hf⟩ := hp
  obtain ⟨ψ, g, hψ, hg⟩ := hq
  refine ⟨add χ ψ, fun v => f v ^^ g v, ?_, fun e => by rw [mark_add, hf, hg]⟩
  have hx : x.bit (add χ ψ) = (x.bit χ ^^ x.bit ψ) := by
    cases x <;> simp [Letter.bit, add, Bool.xor_comm, Bool.xor_left_comm]
  rw [hx, hχ, hψ]
  rfl

private lemma possible_support [Finite E] [DecidableEq E] (x : Letter) (t : E → Bool)
    (h : ∀ e, t e = true → G.Possible x (fun j => decide (j = e))) : G.Possible x t := by
  let := Fintype.ofFinite E
  have aux (s : Finset E) : G.Possible x (fun j => if j ∈ s then t j else false) := by
    induction s using Finset.induction_on with
    | empty =>
      have hz (y : Letter) : y.bit zeroBits = false := by cases y <;> rfl
      exact ⟨zeroBits, fun _ => false, hz x, fun e => by simp [mark, hz]⟩
    | @insert e s he ih =>
      cases ht : t e with
      | false =>
        convert ih using 1
        funext j
        by_cases hj : j = e <;> simp [hj, ht, he]
      | true =>
        convert (h e ht).sum ih using 1
        funext j
        by_cases hj : j = e <;> simp [hj, ht, he]
  simpa using aux Finset.univ

private lemma prune [Finite E] (h : G.Full) (x : Letter) (t : E → Bool)
    (ht : ¬ G.Possible x t) :
    ∃ e, t e = true ∧ ∀ v, (G.replace e v x).Full := by
  classical
  obtain ⟨e, he, hn⟩ : ∃ e, t e = true ∧ ¬ G.Possible x (fun j => decide (j = e)) := by
    by_contra! h'
    exact ht (possible_support x t h')
  refine ⟨e, he, fun v χ f hf => h χ f ?_⟩
  have ho (j : E) (hj : j ≠ e) : G.mark χ f j = false := by
    simpa [mark, replace, hj] using hf j
  have hx : x.bit χ = false := by simpa [mark, replace] using hf e
  intro j
  by_cases hj : j = e
  · subst j
    cases hm : G.mark χ f e with
    | false => rfl
    | true =>
      exfalso
      apply hn
      refine ⟨χ, f, hx, fun j => ?_⟩
      by_cases hj : j = e
      · simp [hj, hm]
      · simp [hj, ho j hj]
  · exact ho j hj

/-- A coloring which changes across each `a` and agrees across empty steps. -/
def Alternates (G : Diagram V E) : Prop :=
  ∃ f : V → Bool, ∀ e, (G.lab e).live = false → G.mark (true, false, false) f e = false

/-- In a full diagram with finite edge set and an alternating coloring of the zero-cost part,
there is a positive edge whose sheet-one lift can be replaced by an empty loop at any vertex
while preserving full parity upstairs. -/
theorem Full.prune_lift [Finite E] (h : G.Full) (ha : G.Alternates) :
    ∃ e, (G.lab e).live = true ∧ ∀ v, (G.lift.replace (e, true) v idle).Full := by
  obtain ⟨f, hf⟩ := ha
  let ψ : Bits := (true, false, false)
  let t (p : E × Bool) := if p.2 then G.mark ψ f p.1 else false
  have hn : ¬ G.lift.Possible idle t := by
    rintro ⟨χ, F, _, hF⟩
    let g (v : V) (i : Bool) := F (v, i)
    have he (e : E) : G.mark (transfer χ) (fun v => g v false ^^ g v true) e =
        G.mark ψ f e := by
      refine (add_sheets (G.lab e) χ (g (G.src e)) (g (G.dst e))).trans ?_
      exact (congrArg₂ Bool.xor (hF (e, false)) (hF (e, true))).trans (Bool.false_xor _)
    have hz := (h (add (transfer χ) ψ)
        (fun v => g v false ^^ g v true ^^ f v) fun e => by
      rw [mark_add, he, Bool.xor_self]).1
    exact Bool.false_ne_true (congrArg Prod.fst hz.symm)
  obtain ⟨⟨e, i⟩, he, hr⟩ := prune h.lift idle t hn
  cases i with
  | false => contradiction
  | true =>
    refine ⟨e, ?_, hr⟩
    cases hl : (G.lab e).live with
    | true => rfl
    | false => exact (Bool.false_ne_true ((hf e hl).symm.trans he)).elim

/-- There exists a coloring on which `b` and `c` change color and `d` preserves it. -/
def Balanced (G : Diagram V E) : Prop :=
  ∃ f : V → Bool, ∀ e, (G.lab e).live = true → G.mark (false, true, true) f e = false

/-- Empty steps are loops, and a single map follows all `a` edges in either direction. -/
def Matched (G : Diagram V E) : Prop :=
  ∃ r : V → V, ∀ e, (G.lab e = idle → G.src e = G.dst e) ∧
    (G.lab e = a → r (G.src e) = G.dst e ∧ r (G.dst e) = G.src e)

/-- In a matched diagram a balanced coloring of the positive part induces
an alternating coloring of the zero-cost part upstairs. -/
theorem Matched.alternates_lift (h : G.Matched) (hb : G.Balanced) : G.lift.Alternates := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨f, hf⟩ := hb
  refine ⟨fun p => if p.2 then f (r p.1) else f p.1, ?_⟩
  rintro ⟨e, i⟩
  obtain ⟨he, ha⟩ := hr e
  specialize hf e
  cases hl : G.lab e <;> cases i <;>
    simp [lift, mark, hl, Letter.live, Letter.part, Letter.pass, Letter.bit] at he ha hf ⊢ <;>
    simp_all

/-- In a full diagram with finite edge set, for either prescribed label `b` or `c` there is a
`b` or `c` edge replaceable by a loop of that label at any vertex while preserving full parity.
-/
theorem Full.exchange [Finite E] (h : G.Full) (x : Letter)
    (hx : x.bit (false, true, true) = true) :
    ∃ e, (G.lab e).bit (false, true, true) = true ∧ ∀ v, (G.replace e v x).Full := by
  let ψ : Bits := (false, true, true)
  let t (e : E) := (G.lab e).bit ψ
  apply prune h x t
  rintro ⟨χ, f, hχ, hf⟩
  have hz := (h (add χ ψ) (fun v => f v ^^ false) fun e => by
    rw [mark_add, hf]
    simp [mark, t]).1
  have eq : ∀ z : Bits, add z ψ = zeroBits → z = ψ := by decide
  exact Bool.false_ne_true (hχ.symm.trans ((congrArg (fun z => x.bit z) (eq _ hz)).trans hx))

/-- Changing a single edge to a loop of the same cost preserves the total. -/
theorem cost_replace {e : E} {x : Letter} (h : (G.lab e).live = x.live) (v : V) :
    (G.replace e v x).cost = G.cost := by
  have eq : (fun j => ((G.replace e v x).lab j).live) = (fun j => (G.lab j).live) := by
    funext j
    by_cases hj : j = e <;> simp [replace, hj, h]
  unfold cost
  simp_rw [show ∀ j, ((G.replace e v x).lab j).live = (G.lab j).live from congrFun eq]

/-- Given distinct loop indices with equal labels in a full diagram, replacing the first by an
empty loop at its vertex preserves full parity. -/
theorem Full.discard_loop (h : G.Full) {i j : E} (hne : i ≠ j)
    (hi : G.src i = G.dst i) (hj : G.src j = G.dst j) (he : G.lab i = G.lab j) :
    (G.replace i (G.src i) idle).Full := by
  intro χ f hf
  apply h χ f
  intro k
  by_cases hk : k = i
  · simpa [mark, hk, hi, he, hj, replace, Ne.symm hne] using hf j
  · simpa [mark, replace, hk] using hf k

/-- Reverse a traversal. -/
theorem Step.symm {u v : V} {x : Letter} (h : G.Step u x v) : G.Step v x u := by
  cases h with
  | fwd e => exact Step.rev e
  | rev e => exact Step.fwd e

/-- Join walks at a common vertex. -/
theorem Read.append {u v z : V} {w w' : List Letter} (h : G.Read u w v)
    (h' : G.Read v w' z) : G.Read u (w ++ w') z := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact Read.cons hs (ih h')

/-- Traverse a walk backwards. -/
theorem Read.reverse {u v : V} {w : List Letter} (h : G.Read u w v) :
    G.Read v w.reverse u := by
  induction h with
  | nil => exact Read.nil _
  | cons hs _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons hs.symm (.nil _))

/-- Full parity implies that every pair of vertices can be joined by a walk. -/
theorem Full.connected (h : G.Full) (u v : V) : ∃ w, G.Read u w v := by
  classical
  let f (z : V) := decide (∃ w, G.Read z w v)
  have hf (e : E) : f (G.src e) = f (G.dst e) := by
    unfold f
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨_, .cons (.rev e) hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨_, .cons (.fwd e) hw⟩
  have hz (x : Letter) : x.bit zeroBits = false := by cases x <;> rfl
  have eq := (h zeroBits f fun e => by simp [mark, hz, hf]).2 u v
  exact of_decide_eq_true (eq.trans (decide_eq_true (show ∃ w, G.Read v w v from ⟨[], .nil _⟩)))

end Diagram

/-- Sum of the character on a word, modulo two. -/
def wordBit (χ : Bits) : List Letter → Bool
  | [] => false
  | x :: w => x.bit χ ^^ wordBit χ w

/-- The bit of a concatenation is the sum of the two bits. -/
theorem wordBit_append (χ : Bits) (w z : List Letter) :
    wordBit χ (w ++ z) = (wordBit χ w ^^ wordBit χ z) := by
  induction w <;> simp_all [wordBit]

/-- Reversing a word preserves its bit. -/
theorem wordBit_reverse (χ : Bits) (w : List Letter) :
    wordBit χ w.reverse = wordBit χ w := by
  induction w <;> simp_all [wordBit_append, wordBit, Bool.xor_comm]

namespace Diagram

variable {V E : Type} {G : Diagram V E}

/-- If there is no balanced coloring, there is a closed walk of positive edges with an odd total
number of `b` and `c` steps. -/
theorem odd_walk (hn : ¬ G.Balanced) :
    ∃ v w, G.Read v w v ∧ (∀ x ∈ w, Letter.live x = true) ∧
      wordBit (false, true, true) w = true := by
  classical
  by_contra! he
  apply hn
  let reach (v : V) : Set V := {u | ∃ w, G.Read v w u ∧ ∀ x ∈ w, Letter.live x = true}
  have hne (v : V) : (reach v).Nonempty := ⟨v, [], .nil _, by simp⟩
  have sub {v z : V} {x : Letter} (s : G.Step v x z) (hx : x.live = true) :
      reach z ⊆ reach v := by
    rintro u ⟨w, hw, hf⟩
    exact ⟨_, .cons s hw, by simpa [hx] using hf⟩
  let root (v : V) := (hne v).choose
  have hp (v : V) : ∃ w, G.Read v w (root v) ∧ ∀ x ∈ w, Letter.live x = true :=
    (hne v).choose_spec
  choose w hw hl using hp
  refine ⟨fun v => wordBit (false, true, true) (w v), fun e hel => ?_⟩
  have hsame : reach (G.src e) = reach (G.dst e) :=
    Set.Subset.antisymm (sub (.rev e) hel) (sub (.fwd e) hel)
  have hr : root (G.src e) = root (G.dst e) := by
    unfold root
    congr 1
    rw [hsame]
  have hs := (hw (G.src e)).reverse
  rw [hr] at hs
  have ho := he _ _ (Read.cons (Step.fwd e) ((hw (G.dst e)).append hs))
      (by simp only [List.forall_mem_cons, List.forall_mem_append, List.mem_reverse]
          exact ⟨hel, hl _, hl _⟩)
  simpa [mark, wordBit, wordBit_append, wordBit_reverse, Bool.xor_comm] using ho

/-- A potential realizing a character computes its value on every walk. -/
theorem Read.bit {u v : V} {w : List Letter} (h : G.Read u w v)
    {χ : Bits} {f : V → Bool} (hf : ∀ e, G.mark χ f e = false) :
    wordBit χ w = (f u ^^ f v) := by
  have hs {u v : V} {x : Letter} (s : G.Step u x v) : x.bit χ = (f u ^^ f v) := by
    have he (e : E) : (G.lab e).bit χ = (f (G.src e) ^^ f (G.dst e)) := by
      simpa [mark] using hf e
    cases s with
    | fwd e => exact he e
    | rev e => rw [he, Bool.xor_comm]
  induction h with
  | nil => simp [wordBit]
  | cons s _ ih => simp [wordBit, hs s, ih, Bool.xor_left_comm, Bool.xor_comm]

/-- Full parity excludes a potential for the crossing bit. -/
theorem Full.active (h : G.Full) : G.Active := by
  rintro ⟨f, hf⟩
  exact Bool.false_ne_true (congrArg Prod.fst (h _ f hf).1.symm)

private lemma no_last (h : G.lift.Active) : ¬ G.lift.Fits (false, false, true) := by
  rintro ⟨f, hf⟩
  apply h
  refine ⟨fun p => f (p.1, !p.2), ?_⟩
  rintro ⟨e, i⟩
  specialize hf (e, !i)
  cases hx : G.lab e <;> cases i <;>
    simpa [mark, lift, hx, pass, part, Letter.bit] using hf

private lemma no_middle (h : G.lift.Active) : ¬ G.lift.lift.Fits (false, true, false) :=
  fun ht => no_last h ht.pullback

private lemma no_pair (h : G.lift.Active) : ¬ G.lift.lift.lift.Fits (false, true, true) :=
  fun ht => no_middle h ht.pullback

private lemma no_all (h : G.lift.Active) : ¬ G.lift.lift.Fits (true, true, true) :=
  fun ht => no_last h ht.pullback

/-- When each of the first three lifts has no potential for crossings
and any two vertices of the third can be joined, the fourth lift has full parity. -/
theorem full_four (h₁ : G.lift.Active) (h₂ : G.lift.lift.Active)
    (h₃ : G.lift.lift.lift.Active)
    (hc : ∀ u v, ∃ w, G.lift.lift.lift.Read u w v) :
    G.lift.lift.lift.lift.Full := by
  have rule (χ : Bits) (hs : χ.1 = false ∨ χ.2.1 = χ.2.2)
      (f) (hf : ∀ e, G.lift.lift.lift.mark χ f e = false) :
      χ = zeroBits ∧ ∀ u v, f u = f v := by
    have ht : G.lift.lift.lift.Fits χ := ⟨f, hf⟩
    have hz : χ = zeroBits := by
      obtain ⟨i, j, k⟩ := χ
      cases i <;> cases j <;> cases k
      · rfl
      · exact (no_last h₃ ht).elim
      · exact (no_middle h₂ ht).elim
      · exact (no_pair h₁ ht).elim
      · exact (h₃ ht).elim
      · simp at hs
      · simp at hs
      · exact (no_all h₂ ht).elim
    refine ⟨hz, ?_⟩
    subst χ
    have z (x : Letter) : x.bit zeroBits = false := by cases x <;> rfl
    have hw (w : List Letter) : wordBit zeroBits w = false := by
      induction w with
      | nil => rfl
      | cons x w ih => rw [wordBit, z, ih, Bool.false_xor]
    intro u v
    obtain ⟨w, h⟩ := hc u v
    simpa [hw] using (h.bit hf).symm
  exact full_lift_of (fun _ => rule _ (Or.inl rfl)) (fun _ _ => rule _ (Or.inr rfl))

end Diagram
end MathlibExt.GroupTheory.BinaryBranchShift
