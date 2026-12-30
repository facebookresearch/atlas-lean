/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Recursive.Halts
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum

/-!
# A finite stack machine in integer coordinates

A chart pairs two affine copies of the same lattice. Pushing a symbol uses a
residue class and reading the empty stack uses a lattice of one lower rank.
Control states are represented by their nontermination predicates on stacks.
We retain all pairs of states and elementary charts on which the marks agree.
This finite selection need not be effective. Only the input address must be
computed from the input.
-/

noncomputable section

namespace MathlibExt.GroupTheory.OrderableWordProblem

/-- Two affine charts on a common lattice of finite rank in the address space
`K → ℤ`, both with injective linear part. -/
public structure Chart (K : Type) where
  /-- Parameter coordinates. -/
  I : Type
  [fin : Finite I]
  /-- Source offset. -/
  u : K → ℤ
  /-- Target offset. -/
  v : K → ℤ
  /-- Source linear part. -/
  h : (I → ℤ) →+ (K → ℤ)
  /-- Target linear part. -/
  k : (I → ℤ) →+ (K → ℤ)
  hinj : Function.Injective h
  kinj : Function.Injective k

attribute [instance] Chart.fin

/-- Interpret `Computability.encodeNat n` in base three with the first bit least
significant, using digit 1 for false and 2 for true. The empty list gives zero. -/
@[expose] public def address (n : ℕ) : ℕ :=
  (Computability.encodeNat n).foldr (fun b t => cond b 2 1 + 3 * t) 0

/-- The address function on natural numbers is primitive recursive. -/
public lemma address_primrec : Primrec address :=
  Primrec.list_foldr (h := fun _ (z : Bool × ℕ) => cond z.1 2 1 + 3 * z.2)
    MetaMathlibExt.TM2Recursive.primrec_encodeNat (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.const 2) (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.snd.comp Primrec.snd)))

/-- A finite chart system with a Boolean mark invariant along each rule and false
at the terminal origin. Testing for a false mark in the initial state, at the vector
with `address n` on the input stack and zeros elsewhere, is not computable in `n`.
Every predicate constant along rules and true at the terminal origin holds on all
such inputs with false mark. -/
public structure ChartSystem where
  /-- Stack indices. -/
  K : Type
  [fk : Finite K]
  [dk : DecidableEq K]
  /-- Control states. -/
  Q : Type
  [fq : Finite Q]
  /-- Rules. -/
  R : Type
  [fr : Finite R]
  /-- Source states. -/
  src : R → Q
  /-- Target states. -/
  dst : R → Q
  /-- Address charts. -/
  chart : R → Chart K
  /-- The input stack. -/
  input : K
  /-- The initial control state. -/
  start : Q
  /-- A terminal control state. -/
  stop : Q
  /-- A Boolean invariant. -/
  mark : Q → (K → ℤ) → Bool
  terminal : mark stop 0 = false
  stable : ∀ r z, mark (src r) ((chart r).u + (chart r).h z) =
    mark (dst r) ((chart r).v + (chart r).k z)
  accepts : ∀ P : Q → (K → ℤ) → Prop, P stop 0 →
    (∀ r z, P (src r) ((chart r).u + (chart r).h z) ↔
      P (dst r) ((chart r).v + (chart r).k z)) →
    ∀ n, mark start (Pi.single input (address n : ℤ)) = false →
      P start (Pi.single input (address n : ℤ))
  hard : ¬ ComputablePred (fun n => mark start (Pi.single input (address n : ℤ)) = false)

attribute [instance] ChartSystem.fk ChartSystem.dk ChartSystem.fq ChartSystem.fr

private structure Digits (A : Type) where
  base : ℤ
  digit : A → ℤ
  inj : Function.Injective digit
  pos : 0 < base
  bounds : ∀ x, 0 < digit x ∧ digit x < base

variable {A : Type}

private def encode (d : Digits A) : List A → ℤ
  | [] => 0
  | x :: l => d.digit x + d.base * encode d l

private lemma residue (d : Digits A) (x : A) (z : ℤ) :
    (d.digit x + d.base * z) % d.base = d.digit x := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (d.bounds x).1.le (d.bounds x).2]

private lemma decode (d : Digits A) (x : A) (z : ℤ) (l : List A) :
    encode d l = d.digit x + d.base * z ↔ ∃ t, l = x :: t ∧ encode d t = z := by
  constructor
  · intro h
    have ht := congrArg (· % d.base) h
    simp only [residue] at ht
    cases l with
    | nil => exact ((d.bounds x).1.ne (by simpa [encode] using ht)).elim
    | cons y l =>
      rw [encode, residue] at ht
      obtain rfl := d.inj ht
      rw [encode, add_right_inj, mul_right_inj' d.pos.ne'] at h
      exact ⟨l, rfl, h⟩
  · rintro ⟨t, rfl, rfl⟩
    rfl

private lemma encode_inj (d : Digits A) : Function.Injective (encode d) := by
  intro l t e
  induction t generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons x l =>
      obtain ⟨_, h, _⟩ := (decode d x (encode d l) []).mp e.symm
      contradiction
  | cons x t ih =>
    obtain ⟨s, rfl, h⟩ := (decode d x (encode d t) l).mp e
    rw [ih h]

variable {K : Type} [DecidableEq K] {Γ : K → Type}
  (d : ∀ i, Digits (Γ i))

private abbrev Stacks (Γ : K → Type) := ∀ i, List (Γ i)

private def vector (s : Stacks Γ) (i : K) := encode (d i) (s i)

private def scale (i : K) : (K → ℤ) →+ (K → ℤ) where
  toFun z := Function.update z i ((d i).base * z i)
  map_zero' := by ext j; by_cases h : j = i <;> simp [h]
  map_add' a b := by ext j; by_cases h : j = i <;> simp [h, mul_add]

private lemma scale_inj (i : K) : Function.Injective (scale d i) := by
  intro a b h
  funext j
  have e := congrFun h j
  by_cases hj : j = i
  · simpa only [hj, scale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self,
      mul_right_inj' (d i).pos.ne'] using e
  · simpa [scale, hj] using e

private def push (i : K) (x : Γ i) (s : Stacks Γ) :=
  Function.update s i (x :: s i)

private lemma push_vector (i : K) (x : Γ i) (s : Stacks Γ) :
    vector d (push i x s) = Pi.single i ((d i).digit x) + scale d i (vector d s) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [vector, push, scale, encode]
  · simp [h, vector, push, scale]

private lemma push_range (i : K) (x : Γ i) (z : K → ℤ) (s : Stacks Γ)
    (e : vector d s = Pi.single i ((d i).digit x) + scale d i z) :
    ∃ t, s = push i x t ∧ vector d t = z := by
  obtain ⟨l, hl, _⟩ := (decode (d i) x (z i) (s i)).mp
    (by simpa [vector, scale] using congrFun e i)
  let t := Function.update s i l
  have he : s = push i x t := by
    simp [push, t, ← hl]
  refine ⟨t, he, scale_inj d i ?_⟩
  rw [he, push_vector] at e
  exact add_left_cancel e

private def omitCoord (i : K) : ({j // j ≠ i} → ℤ) →+ (K → ℤ) where
  toFun z j := if h : j ≠ i then z ⟨j, h⟩ else 0
  map_zero' := by ext j; simp
  map_add' a b := by ext j; by_cases h : j = i <;> simp [h]

private lemma omitCoord_inj (i : K) : Function.Injective (omitCoord i) := by
  intro a b e
  funext j
  simpa [omitCoord, j.property] using congrFun e j.val

private abbrev Mode (Γ : K → Type) :=
  K ⊕ K ⊕ ((Σ i, Γ i) × Bool)

variable [Finite K]

-- In a nonempty branch the parameter always describes the tail. For a peek
-- both charts put the digit back. For a push or pop just one does.
private def pattern : Mode Γ → Chart K
  | .inl i =>
    ⟨K, 0, Pi.single i 1, .id _, .id _, Function.injective_id, Function.injective_id⟩
  | .inr (.inl i) =>
    ⟨{j // j ≠ i}, 0, 0, omitCoord i, omitCoord i, omitCoord_inj i, omitCoord_inj i⟩
  | .inr (.inr (⟨i, x⟩, false)) =>
    ⟨K, 0, Pi.single i ((d i).digit x), .id _, scale d i, Function.injective_id, scale_inj d i⟩
  | .inr (.inr (⟨i, x⟩, true)) =>
    ⟨K, Pi.single i ((d i).digit x), Pi.single i ((d i).digit x),
      scale d i, scale d i, scale_inj d i, scale_inj d i⟩

private def bit (q : Stacks Γ → Prop) (v : K → ℤ) : Bool := by
  classical
  exact decide (∃ s, vector d s = v ∧ q s)

omit [Finite K] [DecidableEq K] in
private lemma bit_eq (q : Stacks Γ → Prop) (s : Stacks Γ) :
    bit d q (vector d s) = false ↔ ¬ q s := by
  have hi : Function.Injective (vector d) := fun _ _ h =>
    funext fun i => encode_inj (d i) (congrFun h i)
  simp [bit, hi.eq_iff]

omit [Finite K] in
private lemma bit_push (q : Stacks Γ → Prop) (i : K) (x : Γ i) (z : K → ℤ) :
    bit d q (Pi.single i ((d i).digit x) + scale d i z) =
      bit d (fun s => q (push i x s)) z := by
  classical
  unfold bit
  congr 1
  apply propext
  constructor
  · rintro ⟨s, e, h⟩
    obtain ⟨t, rfl, ht⟩ := push_range d i x z s e
    exact ⟨t, ht, h⟩
  · rintro ⟨t, rfl, h⟩
    exact ⟨_, push_vector d i x t, h⟩

private def compatible (a b : (K → ℤ) → Bool) (c : Chart K) :=
  ∀ z, a (c.u + c.h z) = b (c.v + c.k z)

-- Test an arbitrary predicate on controls and addresses. It suffices to
-- propagate it along the finite family of compatible chart pairs.
private def Respects (S : Set (Stacks Γ → Prop)) (P : (Stacks Γ → Prop) → (K → ℤ) → Prop) :=
  ∀ q ∈ S, ∀ r ∈ S, ∀ a : Mode Γ, compatible (bit d q) (bit d r) (pattern d a) →
    ∀ z, P q ((pattern d a).u + (pattern d a).h z) ↔ P r ((pattern d a).v + (pattern d a).k z)

section

variable {d} {S : Set (Stacks Γ → Prop)} {P : (Stacks Γ → Prop) → (K → ℤ) → Prop}
  (hP : Respects d S P) {q r : Stacks Γ → Prop}

include hP

private lemma push_step (hq : q ∈ S) (hr : r ∈ S) (i : K) (x : Γ i)
    (h : ∀ t, q t = r (push i x t)) (s : Stacks Γ) :
    P q (vector d s) ↔ P r (vector d (push i x s)) := by
  have ha := hP q hq r hr (.inr (.inr (⟨i, x⟩, false))) (by
    intro z
    change K → ℤ at z
    change bit d q (0 + z) = bit d r (Pi.single i ((d i).digit x) + scale d i z)
    rw [zero_add, bit_push, ← funext h]) (vector d s)
  rw [push_vector]
  change P q (0 + vector d s) ↔ P r (Pi.single i ((d i).digit x) + scale d i (vector d s)) at ha
  rwa [zero_add] at ha

private lemma peek_step (hq : q ∈ S) (hr : r ∈ S) (i : K) (x : Γ i)
    (h : ∀ t, q (push i x t) = r (push i x t)) (s : Stacks Γ) :
    P q (vector d (push i x s)) ↔ P r (vector d (push i x s)) := by
  have ha := hP q hq r hr (.inr (.inr (⟨i, x⟩, true))) (by
    intro z
    change K → ℤ at z
    change bit d q (Pi.single i ((d i).digit x) + scale d i z) =
      bit d r (Pi.single i ((d i).digit x) + scale d i z)
    rw [bit_push, bit_push, ← funext h]) (vector d s)
  rw [push_vector]
  exact ha

private lemma empty_step (hq : q ∈ S) (hr : r ∈ S) (i : K)
    (h : ∀ t, t i = [] → q t = r t) (s : Stacks Γ) (hs : s i = []) :
    P q (vector d s) ↔ P r (vector d s) := by
  have ha := hP q hq r hr (.inr (.inl i)) (by
    intro z
    change bit d q (0 + omitCoord i z) = bit d r (0 + omitCoord i z)
    rw [zero_add]
    have he (t : Stacks Γ) (ht : vector d t = omitCoord i z) : t i = [] :=
      encode_inj (d i) (by simpa [vector, omitCoord, encode] using congrFun ht i)
    unfold bit
    congr 1
    exact propext (exists_congr fun t => and_congr_right fun ht => iff_of_eq (h t (he t ht))))
    (fun j => vector d s j.val)
  have hv : omitCoord i (fun j => vector d s j.val) = vector d s := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [vector, hs, omitCoord, encode]
    · simp [omitCoord, hj]
  change P q (0 + omitCoord i (fun j => vector d s j.val)) ↔
    P r (0 + omitCoord i (fun j => vector d s j.val)) at ha
  rwa [hv, zero_add] at ha

private lemma terminal_step (h : (fun _ => False) ∈ S) (h0 : P (fun _ => False) 0)
    (v : K → ℤ) : P (fun _ => False) v := by
  let p := P (fun _ => False)
  have unit (i : K) (w : K → ℤ) : p (Pi.single i 1 + w) ↔ p w := by
    have he := hP _ h _ h (.inl i) (by intro z; simp [bit]) w
    change p (0 + w) ↔ p (Pi.single i 1 + w) at he
    rw [zero_add] at he
    exact he.symm
  have allShift : ∀ w, p (v + w) ↔ p w := by
    induction v using Pi.single_induction with
    | zero => simp
    | add a b ha hb => intro w; rw [add_assoc, ha, hb]
    | single i m =>
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => intro w; rw [add_comm _ (1 : ℤ), Pi.single_add, add_assoc, unit, ih]
      | pred m ih =>
        intro w
        rw [← unit i (Pi.single i _ + w), ← add_assoc, ← Pi.single_add,
          add_comm (1 : ℤ), sub_add_cancel, ih]
  simpa using (allShift 0).mpr h0

end

section Simulation

variable (tm : Turing.FinTM2)

private abbrev Statement := Turing.TM2.Stmt tm.Γ tm.Λ tm.σ

private abbrev Config := Turing.TM2.Cfg tm.Γ tm.Λ tm.σ

private def live (l : Option tm.Λ) (v : tm.σ) (s : Stacks tm.Γ) :=
  ¬ (StateTransition.eval tm.step (show Config tm from ⟨l, v, s⟩)).Dom

private def run (a : Statement tm) (v : tm.σ) (s : Stacks tm.Γ) :=
  ¬ (StateTransition.eval tm.step (Turing.TM2.stepAux a v s)).Dom

private lemma enter (l : tm.Λ) (v : tm.σ) :
    live tm (some l) v = run tm (tm.m l) v := by
  funext s
  unfold live run
  have h : StateTransition.Reaches tm.step (show Config tm from ⟨some l, v, s⟩)
      (Turing.TM2.stepAux (tm.m l) v s) := Relation.ReflTransGen.single rfl
  rw [StateTransition.reaches_eval h]

private lemma finish (v : tm.σ) : live tm none v = fun _ => False := by
  funext s
  have h : (StateTransition.eval tm.step (show Config tm from ⟨none, v, s⟩)).Dom :=
    Part.dom_iff_mem.mpr ⟨_, StateTransition.mem_eval.mpr ⟨.refl, rfl⟩⟩
  exact propext (iff_false_intro (not_not_intro h))

private def statements : Finset (Option (Statement tm)) :=
  Turing.TM2.stmts tm.m (@Finset.univ _ tm.ΛFin)

private def controls : Set (Stacks tm.Γ → Prop) :=
  insert (fun _ => False) {q | ∃ a, some a ∈ statements tm ∧ ∃ v, q = run tm a v}

private lemma controls_finite : (controls tm).Finite := by
  let _ := tm.σFin
  refine Set.Finite.insert _ ?_
  apply (Set.finite_range (fun p : ↥(statements tm) × tm.σ =>
    run tm (p.1.val.getD .halt) p.2)).subset
  rintro q ⟨a, ha, v, rfl⟩
  exact ⟨(⟨some a, ha⟩, v), rfl⟩

private lemma root (l : tm.Λ) : some (tm.m l) ∈ statements tm := by
  let _ := tm.ΛFin
  classical
  apply Finset.some_mem_insertNone.mpr
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Turing.TM2.stmts₁_self⟩

private lemma run_mem {a : Statement tm} (ha : some a ∈ statements tm) (v : tm.σ) :
    run tm a v ∈ controls tm := Or.inr ⟨a, ha, v, rfl⟩

variable [Finite tm.K] (ds : ∀ i, Digits (tm.Γ i))
  {P : (Stacks tm.Γ → Prop) → (tm.K → ℤ) → Prop}

private def atBoundary (P : (Stacks tm.Γ → Prop) → (tm.K → ℤ) → Prop) (c : Config tm) :=
  P (live tm c.l c.var) (vector ds c.stk)

-- Induction on one statement tree suffices even when its final jump is recursive.
private lemma segment (hp : Respects ds (controls tm) P)
    (a : Statement tm) (ha : some a ∈ statements tm) (v : tm.σ) (s : Stacks tm.Γ) :
    atBoundary tm ds P (Turing.TM2.stepAux a v s) → P (run tm a v) (vector ds s) := by
  classical
  induction a generalizing v s with
  | goto | halt => exact id
  | load f a ih =>
    exact ih (Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) ha)
      (f v) s
  | branch f a b ia ib =>
    unfold run
    cases e : f v
    · simp only [Turing.TM2.stepAux, e, Bool.cond_false]
      exact ib (Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) ha) v s
    · simp only [Turing.TM2.stepAux, e, Bool.cond_true]
      exact ia (Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) ha) v s
  | push i f a ih =>
    have hm : some a ∈ statements tm :=
      Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) ha
    intro h
    exact (push_step hp (run_mem tm ha v) (run_mem tm hm v) i (f v) (fun _ => rfl) s).mpr
      (ih hm v (push i (f v) s) h)
  | peek i f a ih =>
    have hm : some a ∈ statements tm :=
      Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) ha
    intro h
    have hy := ih hm (f v (s i).head?) s h
    cases e : s i with
    | nil =>
      rw [e] at hy
      exact (empty_step hp (run_mem tm ha v) (run_mem tm hm (f v none)) i
        (by intro t ht; simp [run, ht]) s e).mpr hy
    | cons x l =>
      rw [e] at hy
      have he := peek_step hp (run_mem tm ha v) (run_mem tm hm (f v (some x))) i x
        (by intro t; simp [run, push]) (Function.update s i l)
      simp only [push, Function.update_self, Function.update_idem, ← e,
        Function.update_eq_self] at he
      exact he.mpr hy
  | pop i f a ih =>
    have hm : some a ∈ statements tm :=
      Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) ha
    intro h
    have hy := ih hm (f v (s i).head?) (Function.update s i (s i).tail) h
    cases e : s i with
    | nil =>
      rw [e, List.tail_nil, ← e, Function.update_eq_self, e] at hy
      exact (empty_step hp (run_mem tm ha v) (run_mem tm hm (f v none)) i (by
        intro t ht
        simp only [run, Turing.TM2.stepAux, ht, List.head?_nil, List.tail_nil]
        rw [show Function.update t i [] = t by rw [← ht, Function.update_eq_self]]) s e).mpr hy
    | cons x l =>
      rw [e] at hy
      have he := push_step hp (run_mem tm hm (f v (some x))) (run_mem tm ha v) i x
        (by intro t; simp [run, push]) (Function.update s i l)
      simp only [push, Function.update_self, Function.update_idem, ← e,
        Function.update_eq_self] at he
      exact he.mp hy

private lemma simulate (hp : Respects ds (controls tm) P) (h0 : P (fun _ => False) 0)
    (c : Config tm) (h : (StateTransition.eval tm.step c).Dom) : atBoundary tm ds P c := by
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp h
  refine StateTransition.evalInduction (C := atBoundary tm ds P) hb ?_
  rintro ⟨_ | l, v, s⟩ _ ih
  · change P (live tm none v) (vector ds s)
    rw [finish]
    exact terminal_step hp (Set.mem_insert _ _) h0 _
  · change P (live tm (some l) v) (vector ds s)
    rw [enter]
    exact segment tm ds hp _ (root tm l) v s (ih _ rfl)

end Simulation

private def number (A : Type) [Finite A] : Digits A := by
  letI := Fintype.ofFinite A
  refine ⟨(Fintype.card A : ℤ) + 1, fun x => (Fintype.equivFin A x).val + (1 : ℤ), ?_,
    by omega, by intro x; omega⟩
  intro x y h
  change (↑(Fintype.equivFin A x).val : ℤ) + 1 = (Fintype.equivFin A y).val + 1 at h
  exact (Fintype.equivFin A).injective (Fin.ext (by omega))

private def binary (e : A ≃ Bool) : Digits A where
  base := 3
  digit x := cond (e x) 2 1
  inj := by
    intro x y h
    apply e.injective
    cases hx : e x <;> cases hy : e y <;> simp_all
  pos := by decide
  bounds x := by cases e x <;> decide

private def alphabet (tm : Turing.FinTM2) [hf : ∀ i, Finite (tm.Γ i)]
    (e : tm.Γ tm.k₀ ≃ Bool) (i : tm.K) : Digits (tm.Γ i) :=
  if h : i = tm.k₀ then h.symm ▸ binary e else number (tm.Γ i)

private lemma initial (tm : Turing.FinTM2) [∀ i, Finite (tm.Γ i)]
    (e : tm.Γ tm.k₀ ≃ Bool) (n : ℕ) :
    vector (alphabet tm e)
      (show Config tm from Turing.initList tm ((Computability.encodeNat n).map e.symm)).stk =
      Pi.single tm.k₀ (address n : ℤ) := by
  ext i
  by_cases h : i = tm.k₀
  · subst i
    simp only [Turing.initList, vector, alphabet, dite_eq_left, Pi.single_eq_same, address]
    change encode (binary e) ((Computability.encodeNat n).map e.symm) = (address n : ℤ)
    unfold address
    induction Computability.encodeNat n with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, encode, List.foldr_cons, ih]
      simp only [binary, Equiv.apply_symm_apply]
      cases b <;> simp
  · simp [vector, Turing.initList, h, encode]

private lemma universal :
    ∃ (tm : Turing.FinTM2) (_ : ∀ i, Finite (tm.Γ i)) (e : tm.Γ tm.k₀ ≃ Bool),
      ¬ ComputablePred (fun n => MetaMathlibExt.TM2Recursive.TM2HaltsOn tm
        ((Computability.encodeNat n).map e.symm)) := by
  let bad (n : ℕ) := ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom
  have he : REPred bad := (ComputablePred.halting_problem_re 0).comp (Primrec.ofNat _).to_comp
  obtain ⟨tm, hf, e, h⟩ := MetaMathlibExt.TM2Recursive.exists_finite_tm2HaltsOn_iff_of_rePred he
  refine ⟨tm, hf, e, fun hc => ?_⟩
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_of_manyOneReducible _ hc
  refine ⟨Encodable.encode, Primrec.encode.to_comp, fun c => ?_⟩
  exact (show (c.eval 0).Dom ↔ bad (Encodable.encode c) by simp [bad]).trans (h _)

/-- There exists a finite chart system whose predicate of having a false initial mark
is not computable on the addresses of natural number inputs. -/
public theorem exists_chartSystem : Nonempty ChartSystem := by
  classical
  obtain ⟨tm, hf, e, hu⟩ := universal
  let _ := tm.kFin
  let _ : ∀ i, Finite (tm.Γ i) := hf
  let ds := alphabet tm e
  let S := controls tm
  let _ : Finite S := (controls_finite tm).to_subtype
  let start : S := ⟨live tm (some tm.main) tm.initialState, by
    rw [enter]
    exact run_mem tm (root tm _) _⟩
  let stop : S := ⟨fun _ => False, Set.mem_insert _ _⟩
  let R := {r : S × S × Mode tm.Γ //
    compatible (bit ds r.1.val) (bit ds r.2.1.val) (pattern ds r.2.2)}
  let init (n : ℕ) : Config tm := Turing.initList tm ((Computability.encodeNat n).map e.symm)
  have he (n : ℕ) : bit ds start.val (Pi.single tm.k₀ (address n : ℤ)) = false ↔
      (StateTransition.eval tm.step (init n)).Dom := by
    rw [← initial tm e n, bit_eq]
    exact not_not
  refine ⟨{ K := tm.K, Q := S, R := R
            src := fun r => r.val.1, dst := fun r => r.val.2.1
            chart := fun r => pattern ds r.val.2.2
            input := tm.k₀, start := start, stop := stop
            mark := fun q => bit ds q.val
            terminal := by simp [stop, bit]
            stable := fun r => r.property
            accepts := ?_
            hard := ?_ }⟩
  · intro P h0 hp n hn
    let p := fun q v => ∀ h : q ∈ S, P ⟨q, h⟩ v
    have hs : Respects ds S p := by
      intro q hq r hr a hc z
      have h := hp ⟨(⟨q, hq⟩, ⟨r, hr⟩, a), hc⟩ z
      exact ⟨fun h' _ => h.mp (h' hq), fun h' _ => h.mpr (h' hr)⟩
    have hh := simulate tm ds hs (fun _ => h0) (init n) ((he n).mp hn)
    rw [← initial tm e n]
    exact hh start.property
  · intro hc
    apply hu
    apply ComputablePred.computable_of_manyOneReducible _ hc
    exact ⟨id, Computable.id, fun n => (he n).symm⟩

end MathlibExt.GroupTheory.OrderableWordProblem
