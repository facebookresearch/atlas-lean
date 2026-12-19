/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-!
# Finite entailment for equality-free positive Horn sentences

We represent the two players' witnesses by operations. A finite diagram of operation
applications that is soluble in every finite algebra is soluble in any nonempty algebra:
identify forced equalities, then evaluate the resulting acyclic diagram. The relations in a
finite candidate consist exactly of the atoms witnessed by a play of the positive sentence.
If every candidate satisfied the second sentence, matching those atoms against its refutation
strategy would give a soluble diagram in the original countermodel.

Statement source: UnsolvedMath v1.8.0, record UM-00003342 (CC BY 4.0), after Open Problem Garden
37863. See Bova and Mogavero, LICS 2017, Theorem 9.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.PositiveHornFiniteEntailmentOpenGardenProblem37863Wanted

open FirstOrder FirstOrder.Language

/-- Equality-free positive Horn formulas: the formulas built from relational atoms `R(t₁, …, tₗ)`
by conjunction `⊓` and the quantifiers `∀` (`BoundedFormula.all`) and `∃` (`BoundedFormula.ex`).
No `=`, `⊥`, `¬`, `∨` or `→` occurs (Mathlib encodes `⊓` and `∃` through `→` and `⊥`; this
predicate only admits those encodings of conjunctions and existential quantifiers). -/
inductive IsPositiveHorn {L : Language} {α : Type*} : {n : ℕ} → L.BoundedFormula α n → Prop
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IsPositiveHorn (BoundedFormula.rel R ts)
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n} :
      IsPositiveHorn φ → IsPositiveHorn ψ → IsPositiveHorn (φ ⊓ ψ)
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} : IsPositiveHorn φ → IsPositiveHorn φ.all
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} : IsPositiveHorn φ → IsPositiveHorn φ.ex

/-- Open Problem Garden 37863 (B. Martin), equality-free form: the fragment `pH ∧ ¬pH` has the
finite model property. For every relational language `L` and equality-free positive Horn sentences
`φ`, `ψ`, if `φ ∧ ¬ψ` holds in some nonempty `L`-structure then it holds in a finite nonempty
`L`-structure; equivalently, `φ` entails `ψ` as soon as `φ → ψ` holds in every finite nonempty
structure. -/
def positiveHornFiniteModelProperty : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [L.IsRelational] (φ ψ : L.Sentence),
    IsPositiveHorn φ → IsPositiveHorn ψ →
    (∃ (M : Type) (_ : L.Structure M), Nonempty M ∧ M ⊨ φ ∧ ¬ M ⊨ ψ) →
    ∃ (M : Type) (_ : L.Structure M), Finite M ∧ Nonempty M ∧ M ⊨ φ ∧ ¬ M ⊨ ψ

private structure Signature where
  Op : Type
  Arg : Op → Type

private abbrev Operations (S : Signature) (A : Type) := (s : S.Op) → (S.Arg s → A) → A

private structure Diagram (S : Signature) (V : Type) where
  link : V → V → Prop
  edge : V → (s : S.Op) → (S.Arg s → V) → Prop

private def Solution {S : Signature} {V A : Type} (D : Diagram S V) (F : Operations S A)
    (v : V → A) : Prop :=
  (∀ x y, D.link x y → v x = v y) ∧
  ∀ x s a, D.edge x s a → v x = F s (v ∘ a)

private def Everywhere {S : Signature} {V : Type} (D : Diagram S V) : Prop :=
  ∀ (A : Type) [Finite A] [Nonempty A] (F : Operations S A), ∃ v, Solution D F v

private theorem no_cyclic_shift {B : Type} [Fintype B] [Nonempty B] (next : B → B)
    (r : B → ZMod (Fintype.card B + 1)) (h : ∀ b, r (next b) = r b + 1) : False := by
  classical
  let b := Classical.arbitrary B
  have hit (n : ℕ) : ∃ c, r c = r b + n := by
    induction n with
    | zero => exact ⟨b, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨next c, by rw [h, hc, Nat.cast_succ, add_assoc]⟩
  have sur : Function.Surjective r := by
    intro y
    obtain ⟨c, hc⟩ := hit (y - r b).val
    exact ⟨c, by rw [hc, ZMod.natCast_zmod_val]; abel⟩
  have hc := Fintype.card_le_of_surjective r sur
  rw [ZMod.card] at hc
  omega

private theorem edge_wellFounded {S : Signature} {V : Type} [Finite V] (D : Diagram S V)
    (hD : Everywhere D) :
    WellFounded (fun x y => ∃ s a, D.edge y s a ∧ ∃ i, a i = x) := by
  classical
  let R (x y : V) := ∃ s a, D.edge y s a ∧ ∃ i, a i = x
  change WellFounded R
  constructor
  intro x
  by_contra hx
  let B := {y : V // ¬Acc R y}
  let : Fintype B := Fintype.ofFinite B
  let : Nonempty B := ⟨⟨x, hx⟩⟩
  have bad (b : B) : ∃ s a i, D.edge b.val s a ∧ ¬Acc R (a i) := by
    by_contra! hall
    apply b.property
    constructor
    rintro _ ⟨s, a, he, i, rfl⟩
    exact hall s a i he
  choose sym args slot edge notAcc using bad
  let next (b : B) : B := ⟨args b (slot b), notAcc b⟩
  let Z := ZMod (Fintype.card B + 1)
  let F : Operations S (B → Z) := fun s v b =>
    if e : sym b = s then v (e ▸ slot b) (next b) - 1 else 0
  obtain ⟨v, _, hv⟩ := hD (B → Z) F
  apply no_cyclic_shift next (fun b => v b.val b)
  intro b
  have he := congrFun (hv _ _ _ (edge b)) b
  change v b.val b = F (sym b) (v ∘ args b) b at he
  simpa [F, next, Function.comp_def] using (eq_add_of_sub_eq (by
    simpa [F, Function.comp_def] using he.symm : v (args b (slot b)) (next b) - 1 = v b.val b))

private theorem solve_diagram {S : Signature} {M : Type} [Nonempty M] (F : Operations S M)
    {V : Type} [Finite V] (D : Diagram S V) (hall : Everywhere D) : ∃ v, Solution D F v := by
  classical
  suffices aux : ∀ n (W : Type) [Fintype W], Fintype.card W = n →
      ∀ E : Diagram S W, Everywhere E → ∃ v, Solution E F v by
    let := Fintype.ofFinite V
    exact aux _ V rfl D hall
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W inst hcard E hE
    let Force (x y : W) := ∀ (A : Type) [Finite A] [Nonempty A] (G : Operations S A),
      ∃ v, Solution E G v ∧ v x = v y
    by_cases merge : ∃ x y, x ≠ y ∧ Force x y
    · obtain ⟨x, y, hxy, force⟩ := merge
      let U := {w : W // w ≠ x}
      let q (w : W) : U := if h : w ≠ x then ⟨w, h⟩ else ⟨y, hxy.symm⟩
      let E' : Diagram S U := {
        link := fun a b => ∃ i j, E.link i j ∧ q i = a ∧ q j = b
        edge := fun a s b => ∃ i j, E.edge i s j ∧ q i = a ∧ q ∘ j = b }
      have hsmall : Fintype.card U < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (by simp : ¬ x ≠ x)
      have hE' : Everywhere E' := by
        intro A _ _ G
        obtain ⟨v, hv, h⟩ := force A G
        have hq (i : W) : v (q i).val = v i := by
          by_cases hi : i = x
          · simpa [q, hi] using h.symm
          · simp [q, hi]
        refine ⟨fun u => v u.val, ?_, ?_⟩
        · rintro _ _ ⟨i, j, he, rfl, rfl⟩
          simpa only [hq] using hv.1 i j he
        · rintro _ s _ ⟨i, j, he, rfl, rfl⟩
          simpa [Function.comp_def, hq] using hv.2 i s j he
      obtain ⟨v, hv⟩ := ih _ hsmall U rfl E' hE'
      exact ⟨v ∘ q, fun i j h => hv.1 _ _ ⟨i, j, h, rfl, rfl⟩,
        fun i s j h => hv.2 _ s _ ⟨i, j, h, rfl, rfl⟩⟩
    have identify {x y : W} (h : Force x y) : x = y :=
      Classical.byContradiction fun hn => merge ⟨x, y, hn, h⟩
    have unique {x : W} {s t : S.Op} {a : S.Arg s → W} {b : S.Arg t → W}
        (ha : E.edge x s a) (hb : E.edge x t b) :
        (⟨s, a⟩ : Σ k, S.Arg k → W) = ⟨t, b⟩ := by
      have hs : s = t := by
        obtain ⟨v, hv⟩ := hE Bool (fun k _ => decide (s = k))
        have ht := (hv.2 _ _ _ ha).symm.trans (hv.2 _ _ _ hb)
        simpa using ht
      subst t
      apply congrArg (Sigma.mk s)
      funext i
      apply identify
      intro A _ _ G
      let lift : Operations S (A × A) := fun k u =>
        (G k (Prod.fst ∘ u), if hk : s = k then (u (hk ▸ i)).1 else Classical.arbitrary A)
      obtain ⟨v, hv⟩ := hE (A × A) lift
      refine ⟨Prod.fst ∘ v, ⟨fun u w h => congrArg Prod.fst (hv.1 u w h),
        fun u k j h => congrArg Prod.fst (hv.2 u k j h)⟩, ?_⟩
      simpa [lift, Function.comp_def] using
        congrArg Prod.snd ((hv.2 _ _ _ ha).symm.trans (hv.2 _ _ _ hb))
    let wf := edge_wellFounded E hE
    let step (x : W) (rec : ∀ y, (∃ s a, E.edge x s a ∧ ∃ i, a i = y) → M) :=
      if h : ∃ p : Σ s, S.Arg s → W, E.edge x p.1 p.2 then
        F h.choose.1 (fun i => rec (h.choose.2 i) ⟨_, _, h.choose_spec, i, rfl⟩)
      else Classical.arbitrary M
    refine ⟨wf.fix step, ?_, ?_⟩
    · intro x y h
      suffices x = y by rw [this]
      apply identify
      intro A _ _ G
      obtain ⟨v, hv⟩ := hE A G
      exact ⟨v, hv, hv.1 x y h⟩
    · intro x s a he
      have h : ∃ p : Σ s, S.Arg s → W, E.edge x p.1 p.2 := ⟨⟨s, a⟩, he⟩
      have e : h.choose = ⟨s, a⟩ := unique h.choose_spec he
      rw [wf.fix_eq step x]
      dsimp only [step]
      rw [dite_eq_left h]
      exact congrArg (fun p : Σ s, S.Arg s → W => F p.1 (wf.fix step ∘ p.2)) e

private structure SmallAlgebra (S : Signature) where
  A : Type
  [small : Finite A]
  [inh : Nonempty A]
  op : Operations S A

attribute [local instance] SmallAlgebra.small SmallAlgebra.inh

-- A condition on a finite tuple preserved by every map can be included in the diagram.
-- Take a product over the possible equality patterns on the tuple, not over all algebras.
private theorem transfer {S : Signature} {V M : Type} [Finite V] [Nonempty M]
    (D : Diagram S V) (F : Operations S M) (P : (A : Type) → (V → A) → Prop)
    (maps : ∀ {A : Type} (v : V → A) (g : A → M), P A v → P M (g ∘ v))
    (finiteSol : ∀ B : SmallAlgebra S, ∃ v, Solution D B.op v ∧ P B.A v) :
    ∃ v, Solution D F v ∧ P M v := by
  classical
  by_contra hn
  let T := {r : V → V → Prop // ∀ w : V → M, (∀ x y, r x y → w x = w y) → P M w}
  let augmented (r : T) : Diagram S V := {D with link := fun x y => D.link x y ∨ r.val x y}
  have obstruction (r : T) : ∃ B : SmallAlgebra S, ¬∃ v, Solution (augmented r) B.op v := by
    by_contra! h
    obtain ⟨v, hv, he⟩ := solve_diagram F (augmented r) (fun A _ _ op => h ⟨A, op⟩)
    exact hn ⟨v, ⟨fun x y hxy => hv x y (Or.inl hxy), he⟩,
      r.property v fun x y hxy => hv x y (Or.inr hxy)⟩
  choose B hB using obstruction
  let prod : SmallAlgebra S := {
    A := (r : T) → (B r).A
    op := fun s a r => (B r).op s fun i => a i r }
  obtain ⟨v, hv, hp⟩ := finiteSol prod
  let r : T := ⟨fun i j => v i = v j, by
    intro w hw
    let g (z : prod.A) := if h : ∃ i, v i = z then w h.choose else Classical.arbitrary M
    have factor : g ∘ v = w := by
      funext i
      have h : ∃ j, v j = v i := ⟨i, rfl⟩
      exact (dite_eq_left h).trans (hw _ _ h.choose_spec)
    simpa only [factor] using maps v g hp⟩
  apply hB r
  refine ⟨fun i => v i r, ?_, fun x s a he => congrFun (hv.2 x s a he) r⟩
  rintro x y (he | he)
  · exact congrFun (hv.1 x y he) r
  · exact congrFun he r

private structure Row (L : Language.{0, 0}) (X : Type) where
  arity : ℕ
  rel : L.Relations arity
  tuple : Fin arity → X

private def rowMap {L : Language.{0, 0}} {X Y : Type} (f : X → Y) (r : Row L X) : Row L Y :=
  ⟨r.arity, r.rel, f ∘ r.tuple⟩

private def trueRow {L : Language.{0, 0}} {M : Type} [L.Structure M] (r : Row L M) : Prop :=
  Structure.RelMap r.rel r.tuple

private inductive Prefix (L : Language.{0, 0}) : Type → Type 1
  | matrix {X : Type} (I : Type) (small : Finite I) (row : I → Row L X) : Prefix L X
  | bind {X : Type} (existential : Bool) (rest : Prefix L (Option X)) : Prefix L X

private def extVal {X A : Type} (v : X → A) (x : A) : Option X → A
  | none => x
  | some i => v i

private def quant {A : Type} (b : Bool) (P : A → Prop) : Prop :=
  if b then ∃ a, P a else ∀ a, P a

private def run {L : Language.{0, 0}} {A : Type} [L.Structure A] :
    {X : Type} → Prefix L X → (X → A) → Prop
  | _, .matrix _ _ r, v => ∀ i, trueRow (rowMap v (r i))
  | _, .bind b p, v => quant b fun x => run p (extVal v x)

private def rename {L : Language.{0, 0}} : {X Y : Type} → Prefix L X → (X → Y) → Prefix L Y
  | _, _, .matrix I h r, f => .matrix I h (fun i => rowMap f (r i))
  | _, _, .bind b p, f => .bind b (rename p (Option.map f))

private theorem run_rename {L : Language.{0, 0}} {A X Y : Type} [L.Structure A]
    (p : Prefix L X) (f : X → Y) (v : Y → A) : run (rename p f) v ↔ run p (v ∘ f) := by
  induction p generalizing Y with
  | matrix => rfl
  | bind b p ih =>
    change quant b _ ↔ quant b _
    have e (x : A) : extVal v x ∘ Option.map f = extVal (v ∘ f) x := by funext i; cases i <;> rfl
    cases b <;> simp [quant, ih, e]

private def prepend {L : Language.{0, 0}} {I : Type} (hi : Finite I) :
    {X : Type} → (I → Row L X) → Prefix L X → Prefix L X
  | _, r, .matrix J hj s =>
    .matrix (I ⊕ J) (by
      let := @Fintype.ofFinite I hi
      let := @Fintype.ofFinite J hj
      exact Finite.of_fintype _) (Sum.elim r s)
  | _, r, .bind b q => .bind b (prepend hi (fun i => rowMap some (r i)) q)

private theorem quant_const {A : Type} [Nonempty A] (b : Bool) (P : A → Prop) (Q : Prop) :
    quant b (fun x => Q ∧ P x) ↔ Q ∧ quant b P := by
  cases b <;> simp [quant, forall_and, exists_and_left]

private theorem run_prepend {L : Language.{0, 0}} {A X I : Type} [L.Structure A] [Nonempty A]
    (q : Prefix L X) (hi : Finite I) (r : I → Row L X) (v : X → A) :
    run (prepend hi r q) v ↔ (∀ i, trueRow (rowMap v (r i))) ∧ run q v := by
  induction q with
  | matrix => exact Sum.forall
  | bind b q ih =>
    change quant b _ ↔ _ ∧ quant b _
    refine Iff.trans ?_ (quant_const b (fun x => run q (extVal v x))
      (∀ i, trueRow (rowMap v (r i))))
    have eqp (x : A) : run (prepend hi (fun i => rowMap some (r i)) q) (extVal v x) ↔
        (∀ i, trueRow (rowMap v (r i))) ∧ run q (extVal v x) := ih _ _
    cases b <;> simp only [quant, Bool.false_eq_true, ↓reduceIte, eqp]

private def conjoin {L : Language.{0, 0}} : {X : Type} → Prefix L X → Prefix L X → Prefix L X
  | _, .matrix _ hi r, q => prepend hi r q
  | _, .bind b p, q => .bind b (conjoin p (rename q some))

private theorem run_conjoin {L : Language.{0, 0}} {A X : Type} [L.Structure A] [Nonempty A]
    (p q : Prefix L X) (v : X → A) : run (conjoin p q) v ↔ run p v ∧ run q v := by
  induction p with
  | matrix => exact run_prepend ..
  | bind b p ih =>
    change quant b _ ↔ quant b _ ∧ _
    have h (x : A) := (ih (rename q some) (extVal v x)).trans
      (and_congr_right fun _ => run_rename q some (extVal v x))
    have e (x : A) : run (conjoin p (rename q some)) (extVal v x) ↔
        run q v ∧ run p (extVal v x) := h x |>.trans and_comm
    cases b <;> simp only [quant, Bool.false_eq_true, ↓reduceIte, e, forall_and, exists_and_left,
      forall_const, and_comm]

private def varOf {L : Language.{0, 0}} [L.IsRelational] {n : ℕ} : L.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inr i) => i
  | .var (.inl a) => nomatch a
  | .func f _ => isEmptyElim f

private theorem var_realize {L : Language.{0, 0}} [L.IsRelational] {A : Type} [L.Structure A]
    {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (v : Fin n → A) :
    t.realize (Sum.elim Empty.elim v) = v (varOf t) := by
  cases t with
  | var a => cases a with | inl a => exact a.elim | inr i => rfl
  | func f => exact isEmptyElim f

private def unSnoc {n : ℕ} : Fin (n + 1) → Option (Fin n) := Fin.lastCases none some

private theorem ext_unSnoc {n : ℕ} {A : Type} (v : Fin n → A) (x : A) :
    extVal v x ∘ unSnoc = Fin.snoc v x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [unSnoc, extVal]

private theorem present {L : Language.{0, 0}} [L.IsRelational] {n : ℕ}
    {p : L.BoundedFormula Empty n} (hp : IsPositiveHorn p) :
    ∃ g : Prefix L (Fin n), ∀ (A : Type) [L.Structure A] [Nonempty A] (v : Fin n → A),
      run g v ↔ p.Realize Empty.elim v := by
  induction hp with
  | rel R ts =>
    refine ⟨.matrix Unit inferInstance (fun _ => ⟨_, R, fun i => varOf (ts i)⟩), ?_⟩
    intro A _ _ v
    change (∀ _ : Unit, Structure.RelMap R (fun i => v (varOf (ts i)))) ↔
      Structure.RelMap R (fun i => (ts i).realize (Sum.elim Empty.elim v))
    simp [var_realize]
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨g, hg⟩ := ih₁
    obtain ⟨h, hh⟩ := ih₂
    exact ⟨conjoin g h, fun A _ _ v => (run_conjoin g h v).trans (by
      rw [hg, hh, BoundedFormula.realize_inf])⟩
  | all _ ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨.bind false (rename g unSnoc), ?_⟩
    intro A _ _ v
    simp [run, quant, run_rename, ext_unSnoc, hg, BoundedFormula.realize_all]
  | ex _ ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨.bind true (rename g unSnoc), ?_⟩
    intro A _ _ v
    simp [run, quant, run_rename, ext_unSnoc, hg, BoundedFormula.realize_ex]

private def bindSig (X : Type) (s : Signature) : Signature :=
  ⟨Option s.Op, fun | none => X | some i => s.Arg i⟩

private def sig {L : Language.{0, 0}} : {X : Type} → Prefix L X → Signature
  | _, .matrix .. => ⟨Empty, Empty.elim⟩
  | X, .bind _ p => bindSig X (sig p)

private def leaves {L : Language.{0, 0}} : {X : Type} → Prefix L X → Type
  | _, .matrix I _ _ => I
  | _, .bind _ p => leaves p

private instance movesFinite {L : Language.{0, 0}} {X : Type} (p : Prefix L X) :
    Finite (sig p).Op := by
  induction p with
  | matrix => exact inferInstanceAs (Finite Empty)
  | bind _ p ih => exact inferInstanceAs (Finite (Option (sig p).Op))

private instance leavesFinite {L : Language.{0, 0}} {X : Type} (p : Prefix L X) :
    Finite (leaves p) := by
  induction p with | matrix _ h _ => exact h | bind _ _ ih => exact ih

private def owner {L : Language.{0, 0}} : {X : Type} → (p : Prefix L X) → (sig p).Op → Bool
  | _, .matrix .. => Empty.elim
  | _, .bind b p => fun | none => b | some i => owner p i

private def inputs {L : Language.{0, 0}} {A : Type} : {X : Type} → (p : Prefix L X) →
    (X → A) → ((sig p).Op → A) → (i : (sig p).Op) → (sig p).Arg i → A
  | _, .matrix .., _, _ => fun i => (show Empty from i).elim
  | _, .bind _ p, v, w => fun
    | none => v
    | some i => inputs p (extVal v (w none)) (w ∘ some) i

private def fact {L : Language.{0, 0}} {A : Type} : {X : Type} → (p : Prefix L X) →
    (X → A) → ((sig p).Op → A) → leaves p → Row L A
  | _, .matrix _ _ r, v, _ => fun i => rowMap v (r i)
  | _, .bind _ p, v, w => fact p (extVal v (w none)) (w ∘ some)

private theorem comp_ext {A B X : Type} (g : A → B) (v : X → A) (x : A) :
    g ∘ extVal v x = extVal (g ∘ v) (g x) := by funext i; cases i <;> rfl

private theorem map_inputs {L : Language.{0, 0}} {A B X : Type} (p : Prefix L X) (g : A → B)
    (v : X → A) (w : (sig p).Op → A) (i : (sig p).Op) :
    g ∘ inputs p v w i = inputs p (g ∘ v) (g ∘ w) i := by
  induction p with
  | matrix => exact (show Empty from i).elim
  | bind b p ih =>
    cases i with
    | none => rfl
    | some j =>
      change g ∘ inputs p (extVal v (w none)) (w ∘ some) j =
        inputs p (extVal (g ∘ v) (g (w none))) (g ∘ (w ∘ some)) j
      rw [← comp_ext g v (w none)]
      exact ih _ _ j

private theorem map_fact {L : Language.{0, 0}} {A B X : Type} (p : Prefix L X) (g : A → B)
    (v : X → A) (w : (sig p).Op → A) (i : leaves p) :
    rowMap g (fact p v w i) = fact p (g ∘ v) (g ∘ w) i := by
  induction p with
  | matrix => rfl
  | bind b p ih =>
    change rowMap g (fact p (extVal v (w none)) (w ∘ some) i) =
      fact p (extVal (g ∘ v) (g (w none))) (g ∘ (w ∘ some)) i
    rw [← comp_ext g v (w none)]
    exact ih _ _ i

private def Valid {L : Language.{0, 0}} {A X : Type} (p : Prefix L X) (d : Bool)
    (F : Operations (sig p) A) (v : X → A) (w : (sig p).Op → A) :=
  ∀ i, owner p i = d → w i = F i (inputs p v w i)

private def MatrixTrue {L : Language.{0, 0}} {A X : Type} [L.Structure A] (p : Prefix L X)
    (v : X → A) (w : (sig p).Op → A) := ∀ i, trueRow (fact p v w i)

private theorem valid_bind {L : Language.{0, 0}} {A X : Type} (b d : Bool)
    (p : Prefix L (Option X)) (F : Operations (sig (.bind b p)) A) (v : X → A)
    (w : (sig (.bind b p)).Op → A) : Valid (.bind b p) d F v w ↔
    (b = d → w none = F none v) ∧
    Valid p d (fun i => F (some i)) (extVal v (w none)) (w ∘ some) := by
  constructor
  · exact fun h => ⟨h none, fun i => h (some i)⟩
  · rintro ⟨h, ht⟩ (_ | i)
    · exact h
    · exact ht i

private def favor (d : Bool) (P : Prop) : Prop := if d then P else ¬P

private theorem favor_quant {A : Type} (d b : Bool) (P : A → Prop) :
    favor d (quant b P) ↔ if b = d then ∃ x, favor d (P x) else ∀ x, favor d (P x) := by
  classical
  cases d <;> cases b <;> simp [quant, favor]

private theorem other_quant {A : Type} (d b : Bool) (P : A → Prop) :
    favor (!d) (quant b P) ↔ if b = d then ∀ x, favor (!d) (P x) else ∃ x, favor (!d) (P x) := by
  classical
  cases d <;> cases b <;> simp [quant, favor]

-- Choosing witnesses uniformly in the free assignment makes the quantifier dependencies explicit.
private theorem strategy {L : Language.{0, 0}} {A X : Type} [L.Structure A] [Nonempty A]
    (p : Prefix L X) (d : Bool) (D : (X → A) → Prop) (win : ∀ v, D v → favor d (run p v)) :
    ∃ F : Operations (sig p) A, ∀ v, D v → ∀ w, Valid p d F v w → favor d (MatrixTrue p v w) := by
  classical
  induction p with
  | matrix => exact ⟨fun i => (show Empty from i).elim, fun v hv _ _ => win v hv⟩
  | bind b p ih =>
    have h v hv := (favor_quant d b _).mp (win v hv)
    by_cases e : b = d
    · have pick v : ∃ x : A, D v → favor d (run p (extVal v x)) := by
        by_cases hv : D v
        · obtain ⟨x, hx⟩ := (ite_eq_left e).mp (h v hv)
          exact ⟨x, fun _ => hx⟩
        · exact ⟨Classical.arbitrary A, fun hd => (hv hd).elim⟩
      choose f hf using pick
      let D' z := ∃ v, D v ∧ z = extVal v (f v)
      obtain ⟨G, hG⟩ := ih D' (by rintro _ ⟨v, hv, rfl⟩; exact hf v hv)
      let F : Operations (sig (.bind b p)) A := fun | none => f | some i => G i
      refine ⟨F, fun v hv w hw => ?_⟩
      obtain ⟨h0, hrest⟩ := (valid_bind b d p F v w).mp hw
      exact hG _ ⟨v, hv, by exact congrArg (extVal v) (h0 e)⟩ _ hrest
    · let D' z := ∃ v x, D v ∧ z = extVal v x
      obtain ⟨G, hG⟩ := ih D' (by
        rintro _ ⟨v, x, hv, rfl⟩
        exact (ite_eq_right e).mp (h v hv) x)
      let F : Operations (sig (.bind b p)) A := fun
        | none => fun _ => Classical.arbitrary A
        | some i => G i
      refine ⟨F, fun v hv w hw => ?_⟩
      exact hG _ ⟨v, w none, hv, rfl⟩ _ ((valid_bind b d p F v w).mp hw).2

private theorem play_against {L : Language.{0, 0}} {A X : Type} [L.Structure A]
    (p : Prefix L X) (d : Bool) (F : Operations (sig p) A) (v : X → A)
    (win : favor (!d) (run p v)) : ∃ w, Valid p d F v w ∧ favor (!d) (MatrixTrue p v w) := by
  classical
  induction p with
  | matrix => exact ⟨Empty.elim, fun i => (show Empty from i).elim, win⟩
  | bind b p ih =>
    have h := (other_quant d b _).mp win
    have pick : ∃ x, (b = d → x = F none v) ∧ favor (!d) (run p (extVal v x)) := by
      by_cases e : b = d
      · exact ⟨_, fun _ => rfl, (ite_eq_left e).mp h (F none v)⟩
      · obtain ⟨x, hx⟩ := (ite_eq_right e).mp h
        exact ⟨x, fun hb => (e hb).elim, hx⟩
    obtain ⟨x, hx, hw⟩ := pick
    obtain ⟨w, hvalid, hmat⟩ := ih (fun i => F (some i)) (extVal v x) hw
    exact ⟨extVal w x, (valid_bind b d p F v _).mpr ⟨hx, hvalid⟩, hmat⟩

private abbrev Closed (L : Language.{0, 0}) := Prefix L (Fin 0)

private theorem closed_map_inputs {L : Language.{0, 0}} {A B : Type} (p : Closed L)
    (f : A → B) (w : (sig p).Op → A) (i : (sig p).Op) :
    f ∘ inputs p Fin.elim0 w i = inputs p Fin.elim0 (f ∘ w) i := by
  rw [map_inputs, Subsingleton.elim (f ∘ Fin.elim0 : Fin 0 → B) Fin.elim0]

private theorem closed_map_fact {L : Language.{0, 0}} {A B : Type} (p : Closed L)
    (f : A → B) (w : (sig p).Op → A) (i : leaves p) :
    rowMap f (fact p Fin.elim0 w i) = fact p Fin.elim0 (f ∘ w) i := by
  rw [map_fact, Subsingleton.elim (f ∘ Fin.elim0 : Fin 0 → B) Fin.elim0]

private def joint {L : Language.{0, 0}} (p q : Closed L) : Signature :=
  ⟨(sig p).Op ⊕ (sig q).Op, Sum.elim (sig p).Arg (sig q).Arg⟩

private abbrev Positions {L : Language.{0, 0}} (p q : Closed L) :=
  (sig q).Op ⊕ (leaves q × (sig p).Op)

private abbrev pos {L : Language.{0, 0}} {p q : Closed L} (j : leaves q) (i : (sig p).Op) :
    Positions p q := .inr (j, i)

private abbrev neg {L : Language.{0, 0}} {p q : Closed L} (j : (sig q).Op) : Positions p q :=
  .inl j

-- One positive play per negative atom supplies its witness for membership in the relation.
private def playsDiagram {L : Language.{0, 0}} (p q : Closed L) :
    Diagram (joint p q) (Positions p q) where
  link _ _ := False
  edge x := fun
    | .inl i, a => ∃ j, owner p i = true ∧ x = pos j i ∧ a = inputs p Fin.elim0 (pos j) i
    | .inr k, a => owner q k = false ∧ x = neg k ∧ a = inputs q Fin.elim0 neg k

private theorem plays_solution {L : Language.{0, 0}} {A : Type} (p q : Closed L)
    (F : Operations (joint p q) A) (v : Positions p q → A) :
    Solution (playsDiagram p q) F v ↔
    (∀ j, Valid p true (fun i => F (.inl i)) Fin.elim0 (v ∘ pos j)) ∧
      Valid q false (fun i => F (.inr i)) Fin.elim0 (v ∘ neg) := by
  constructor
  · intro h
    constructor
    · intro j i hi
      exact (h.2 _ (.inl i) _ ⟨j, hi, rfl, rfl⟩).trans
        (congrArg (F (.inl i)) (closed_map_inputs p v (pos j) i))
    · intro k hk
      exact (h.2 _ (.inr k) _ ⟨hk, rfl, rfl⟩).trans
        (congrArg (F (.inr k)) (closed_map_inputs q v neg k))
  · rintro ⟨hl, hr⟩
    refine ⟨fun _ _ h => h.elim, ?_⟩
    rintro x (i | k) a h
    · obtain ⟨j, hi, rfl, rfl⟩ := h
      exact (hl j i hi).trans (congrArg (F (.inl i)) (closed_map_inputs p v (pos j) i).symm)
    · obtain ⟨hk, rfl, rfl⟩ := h
      exact (hr k hk).trans (congrArg (F (.inr k)) (closed_map_inputs q v neg k).symm)

private def Matches {L : Language.{0, 0}} (p q : Closed L) (A : Type) (v : Positions p q → A) :=
  ∀ j, ∃ i, fact p Fin.elim0 (v ∘ pos j) i = fact q Fin.elim0 (v ∘ neg) j

private theorem matches_map {L : Language.{0, 0}} {A M : Type} (p q : Closed L)
    (v : Positions p q → A) (f : A → M) (h : Matches p q A v) : Matches p q M (f ∘ v) := by
  intro j
  obtain ⟨i, hi⟩ := h j
  exact ⟨i, (closed_map_fact p f _ i).symm.trans ((congrArg (rowMap f) hi).trans
    (closed_map_fact q f _ j))⟩

private theorem closed_strategy {L : Language.{0, 0}} {A : Type} [L.Structure A] [Nonempty A]
    (p : Closed L) (d : Bool) (h : favor d (run p (Fin.elim0 : Fin 0 → A))) :
    ∃ F : Operations (sig p) A, ∀ w, Valid p d F Fin.elim0 w →
      favor d (MatrixTrue p Fin.elim0 w) := by
  obtain ⟨F, hf⟩ := strategy p d (fun v => v = Fin.elim0) (by rintro _ rfl; exact h)
  exact ⟨F, hf _ rfl⟩

private theorem finite_plays {L : Language.{0, 0}} [L.IsRelational] (p q : Closed L)
    (entails : ∀ (A : Type) [Finite A] [Nonempty A] [L.Structure A],
      run p (Fin.elim0 : Fin 0 → A) → run q (Fin.elim0 : Fin 0 → A))
    (B : SmallAlgebra (joint p q)) :
    ∃ v, Solution (playsDiagram p q) B.op v ∧ Matches p q B.A v := by
  let left : Operations (sig p) B.A := fun i => B.op (.inl i)
  let right : Operations (sig q) B.A := fun i => B.op (.inr i)
  let : L.Structure B.A := {
    funMap := fun f => isEmptyElim f
    RelMap := fun R t => ∃ w, Valid p true left Fin.elim0 w ∧
      ∃ i, fact p Fin.elim0 w i = ⟨_, R, t⟩ }
  have hp : run p (Fin.elim0 : Fin 0 → B.A) := by
    by_contra hn
    obtain ⟨w, hw, hfail⟩ := play_against p true left Fin.elim0 hn
    apply hfail
    exact fun i => ⟨w, hw, i, rfl⟩
  obtain ⟨w, hw, hrows⟩ := play_against q false right Fin.elim0 (entails B.A hp)
  have perRow (j : leaves q) : ∃ z, Valid p true left Fin.elim0 z ∧
      ∃ i, fact p Fin.elim0 z i = fact q Fin.elim0 w j := hrows j
  choose z hz hmatch using perRow
  let v : Positions p q → B.A := Sum.elim w (fun ji => z ji.1 ji.2)
  exact ⟨v, (plays_solution p q B.op v).mpr ⟨hz, hw⟩, hmatch⟩

private theorem present_closed {L : Language.{0, 0}} [L.IsRelational] {φ : L.Sentence}
    (hφ : IsPositiveHorn φ) : ∃ g : Closed L, ∀ (A : Type) [L.Structure A] [Nonempty A],
    run g (Fin.elim0 : Fin 0 → A) ↔ A ⊨ φ := by
  obtain ⟨g, hg⟩ := present hφ
  refine ⟨g, fun A _ _ => ?_⟩
  rw [hg]
  unfold Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (Fin.elim0 : Fin 0 → A) default,
    Subsingleton.elim (Empty.elim : Empty → A) default]

/--
Resolved true: entailment and finite entailment coincide for equality-free positive Horn sentences,
so every satisfiable sentence `φ ∧ ¬ψ` with `φ, ψ` equality-free positive Horn has a finite model.
Source: Open Problem Garden, Finite entailment of Positive Horn logic (node 37863; B. Martin, posted
by L. Segoufin),
http://www.openproblemgarden.org/op/finite_satisfiability_of_positive_horn_logic_entailment;
resolution: S. Bova and F. Mogavero, Herbrand property, finite quasi-Herbrand models, and a
Chandra-Merlin theorem for quantified conjunctive queries, 32nd Annual ACM/IEEE Symposium on Logic
in Computer Science (LICS 2017), doi:10.1109/LICS.2017.8005073; author copy
https://www.fabiomogavero.com/publications/carticles/2017/bm(lics17).pdf, Section V.A: 'We now prove
that (i) general and finite entailment in PH coincide'; Theorem 9 (PH Entailment) and its proof: for
PH sentences φ₁, φ₂, φ₁ ⊭ φ₂ implies φ₁ ⊭_fin φ₂; Section I: whether entailment and finite
entailment in QCQ coincide 'was left open in [13]' (Chen, Madelaine and Martin, Quantified
constraints and containment problems, the paper cited on the Open Problem Garden page), and footnote
1: PH is the fragment [13] calls positive Horn. The Open Problem Garden page carries the comment
'Solved in LICS 2017' naming this paper, https://doi.org/10.1109/LICS.2017.8005073.
-/
public theorem positiveHornFiniteModelProperty_holds : positiveHornFiniteModelProperty := by
  classical
  rintro L _ φ ψ hφ hψ ⟨M, instM, hM, hpos, hneg⟩
  obtain ⟨p, hp⟩ := present_closed hφ
  obtain ⟨q, hq⟩ := present_closed hψ
  obtain ⟨f, hf⟩ := closed_strategy p true ((hp M).mpr hpos)
  obtain ⟨g, hg⟩ := closed_strategy q false (fun h => hneg ((hq M).mp h))
  let F : Operations (joint p q) M := fun | .inl i => f i | .inr i => g i
  by_contra hn
  have entails (A : Type) [Finite A] [Nonempty A] [inst : L.Structure A]
      (ha : run p (Fin.elim0 : Fin 0 → A)) : run q (Fin.elim0 : Fin 0 → A) := by
    by_contra h
    exact hn ⟨A, inst, ‹Finite A›, ‹Nonempty A›, (hp A).mp ha, fun hψ => h ((hq A).mpr hψ)⟩
  let : Finite (Positions p q) := by
    let := Fintype.ofFinite (leaves q)
    let := Fintype.ofFinite (sig p).Op
    let := Fintype.ofFinite (sig q).Op
    exact Finite.of_fintype ((sig q).Op ⊕ (leaves q × (sig p).Op))
  obtain ⟨v, sol, hm⟩ := transfer (playsDiagram p q) F (Matches p q)
    (matches_map p q) (finite_plays p q entails)
  obtain ⟨left, right⟩ := (plays_solution p q F v).mp sol
  apply hg _ right
  intro j
  obtain ⟨i, hi⟩ := hm j
  rw [← hi]
  exact hf _ (left j) i

end MathlibExt.ModelTheory.PositiveHornFiniteEntailmentOpenGardenProblem37863Wanted
