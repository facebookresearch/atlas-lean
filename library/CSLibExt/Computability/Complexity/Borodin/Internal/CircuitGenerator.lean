/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Borodin.Internal.CircuitEvaluator
public import CSLibExt.Computability.Complexity.Borodin.Internal.ConfigurationWords
public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Numbers
public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.UnarySimulation

/-!
# Generating the reachability circuits of a space-bounded machine

Two stack programs for the circuits of `ReachabilityCircuit` over the configuration words of
`ConfigurationWords`: one writes the number of gates from `1^n`, and one writes the description of
gate `j` from `(1^n, j)`. The number of columns of a configuration word is measured by a unary
ruler, which is built from the output of a machine that computes the space bound.
-/

set_option autoImplicit false

namespace Cslib.Complexity.CircuitGenerator

open _root_.Turing MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Classes Cslib.Turing.MultiTapeTM.StackProgram
open Cslib.Complexity.CircuitEvaluator Cslib.Complexity.ConfigurationWords
open Cslib.Complexity.ReachabilityCircuit

/-! ### Stacks and registers -/

/-- The names of the stacks of the programs that generate the circuits, for words of configurations
with `m` tracks and a machine with `k₁` work tapes that computes the space bound. -/
public inductive GenK (k₁ m : ℕ) where
  /-- The ruler: one mark for each column. -/
  | r
  /-- The marks of the ruler already used. -/
  | r'
  /-- The input length in binary. -/
  | nb
  /-- The number of the gate. -/
  | j
  /-- The tree field of the number, which names a node of a tree of disjunctions. -/
  | t
  /-- The level field of the number. -/
  | lv
  /-- The position of the input head. -/
  | pos
  /-- A scratch stack. -/
  | x1
  /-- A second scratch stack. -/
  | x2
  /-- The output of the machine for the space bound. -/
  | cap
  /-- The tracks of the source (`false`) and of the target (`true`). -/
  | trk (side : Bool) (i : Fin m)
  /-- The work tapes of the machine for the space bound. -/
  | w1 (key : SimKey k₁)
  deriving DecidableEq, Fintype

/-- The control part of the register of the programs that generate the circuits, for headers of `h₀`
letters and an automaton with the states `D` that reads columns. -/
@[ext]
public structure GenCtl (h₀ : ℕ) (D : Type) where
  /-- Whether the input head of the machine for the space bound is on the left boundary. -/
  left : Bool
  /-- The residue of the input head in a group of six letters. -/
  e : Fin 6
  /-- Whether the input has the right form, once this is known. -/
  good : Option Bool
  /-- The result of a comparison. -/
  fl : Bool
  /-- The letters of the headers of the source (`false`) and of the target (`true`). -/
  hdr : Bool → Fin h₀ → Bool
  /-- The state of the automaton that reads columns. -/
  d : D

/-- The control part of the register of the programs that generate the circuits has finitely many
values if the automaton that reads columns has finitely many states. -/
public instance GenCtl.finite {h₀ : ℕ} {D : Type} [Finite D] : Finite (GenCtl h₀ D) :=
  Finite.of_injective (fun c : GenCtl h₀ D => (c.left, c.e, c.good, c.fl, c.hdr, c.d))
    fun c c' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact GenCtl.ext h1 h2 h3 h4 h5 h6

/-- The register of the programs that generate the circuits: the part that holds the machine for the
space bound, with `k₁` work tapes and the states `Q₁`, and the control part. -/
public abbrev GenReg (k₁ : ℕ) (Q₁ : Type) (h₀ : ℕ) (D : Type) := SimReg k₁ Q₁ × GenCtl h₀ D

/- The contents of the stacks between two programs. -/
private structure GenS (m : ℕ) where
  /- see `GenK.r` -/
  r : List Bool := []
  /- see `GenK.nb` -/
  nb : List Bool := []
  /- see `GenK.j` -/
  j : List Bool := []
  /- see `GenK.t` -/
  t : List Bool := []
  /- see `GenK.lv` -/
  lv : List Bool := []
  /- see `GenK.pos` -/
  pos : List Bool := []
  /- see `GenK.x1` -/
  x1 : List Bool := []
  /- see `GenK.x2` -/
  x2 : List Bool := []
  /- see `GenK.trk` -/
  trk : Bool → Fin m → List Bool := fun _ _ => []

variable {k₁ m h₀ : ℕ} {Q₁ D : Type} {x : List Bool} {B : ℕ}

/- The contents of each stack. -/
private def GenS.stk (s : GenS m) : GenK k₁ m → List Bool
  | .r => s.r
  | .r' => []
  | .nb => s.nb
  | .j => s.j
  | .t => s.t
  | .lv => s.lv
  | .pos => s.pos
  | .x1 => s.x1
  | .x2 => s.x2
  | .cap => []
  | .trk b i => s.trk b i
  | .w1 _ => []

/- All stacks have length at most `B`. -/
private structure GenS.Fits (s : GenS m) (B : ℕ) : Prop where
  r : s.r.length ≤ B
  nb : s.nb.length ≤ B
  j : s.j.length ≤ B
  t : s.t.length ≤ B
  lv : s.lv.length ≤ B
  pos : s.pos.length ≤ B
  x1 : s.x1.length ≤ B
  x2 : s.x2.length ≤ B
  trk : ∀ b i, (s.trk b i).length ≤ B

/- The store with given control, contents, input head and no output. -/
private def gst (c : GenCtl h₀ D) (s : GenS m) (p : Fin (x.length + 2)) :
    Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x := ⟨(idle k₁ Q₁, c), s.stk, p, []⟩

private lemma gst_fits {c : GenCtl h₀ D} {s : GenS m} {p : Fin (x.length + 2)} :
    (gst c s p : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).Fits B ↔ s.Fits B := by
  constructor
  · intro h
    exact ⟨h .r, h .nb, h .j, h .t, h .lv, h .pos, h .x1, h .x2, fun b i => h (.trk b i)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ k
    cases k <;> first | assumption | exact h9 _ _ | simp [gst, GenS.stk]

section Set

variable (c : GenCtl h₀ D) (s : GenS m) (p : Fin (x.length + 2)) (l : List Bool)

local notation "S₀" => (gst c s p : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x)

@[simp] private lemma set_r : (S₀).set .r l = gst c { s with r := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [gst, GenS.stk]) rfl rfl
@[simp] private lemma set_nb : (S₀).set .nb l = gst c { s with nb := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [gst, GenS.stk]) rfl rfl
@[simp] private lemma set_j : (S₀).set .j l = gst c { s with j := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [gst, GenS.stk]) rfl rfl
@[simp] private lemma set_t : (S₀).set .t l = gst c { s with t := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [gst, GenS.stk]) rfl rfl
@[simp] private lemma set_lv : (S₀).set .lv l = gst c { s with lv := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [gst, GenS.stk]) rfl rfl
@[simp] private lemma set_pos' : (S₀).set .pos l = gst c { s with pos := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [gst, GenS.stk]) rfl rfl
@[simp] private lemma set_x1 : (S₀).set .x1 l = gst c { s with x1 := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [gst, GenS.stk]) rfl rfl
@[simp] private lemma set_x2 : (S₀).set .x2 l = gst c { s with x2 := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [gst, GenS.stk]) rfl rfl
@[simp] private lemma set_trk (b : Bool) (i : Fin m) : (S₀).set (.trk b i) l =
    gst c { s with trk := fun b' i' => if b' = b ∧ i' = i then l else s.trk b' i' } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [gst, GenS.stk]) rfl rfl
@[simp] private lemma gst_setPos (q : Fin (x.length + 2)) : (S₀).setPos q = gst c s q := rfl
@[simp] private lemma gst_pos : (S₀).pos = p := rfl
@[simp] private lemma gst_reg : (S₀).reg = (idle k₁ Q₁, c) := rfl
@[simp] private lemma gst_stk (k : GenK k₁ m) : (S₀).stk k = s.stk k := rfl
@[simp] private lemma gst_out : (S₀).out = [] := rfl

end Set

@[simp] private lemma stk_r (s : GenS m) : (s.stk : GenK k₁ m → List Bool) .r = s.r := rfl
@[simp] private lemma stk_r' (s : GenS m) : (s.stk : GenK k₁ m → List Bool) .r' = [] := rfl
@[simp] private lemma stk_nb (s : GenS m) : (s.stk : GenK k₁ m → List Bool) .nb = s.nb := rfl
@[simp] private lemma stk_j (s : GenS m) : (s.stk : GenK k₁ m → List Bool) .j = s.j := rfl
@[simp] private lemma stk_t (s : GenS m) : (s.stk : GenK k₁ m → List Bool) .t = s.t := rfl
@[simp] private lemma stk_lv (s : GenS m) : (s.stk : GenK k₁ m → List Bool) .lv = s.lv := rfl
@[simp] private lemma stk_pos (s : GenS m) : (s.stk : GenK k₁ m → List Bool) .pos = s.pos := rfl
@[simp] private lemma stk_x1 (s : GenS m) : (s.stk : GenK k₁ m → List Bool) .x1 = s.x1 := rfl
@[simp] private lemma stk_x2 (s : GenS m) : (s.stk : GenK k₁ m → List Bool) .x2 = s.x2 := rfl
@[simp] private lemma stk_trk (s : GenS m) (b : Bool) (i : Fin m) :
    (s.stk : GenK k₁ m → List Bool) (.trk b i) = s.trk b i := rfl

/-! ### The form of the input -/

/- Whether a word has the form `pword n J`, from residue `e` in a group of six letters on. -/
private def isP : Fin 6 → List Bool → Bool
  | _, [] => false
  | e, b :: l => if e = 5 then (if b then false else isP 0 l)
      else if b then isP (e + 1) l else decide (e = 0)

private lemma exists_of_isP {l : List Bool} : ∀ {e : Fin 6}, isP e l = true →
    ∃ n J, List.replicate e.val true ++ l = pword n J := by
  induction l with
  | nil => intro e h; simp [isP] at h
  | cons b l ih =>
    intro e h
    rw [isP] at h
    by_cases he : e = 5
    · subst he
      cases b with
      | true => simp at h
      | false =>
        obtain ⟨n, J, hJ⟩ := ih (e := 0) (by simpa using h)
        exact ⟨n + 1, J, by rw [pword_succ, ← hJ]; rfl⟩
    · rw [ite_eq_right he] at h
      cases b with
      | true =>
        obtain ⟨n, J, hJ⟩ := ih (e := e + 1) (by simpa using h)
        have hval : (e + 1 : Fin 6).val = e.val + 1 := by
          have := e.isLt
          have h5 : e.val ≠ 5 := fun h => he (Fin.ext h)
          rw [Fin.val_add_one_of_lt' (by omega)]
        refine ⟨n, J, ?_⟩
        rw [← hJ, hval, List.replicate_succ', List.append_assoc]
        rfl
      | false =>
        have h0 : e = 0 := by simpa using h
        subst h0
        exact ⟨0, l, rfl⟩

private lemma isP_pword (n : ℕ) (J : List Bool) : isP 0 (pword n J) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pword_succ]; exact ih

/- Reading the input to find out whether it has the form `pword n J`. -/
private def checkP : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  .loop (fun r _ _ => r.2.good.isNone) <| .act fun r i _ =>
    match i with
    | none => ⟨(r.1, { r.2 with good := some false }), fun _ => .keep, 0, none⟩
    | some b =>
      if r.2.e = 5 then
        if b then ⟨(r.1, { r.2 with good := some false }), fun _ => .keep, 0, none⟩
        else ⟨(r.1, { r.2 with e := 0 }), fun _ => .keep, 1, none⟩
      else if b then ⟨(r.1, { r.2 with e := r.2.e + 1 }), fun _ => .keep, 1, none⟩
      else ⟨(r.1, { r.2 with good := some (decide (r.2.e = 0)) }), fun _ => .keep, 0, none⟩

private lemma exec_checkP {c : GenCtl h₀ D} {s : GenS m} (hs : s.Fits B) (hc : c.good = none)
    (i : ℕ) :
    ∃ e' p', Exec x B (checkP : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)) (gst c s (posAt x i))
      (gst { c with e := e', good := some (isP c.e (x.drop i)) } s p') := by
  obtain ⟨l, hl⟩ : ∃ l, x.drop i = l := ⟨_, rfl⟩
  have hF : ∀ (c : GenCtl h₀ D) (p : Fin (x.length + 2)),
      (gst c s p : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).Fits B := fun _ _ => gst_fits.mpr hs
  have hend : ∀ (c' : GenCtl h₀ D) (p : Fin (x.length + 2)) (v : Bool), c'.good = some v →
      Exec x B (checkP : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)) (gst c' s p) (gst c' s p) :=
    fun c' p v h => .loopF (hF _ _) (by simp [Store.eval, h])
  induction l generalizing c i with
  | nil =>
    have hi : x[i]? = none := List.getElem?_eq_none (List.drop_eq_nil_iff.mp hl)
    refine ⟨c.e, posAt x i, .loopT (hF _ _) (by simp [Store.eval, hc])
      (T := gst { c with good := some false } s (posAt x i)) (exec_act (hF _ _) (hF _ _) ?_) ?_⟩
    · simp only [Store.eval, gst_pos, inputAt_posAt, hi]
      exact Store.ext rfl rfl (moveInputPos_zero _) rfl
    · rw [hl]
      exact hend _ _ false rfl
  | cons b l ih =>
    have hi : x[i]? = some b := by
      rw [← List.head?_drop, hl]
      rfl
    have hl' : x.drop (i + 1) = l := by rw [← List.tail_drop, hl]; rfl
    by_cases he : c.e = 5
    · cases b with
      | true =>
        refine ⟨c.e, posAt x i, .loopT (hF _ _) (by simp [Store.eval, hc])
          (T := gst { c with good := some false } s (posAt x i)) (exec_act (hF _ _) (hF _ _) ?_) ?_⟩
        · simp only [Store.eval, gst_pos, inputAt_posAt, hi, gst_reg, he, ↓reduceIte]
          exact Store.ext rfl rfl (moveInputPos_zero _) rfl
        · rw [hl, isP, ite_eq_left he, ite_eq_left rfl]
          exact hend _ _ false rfl
      | false =>
        obtain ⟨e', p', h⟩ := ih (c := { c with e := 0 }) hc (i + 1) hl'
        refine ⟨e', p', .loopT (hF _ _) (by simp [Store.eval, hc])
          (T := gst { c with e := 0 } s (posAt x (i + 1))) (exec_act (hF _ _) (hF _ _) ?_) ?_⟩
        · simp only [Store.eval, gst_pos, inputAt_posAt, hi, gst_reg, he, ↓reduceIte,
            Bool.false_eq_true]
          exact Store.ext rfl rfl (move_posAt i) rfl
        · rw [hl, isP, ite_eq_left he, ite_eq_right Bool.false_ne_true]
          rw [hl'] at h
          exact h
    · cases b with
      | true =>
        obtain ⟨e', p', h⟩ := ih (c := { c with e := c.e + 1 }) hc (i + 1) hl'
        refine ⟨e', p', .loopT (hF _ _) (by simp [Store.eval, hc])
          (T := gst { c with e := c.e + 1 } s (posAt x (i + 1)))
          (exec_act (hF _ _) (hF _ _) ?_) ?_⟩
        · simp only [Store.eval, gst_pos, inputAt_posAt, hi, gst_reg, he, ↓reduceIte]
          exact Store.ext rfl rfl (move_posAt i) rfl
        · rw [hl, isP, ite_eq_right he, ite_eq_left rfl]
          rw [hl'] at h
          exact h
      | false =>
        refine ⟨c.e, posAt x i, .loopT (hF _ _) (by simp [Store.eval, hc])
          (T := gst { c with good := some (decide (c.e = 0)) } s (posAt x i))
          (exec_act (hF _ _) (hF _ _) ?_) ?_⟩
        · simp only [Store.eval, gst_pos, inputAt_posAt, hi, gst_reg, he, ↓reduceIte,
            Bool.false_eq_true]
          exact Store.ext rfl rfl (moveInputPos_zero _) rfl
        · rw [hl, isP, ite_eq_right he, ite_eq_right Bool.false_ne_true]
          exact hend _ _ _ rfl

/-! ### The ruler -/

/- Access to the register of the machine for the space bound. -/
private def genLens : SimLens (GenReg k₁ Q₁ h₀ D) k₁ Q₁ :=
  ⟨fun r => r.1, fun r m => (m, r.2), fun _ _ => rfl, fun _ _ _ => rfl⟩

/- Access to the flag for the left boundary. -/
private def genFlag : FlagLens (GenReg k₁ Q₁ h₀ D) genLens :=
  ⟨fun r => r.2.left, fun r b => (r.1, { r.2 with left := b }), fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩

/- Writing `A s + C` marks on the ruler, where `tm` computes `s` from `1^n`. -/
private noncomputable def rulP (tm : MultiTapeTM k₁ Bool Q₁) (A C step : ℕ) :
    Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  unarySimP tm genFlag .w1 .cap step ;; unaryP .cap .r .x1 ;; mulP .r .x1 A ;;
    rangeP (fun _ => pushP .r fun _ _ _ => true) C

private lemma exec_rulP {tm : MultiTapeTM k₁ Bool Q₁} {A C step n v s₁ : ℕ} (hstep : 1 ≤ step)
    (hx : Grid x n step) (hs : tm.RunsInSpace (List.replicate n true) s₁) (hB : 2 * s₁ + 1 ≤ B)
    (hT : tm.Computes (List.replicate n true) (Computability.encodeNat v)) (hv : v ≤ B)
    (hB' : A * v + C ≤ B) (hB'' : (Computability.encodeNat v).length ≤ B) {c : GenCtl h₀ D}
    (hc : c.left = false) : Exec x B (rulP tm A C step : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D))
      (gst c {} 1) (gst c { r := List.replicate (A * v + C) true } 1) := by
  have hF : (gst c {} 1 : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).Fits B :=
    gst_fits.mpr ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ => by simp⟩
  have h1 := exec_unarySimP (tm := tm) (φ := (genFlag : FlagLens (GenReg k₁ Q₁ h₀ D) genLens))
    (w := (GenK.w1 : SimKey k₁ → GenK k₁ m)) (cap := .cap) (fun a b h => GenK.w1.inj h)
    (fun _ => by simp) hstep hx hF rfl (fun _ => rfl) rfl
    (by
      refine Prod.ext rfl ?_
      change { c with left := false } = c
      rw [← hc])
    hs hB hT hB''
  have h2 := exec_unaryP (c := (.cap : GenK k₁ m)) (r := .r) (t := .x1) (by simp) (by simp)
    (by simp) h1.fits.2 (by simp) (v := 0) (by simp) (by simpa using hv)
  have hval : ((gst c {} 1 : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).set .cap
      (Computability.encodeNat v).reverse).stk .cap = (Computability.encodeNat v).reverse := by simp
  rw [hval, List.reverse_reverse, natOf_encodeNat, Nat.zero_mul, Nat.zero_add] at h2
  have he : (((gst c {} 1 : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).set .cap
      (Computability.encodeNat v).reverse).set .r (List.replicate v true)).set .cap [] =
        gst c { r := List.replicate v true } 1 :=
    Store.ext rfl (funext fun k => by cases k <;> simp [GenS.stk]) rfl rfl
  rw [he] at h2
  have h3 := exec_mulP (a := (.r : GenK k₁ m)) (t := .x1) (by simp) A h2.fits.2 (n := v) rfl rfl
    (by omega)
  have h4 := exec_pushMany (r := (.r : GenK k₁ m)) h3.fits.2 C (by simp; omega)
  refine .seq h1 (.seq h2 (.seq h3 (h4.congr rfl ?_)))
  simp only [set_r, gst_stk, stk_r, List.replicate_append_replicate]
  rw [Nat.add_comm C]

/-! ### Reading the fields -/

/- The contents with the first `a` tracks of one side read from position `i₀` of the input. -/
private def GenS.load (s : GenS m) (x : List Bool) (side : Bool) (i₀ ℓ a : ℕ) : GenS m :=
  { s with
    trk := fun b i => if b = side ∧ i.val < a then field x (i₀ + i * ℓ) ℓ else s.trk b i }

/- The control part with the first `a` letters of the header of one side read from position `i₀`
of the input. -/
private def GenCtl.load (c : GenCtl h₀ D) (x : List Bool) (side : Bool) (i₀ a : ℕ) : GenCtl h₀ D :=
  { c with
    hdr := fun b i => if b = side ∧ i.val < a then x.getD (i₀ + i) false else c.hdr b i }

private lemma GenS.load_zero (s : GenS m) (side : Bool) (i₀ ℓ : ℕ) : s.load x side i₀ ℓ 0 = s := by
  cases s
  simp [GenS.load]

private lemma GenCtl.load_zero (c : GenCtl h₀ D) (side : Bool) (i₀ : ℕ) :
    c.load x side i₀ 0 = c := by
  cases c
  simp [GenCtl.load]

private lemma GenS.Fits.load {s : GenS m} (hs : s.Fits B) (side : Bool) (i₀ : ℕ) {ℓ : ℕ}
    (hℓ : ℓ ≤ B) (a : ℕ) : (s.load x side i₀ ℓ a).Fits B :=
  { hs with
    trk := fun b i => by
      simp only [GenS.load]
      split_ifs
      · simpa using hℓ
      · exact hs.trk b i }

/- Reading the tracks of one side. -/
private def tracksP (side : Bool) : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  rangeP (fun i => if h : i < m then readMany .r .r' .x1 ;; moveAll .x1 (.trk side ⟨i, h⟩)
    else skip) m

private lemma exec_tracksP (side : Bool) {c : GenCtl h₀ D} {s : GenS m} (hs : s.Fits B) {ℓ i₀ : ℕ}
    (hr : s.r = List.replicate ℓ true) (hx1 : s.x1 = []) (htrk : ∀ i, s.trk side i = []) :
    Exec x B (tracksP side : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)) (gst c s (posAt x i₀))
      (gst c (s.load x side i₀ ℓ m) (posAt x (i₀ + m * ℓ))) := by
  have hℓ : ℓ ≤ B := by have := hs.r; rwa [hr, List.length_replicate] at this
  have hF : ∀ (a : ℕ) (p : Fin (x.length + 2)), (gst c (s.load x side i₀ ℓ a) p :
        Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).Fits B :=
    fun a p => gst_fits.mpr (hs.load side i₀ hℓ a)
  have key := exec_rangeP (x := x) (B := B) (p := fun i => if h : i < m then
      (readMany .r .r' .x1 ;; moveAll .x1 (.trk side ⟨i, h⟩) :
        Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)) else skip)
    (fun a => gst c (s.load x side i₀ ℓ a) (posAt x (i₀ + a * ℓ))) m (hF 0 _) (fun a ha => by
      rw [dite_eq_left ha]
      have h1 := exec_readMany (a := (.r : GenK k₁ m)) (b := .r') (c := .x1) (by simp) (by simp)
        (by simp) (hF a (posAt x (i₀ + a * ℓ))) (n := ℓ) (i := i₀ + a * ℓ) hr rfl
        (by simpa [GenS.load, hx1] using hℓ) rfl
      have h2 := exec_moveAll (a := (.x1 : GenK k₁ m)) (b := .trk side ⟨a, ha⟩) (by simp) h1.fits.2
        (by simpa [GenS.load, hx1, htrk] using hℓ)
      refine .seq h1 (h2.congr rfl ?_)
      refine Store.ext rfl (funext fun k => ?_) ?_ rfl
      · cases k with
        | trk b i =>
          simp only [gst_stk, stk_trk, set_x1, gst_setPos, set_trk, stk_x1, GenS.load, hx1,
            List.append_nil, List.reverse_reverse]
          by_cases hb : b = side
          · subst hb
            by_cases hi : i = ⟨a, ha⟩
            · subst hi
              simp [htrk]
            · have hne : i.val ≠ a := fun h => hi (Fin.ext h)
              simp only [true_and, hi, and_false, ↓reduceIte]
              exact ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => rfl)
                fun _ => rfl
          · simp [hb]
        | x1 => simp [GenS.load, hx1]
        | _ => simp [GenS.load, GenS.stk]
      · simp only [gst_pos, set_x1, gst_setPos, set_trk]
        congr 1
        ring)
  refine key.congr ?_ rfl
  rw [GenS.load_zero, Nat.zero_mul, Nat.add_zero]

/- Reading the header of one side into the register. -/
private def hdrP (side : Bool) : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  rangeP (fun a => regP (fun r i _ => (r.1, { r.2 with
    hdr := fun b i' => if b = side ∧ i'.val = a then i.getD false else r.2.hdr b i' })) ;;
      moveP 1) h₀

private lemma exec_hdrP (side : Bool) {c : GenCtl h₀ D} {s : GenS m} (hs : s.Fits B) (i₀ : ℕ) :
    Exec x B (hdrP side : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)) (gst c s (posAt x i₀))
      (gst (c.load x side i₀ h₀) s (posAt x (i₀ + h₀))) := by
  have key := exec_rangeP (x := x) (B := B) (p := fun a => (regP (fun r i _ => (r.1, { r.2 with
      hdr := fun b i' => if b = side ∧ i'.val = a then i.getD false else r.2.hdr b i' })) ;;
        moveP 1 : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)))
    (fun a => gst (c.load x side i₀ a) s (posAt x (i₀ + a))) h₀ (gst_fits.mpr hs)
    (fun a ha => by
      have h1 := exec_regP (B := B) (f := fun (r : GenReg k₁ Q₁ h₀ D) i _ => (r.1, { r.2 with
          hdr := fun b i' => if b = side ∧ i'.val = a then i.getD false else r.2.hdr b i' }))
        (gst_fits.mpr hs : (gst (c.load x side i₀ a) s (posAt x (i₀ + a)) :
          Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).Fits B)
      have h2 := exec_moveP (d := 1) h1.fits.2
      refine .seq h1 (h2.congr rfl ?_)
      refine Store.ext ?_ rfl ?_ rfl
      · refine Prod.ext rfl ?_
        refine GenCtl.ext rfl rfl rfl rfl ?_ rfl
        funext b i
        change (if b = side ∧ i.val < a + 1 then x.getD (i₀ + i) false else c.hdr b i) =
          if b = side ∧ i.val = a then (inputAt x (posAt x (i₀ + a))).getD false else
            if b = side ∧ i.val < a then x.getD (i₀ + i) false else c.hdr b i
        rw [inputAt_posAt]
        by_cases hb : b = side
        · by_cases hi : i.val = a
          · simp [hb, hi]
          · have : i.val < a + 1 ↔ i.val < a := by omega
            simp [hb, hi, this]
        · simp [hb]
      · exact (move_posAt _).symm)
  refine key.congr ?_ rfl
  rw [GenCtl.load_zero, Nat.add_zero]

/- Reading the tree field, which has `h₀ + 1 + m ℓ` letters. -/
private def treeP : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  rangeP (fun _ => readP .t) (h₀ + 1) ;; rangeP (fun _ => readMany .r .r' .t) m

private lemma exec_treeP {c : GenCtl h₀ D} {s : GenS m} (hs : s.Fits B) {ℓ i₀ : ℕ}
    (hr : s.r = List.replicate ℓ true) (ht : s.t = []) (hB : h₀ + 1 + m * ℓ ≤ B) :
    Exec x B (treeP : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)) (gst c s (posAt x i₀))
      (gst c { s with t := (field x i₀ (h₀ + 1 + m * ℓ)).reverse }
        (posAt x (i₀ + (h₀ + 1 + m * ℓ)))) := by
  have h1 := exec_readConst (x := x) (B := B) (σ := GenReg k₁ Q₁ h₀ D) (h₀ + 1)
    (c := (.t : GenK k₁ m)) (gst_fits.mpr hs : (gst c s (posAt x i₀) :
      Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).Fits B) (i := i₀)
    (by simp [ht]; omega) rfl
  have hF : ∀ a ≤ m, (gst c { s with t := (field x i₀ (h₀ + 1 + a * ℓ)).reverse }
      (posAt x (i₀ + (h₀ + 1 + a * ℓ))) : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).Fits B := by
    intro a ha
    refine gst_fits.mpr { hs with t := ?_ }
    have := Nat.mul_le_mul_right ℓ ha
    simp
    omega
  have h2 := exec_rangeP (x := x) (B := B)
    (p := fun _ => (readMany .r .r' .t : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)))
    (fun a => gst c { s with t := (field x i₀ (h₀ + 1 + a * ℓ)).reverse }
      (posAt x (i₀ + (h₀ + 1 + a * ℓ)))) m (hF 0 (by omega)) (fun a ha => by
      have h := exec_readMany (a := (.r : GenK k₁ m)) (b := .r') (c := .t) (by simp) (by simp)
        (by simp) (hF a (by omega)) (n := ℓ) (i := i₀ + (h₀ + 1 + a * ℓ)) hr rfl
        (by
          have := Nat.mul_le_mul_right ℓ (by omega : a + 1 ≤ m)
          rw [Nat.add_mul] at this
          simp
          omega) rfl
      refine h.congr rfl ?_
      simp only [gst_stk, stk_t, set_t, gst_setPos]
      have h3 : h₀ + 1 + (a + 1) * ℓ = h₀ + 1 + a * ℓ + ℓ := by ring
      rw [h3, field_add, List.reverse_append, Nat.add_assoc i₀])
  refine .seq h1 (h2.congr ?_ rfl)
  simp only [gst_stk, stk_t, ht, set_t, gst_setPos, Nat.zero_mul, Nat.add_zero, List.append_nil]

/-! ### Writing references -/

/- Two programs that only write, one after the other. -/
private lemma seqW {K σ : Type} {p q : Prog K σ} {S : Store K σ x} {a b : List Bool}
    (h : Exec x B p S (S.write a)) (h' : Exec x B q (S.write a) ((S.write a).write b)) :
    Exec x B (p ;; q) S (S.write (a ++ b)) :=
  .seq h (h'.congr rfl (Store.write_write _ _ _).symm)

/- The program only writes the word `w`, whatever has been written before. -/
private def Writes {K σ : Type} (B : ℕ) (p : Prog K σ) (S : Store K σ x) (w : List Bool) : Prop :=
  ∀ a, Exec x B p (S.write a) ((S.write a).write w)

private lemma Writes.seq {K σ : Type} {p q : Prog K σ} {S : Store K σ x} {w w' : List Bool}
    (h : Writes B p S w) (h' : Writes B q S w') : Writes B (p ;; q) S (w ++ w') := fun a =>
  .seq (h a) ((h' (a ++ w)).congr (Store.write_write _ _ _)
    (by simp only [Store.write_write, List.append_assoc]))

private lemma Writes.exec {K σ : Type} {p : Prog K σ} {S : Store K σ x} {w : List Bool}
    (h : Writes B p S w) : Exec x B p S (S.write w) := (h []).congr (by simp) (by simp)

/- A family of programs that only write. -/
private lemma exec_rangeP_write {K σ : Type} {p : ℕ → Prog K σ} (w : ℕ → List Bool) (n : ℕ)
    {S : Store K σ x} (hS : S.Fits B)
    (h : ∀ i < n, ∀ o, Exec x B (p i) (S.write o) ((S.write o).write (w i))) :
    Exec x B (rangeP p n) S (S.write ((List.range n).map w).flatten) := by
  have key := exec_rangeP (x := x) (B := B) (p := p)
    (fun a => S.write ((List.range a).map w).flatten) n hS (fun a ha => by
      refine (h a ha _).congr rfl ?_
      rw [Store.write_write, List.range_succ, List.map_append, List.flatten_append]
      simp)
  exact key.congr (by simp) rfl

private lemma pairs_flatten (L : List (List Bool)) : pairs L.flatten = (L.map pairs).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private lemma pairs_replicate (n : ℕ) :
    pairs (List.replicate n true) = (List.replicate n [true, true]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, pairs_cons, ih, List.replicate_succ]; rfl

private lemma flatten_map_singleton (l : List Bool) : (l.map fun c => [c]).flatten = l := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

private lemma flatten_range_const (n : ℕ) (w : List Bool) :
    ((List.range n).map fun _ => w).flatten = (List.replicate n w).flatten := by
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp

/- Writing a word once for each letter of a field of `h₀ + m ℓ` letters. -/
private def widthP (w : List Bool) : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  rangeP (fun _ => emitW w) h₀ ;; rangeP (fun _ => emitMarks .r .r' w) m

private lemma exec_widthP (w : List Bool) {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x}
    (hS : S.Fits B) {ℓ : ℕ} (hr : S.stk .r = List.replicate ℓ true) (hr' : S.stk .r' = []) :
    Exec x B (widthP w) S (S.write (List.replicate (h₀ + m * ℓ) w).flatten) := by
  have h1 := exec_rangeP_write (x := x) (B := B) (p := fun _ => (emitW w :
    Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D))) (fun _ => w) h₀ hS (fun _ _ _ => exec_emitW w hS)
  have h2 := exec_rangeP_write (x := x) (B := B) (p := fun _ => (emitMarks .r .r' w :
    Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D))) (fun _ => (List.replicate ℓ w).flatten) m
    (S := S.write ((List.range h₀).map fun _ => w).flatten) hS (fun _ _ o => exec_emitMarks
      (S := (S.write ((List.range h₀).map fun _ => w).flatten).write o) (by simp) w hS hr hr')
  refine (seqW h1 h2).congr rfl ?_
  rw [flatten_range_const, flatten_range_const]
  congr 1
  have : ∀ a, (List.replicate (h₀ + a * ℓ) w).flatten = (List.replicate h₀ w).flatten ++
      (List.replicate a (List.replicate ℓ w).flatten).flatten := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show h₀ + (a + 1) * ℓ = h₀ + a * ℓ + ℓ by ring, ← List.replicate_append_replicate,
        List.flatten_append, ih, List.replicate_succ', List.flatten_append]
      simp
  exact this m

/- Writing the letters of one side, each one after `true`. -/
private def sideP (b : Bool) : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  rangeP (fun a => emitP (fun _ _ _ => true) ;;
    emitP (fun r _ _ => if h : a < h₀ then r.2.hdr b ⟨a, h⟩ else false)) h₀ ;;
  rangeP (fun i => if h : i < m then emitKeep (.trk b ⟨i, h⟩) .x1 else skip) m

/- The letters of one side. -/
private def sideOf (S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x) (b : Bool) : List Bool :=
  List.ofFn (S.reg.2.hdr b) ++ (List.ofFn fun i => S.stk (.trk b i)).flatten

private lemma map_range_eq_ofFn {α : Type} {n : ℕ} (f : ℕ → α) (g : Fin n → α)
    (h : ∀ i : Fin n, f i = g i) : (List.range n).map f = List.ofFn g :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    simpa using h ⟨i, by simpa using h2⟩

private lemma exec_sideP (b : Bool) {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (hS : S.Fits B)
    (hx1 : S.stk .x1 = []) : Exec x B (sideP b) S (S.write (pairs (sideOf S b))) := by
  have h1 := exec_rangeP_write (x := x) (B := B) (p := fun a => (emitP (fun _ _ _ => true) ;;
      emitP (fun r _ _ => if h : a < h₀ then r.2.hdr b ⟨a, h⟩ else false) :
        Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)))
    (fun a => pairs [if h : a < h₀ then S.reg.2.hdr b ⟨a, h⟩ else false]) h₀ hS
    (fun a ha o => seqW (S := S.write o) (a := [true]) (exec_emitP (S := S.write o) hS)
      (exec_emitP (S := (S.write o).write [true]) hS))
  have h2 := exec_rangeP_write (x := x) (B := B) (p := fun i => (if h : i < m then
      emitKeep (.trk b ⟨i, h⟩) .x1 else skip : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)))
    (fun i => pairs (if h : i < m then S.stk (.trk b ⟨i, h⟩) else [])) m
    (S := S.write ((List.range h₀).map fun a =>
      pairs [if h : a < h₀ then S.reg.2.hdr b ⟨a, h⟩ else false]).flatten) hS
    (fun i hi o => by
      rw [dite_eq_left hi, dite_eq_left hi]
      exact exec_emitKeep (S := (S.write ((List.range h₀).map fun a =>
        pairs [if h : a < h₀ then S.reg.2.hdr b ⟨a, h⟩ else false]).flatten).write o) (by simp)
          hS hx1)
  refine (seqW h1 h2).congr rfl ?_
  congr 1
  rw [sideOf, pairs_append]
  congr 1
  · rw [map_range_eq_ofFn _ (fun i : Fin h₀ => pairs [S.reg.2.hdr b i]) (fun i => by simp)]
    have : List.ofFn (S.reg.2.hdr b) = (List.ofFn fun i : Fin h₀ => [S.reg.2.hdr b i]).flatten := by
      rw [show (fun i : Fin h₀ => [S.reg.2.hdr b i]) = (fun c => [c]) ∘ S.reg.2.hdr b from rfl,
        ← List.map_ofFn, flatten_map_singleton]
    rw [this, pairs_flatten, List.map_ofFn]
    rfl
  · rw [map_range_eq_ofFn _ (fun i : Fin m => pairs (S.stk (.trk b i))) (fun i => by simp),
      pairs_flatten, List.map_ofFn]
    rfl

/-! ### The gates of the higher levels -/

/- A store from which the gates of the higher levels are written: the ruler has `ℓ` marks, the
stack of the tree field holds the reversal of `t`, and the level field is `lv`. -/
private structure Ready (S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x) (B ℓ : ℕ) (t lv : List Bool) :
    Prop where
  fits : S.Fits B
  r : S.stk .r = List.replicate ℓ true
  r' : S.stk .r' = []
  x1 : S.stk .x1 = []
  t : S.stk .t = t.reverse
  lv : S.stk .lv = lv

/- Writing one reference of a conjunction, to a gate of the preceding level: the source is the
midpoint if `b` is true, and the target is the midpoint otherwise. -/
private def andRefP (b : Bool) : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  emitW [true, false] ;; widthP [true, true] ;;
    (if b then sideP true ;; emitRev (!·) .t .x1 else emitRev (!·) .t .x1 ;; sideP false) ;;
    emitKeep .lv .x1 ;; emitW [false]

/- Writing one reference of a disjunction, to a gate of the same tree. -/
private def orRefP (b : Bool) : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  emitW [true, b] ;; emitRev id .t .x1 ;; sideP true ;; sideP false ;; emitW [true, true] ;;
    emitKeep .lv .x1 ;; emitW [false]

variable {ℓ : ℕ} {t lv : List Bool}

private lemma Ready.writes_tree {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (h : Ready S B ℓ t lv)
    (f : Bool → Bool) : Writes B (emitRev f .t .x1) S (pairs (t.map f)) := by
  intro a
  have := exec_emitRev f (a := (.t : GenK k₁ m)) (b := .x1) (by simp) (S := S.write a) h.fits h.x1
  rwa [Store.write_stk, h.t, List.reverse_reverse] at this

private lemma Ready.writes_lv {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (h : Ready S B ℓ t lv) :
    Writes B (emitKeep .lv .x1) S (pairs lv) := by
  intro a
  have := exec_emitKeep (a := (.lv : GenK k₁ m)) (b := .x1) (by simp) (S := S.write a) h.fits h.x1
  rwa [Store.write_stk, h.lv] at this

private lemma Ready.writes_side {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (h : Ready S B ℓ t lv)
    (b : Bool) : Writes B (sideP b) S (pairs (sideOf S b)) :=
  fun a => exec_sideP b (S := S.write a) h.fits h.x1

private lemma Ready.writes_word {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (h : Ready S B ℓ t lv)
    (w : List Bool) : Writes B (emitW w) S w := fun a => exec_emitW w (S := S.write a) h.fits

private lemma writes_andRefP {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (h : Ready S B ℓ t lv)
    (b : Bool) : Writes B (andRefP b) S (delimit (word (rootBits (h₀ + m * ℓ))
      (if b then sideOf S true else t.map (!·)) (if b then t.map (!·) else sideOf S false)
        lv)) := by
  have h2 : Writes B (widthP [true, true]) S (List.replicate (h₀ + m * ℓ) [true, true]).flatten :=
    fun a => exec_widthP [true, true] (S := S.write a) h.fits h.r h.r'
  have h3 : Writes B (if b then sideP true ;; emitRev (!·) .t .x1
      else emitRev (!·) .t .x1 ;; sideP false : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D)) S
        (pairs (if b then sideOf S true else t.map (!·)) ++
          pairs (if b then t.map (!·) else sideOf S false)) := by
    cases b with
    | true => exact (h.writes_side true).seq (h.writes_tree _)
    | false => exact (h.writes_tree _).seq (h.writes_side false)
  have key := (h.writes_word [true, false]).seq (h2.seq (h3.seq (h.writes_lv.seq
    (h.writes_word [false]))))
  have he : delimit (word (rootBits (h₀ + m * ℓ)) (if b then sideOf S true else t.map (!·))
      (if b then t.map (!·) else sideOf S false) lv) = [true, false] ++
        ((List.replicate (h₀ + m * ℓ) [true, true]).flatten ++
          ((pairs (if b then sideOf S true else t.map (!·)) ++
            pairs (if b then t.map (!·) else sideOf S false)) ++ (pairs lv ++ [false]))) := by
    simp only [word, rootBits, delimit_eq, pairs_append, pairs_cons, pairs_replicate,
      List.append_assoc]
    rfl
  rw [he]
  exact key

private lemma writes_orRefP {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (h : Ready S B ℓ t lv)
    (b : Bool) : Writes B (orRefP b) S (delimit (word (b :: t) (sideOf S true)
      (sideOf S false) (true :: lv))) := by
  have key := (h.writes_word [true, b]).seq ((h.writes_tree id).seq ((h.writes_side true).seq
    ((h.writes_side false).seq ((h.writes_word [true, true]).seq (h.writes_lv.seq
      (h.writes_word [false]))))))
  have he : delimit (word (b :: t) (sideOf S true) (sideOf S false) (true :: lv)) =
      [true, b] ++ (pairs (t.map id) ++ (pairs (sideOf S true) ++ (pairs (sideOf S false) ++
        ([true, true] ++ (pairs lv ++ [false]))))) := by
    simp only [word, delimit_eq, pairs_append, pairs_cons, List.append_assoc, List.map_id]
    rfl
  rw [he]
  exact key

/- The code of a gate, letter by letter. -/
private lemma bitEncode_gate (a : ℕ) (l : List ℕ) : bitEncode ((a, l) : ℕ × List ℕ) =
    delimit (Computability.encodeNat a) ++
      (l.map fun r => delimit (Computability.encodeNat r)).flatten := by
  change _ ++ ((l.map Computability.encodeNat).map delimit).flatten = _
  rw [List.map_map]
  rfl

/- Writing the code of a constant gate. -/
private def constP (b : Bool) : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  emitW (bitEncode (acGateToPair (.const b : ACGate 0)))

private lemma exec_constP (b : Bool) {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (hS : S.Fits B)
    (n : ℕ) : Exec x B (constP b) S (S.write (bitEncode (acGateToPair (.const b : ACGate n)))) :=
  exec_emitW _ hS

/- Writing the code of a gate of a higher level. -/
private def higherP : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  copyP .t .x1 .x2 ;; popWhile .x2 true ;;
    .ite (fun _ _ t => (t .x2).isNone) (constP false)
      (.ite (fun _ _ t => decide (t .t = some true))
        (popP .t ;; emitW (delimit (Computability.encodeNat 4)) ;; orRefP true ;; orRefP false)
        (popP .t ;; emitW (delimit (Computability.encodeNat 3)) ;; andRefP false ;; andRefP true))

private lemma dropWhile_eq_nil_iff_all (l : List Bool) :
    l.dropWhile (· == true) = [] ↔ l.all id = true := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp_all

private lemma exec_higherP {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (n : ℕ)
    (ht : t.length = h₀ + m * ℓ + 1) (h : Ready S B ℓ t lv) (hx2 : S.stk .x2 = [])
    (hlv : lv ≠ []) (hlv' : Canon lv) :
    ∃ T, Exec x B higherP S T ∧ T.out = S.out ++ bitEncode (acGateToPair
      (treeGate n (h₀ + m * ℓ) t (sideOf S true) (sideOf S false) lv)) := by
  have hcanon : ∀ a b c : List Bool, Computability.encodeNat (natOf (word a b c lv)) =
      word a b c lv := fun a b c => (canon_append hlv' hlv).encodeNat_natOf
  have hcanon' : ∀ a b c : List Bool, Computability.encodeNat (natOf (word a b c (true :: lv))) =
      word a b c (true :: lv) := fun a b c =>
    (canon_append (canon_cons_iff.mpr ⟨hlv', fun h => absurd h hlv⟩) (by simp)).encodeNat_natOf
  have h1 := exec_copyP (a := (.t : GenK k₁ m)) (t := .x1) (b := .x2) (by simp) (by simp) (by simp)
    h.fits h.x1 (by rw [hx2]; simpa using h.fits .t)
  have h2 := exec_popWhile (.x2 : GenK k₁ m) true h1.fits.2
  set S₂ := (S.set .x2 (S.stk .t ++ S.stk .x2)).set .x2 (((S.set .x2 (S.stk .t ++
    S.stk .x2)).stk .x2).dropWhile (· == true)) with hS₂
  have hx2' : S₂.stk .x2 = t.reverse.dropWhile (· == true) := by simp [hS₂, h.t, hx2]
  have hiso : S₂.eval (fun _ _ t => (t (.x2 : GenK k₁ m)).isNone) = t.all id := by
    rw [Bool.eq_iff_iff]
    have h3 := dropWhile_eq_nil_iff_all t.reverse
    rw [List.all_reverse] at h3
    rw [← h3]
    simp [Store.eval, hx2']
  unfold treeGate
  by_cases hall : t.all id = true
  · rw [ite_eq_left hall]
    refine ⟨_, .seq h1 (.seq h2 (.iteT h2.fits.2 (hiso.trans hall)
      (exec_constP false h2.fits.2 n))), ?_⟩
    simp [hS₂]
  · rw [ite_eq_right hall]
    obtain ⟨s, c, rfl⟩ : ∃ s c, t = s ++ [c] := by
      rcases List.eq_nil_or_concat t with h0 | ⟨s, c, h0⟩
      · simp [h0] at ht
      · exact ⟨s, c, by rw [h0, List.concat_eq_append]⟩
    have hslen : s.length = h₀ + m * ℓ := by simpa using ht
    have htake : (s ++ [c]).take (h₀ + m * ℓ) = s := by rw [← hslen, List.take_left]
    have hget : (s ++ [c]).getD (h₀ + m * ℓ) false = c := by
      rw [← hslen]
      simp [List.getD]
    rw [htake, hget]
    have htop : S₂.stk .t = c :: s.reverse := by simp [hS₂, h.t]
    have h4 := exec_popP (a := (.t : GenK k₁ m)) h2.fits.2
    have hR : Ready (S₂.set .t (S₂.stk .t).tail) B ℓ s lv :=
      ⟨h4.fits.2, by simp [hS₂, h.r], by simp [hS₂, h.r'], by simp [hS₂, h.x1], by simp [htop],
        by simp [hS₂, h.lv]⟩
    have hside : ∀ b, sideOf (S₂.set .t (S₂.stk .t).tail) b = sideOf S b := by
      intro b
      simp [sideOf, hS₂]
    have hout : (S₂.set .t (S₂.stk .t).tail).out = S.out := rfl
    set S₃ := S₂.set .t (S₂.stk .t).tail with hS₃
    cases c with
    | true =>
      have h5 := ((hR.writes_word (delimit (Computability.encodeNat 4))).seq
        ((writes_orRefP hR true).seq (writes_orRefP hR false))).exec
      refine ⟨_, .seq h1 (.seq h2 (.iteF h2.fits.2 (hiso.trans (by simpa using hall))
        (.iteT h2.fits.2 (by simp [Store.eval, htop]) (.seq h4 h5)))), ?_⟩
      rw [ite_eq_right (by simp), Store.write_out, hout, hside, hside]
      simp only [acGateToPair, bitEncode_gate, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      have h8 := hcanon' (true :: s) (sideOf S true) (sideOf S false)
      have h9 := hcanon' (false :: s) (sideOf S true) (sideOf S false)
      simp only [word, List.append_assoc, List.cons_append] at h8 h9 ⊢
      rw [h8, h9]
    | false =>
      have h5 := ((hR.writes_word (delimit (Computability.encodeNat 3))).seq
        ((writes_andRefP hR false).seq (writes_andRefP hR true))).exec
      refine ⟨_, .seq h1 (.seq h2 (.iteF h2.fits.2 (hiso.trans (by simp))
        (.iteF h2.fits.2 (by simp [Store.eval, htop]) (.seq h4 h5)))), ?_⟩
      rw [ite_eq_left rfl, Store.write_out, hout, hside, hside]
      simp only [acGateToPair, bitEncode_gate, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
      have h8 := hcanon (rootBits (h₀ + m * ℓ)) (s.map (!·)) (sideOf S false)
      have h9 := hcanon (rootBits (h₀ + m * ℓ)) (sideOf S true) (s.map (!·))
      simp only [word, List.append_assoc] at h8 h9 ⊢
      rw [h8, h9]

/-! ### The gates below the first level -/

/- Writing the code of an input gate or of a constant, for a number that is short. -/
private def inputP : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  popWhile .j false ;; moveAll .j .x1 ;; copyP .x1 .j .x2 ;;
    ltP .x2 .nb (fun r b => (r.1, { r.2 with fl := b })) ;;
    .ite (fun r _ _ => r.2.fl)
      (emitW (delimit (Computability.encodeNat 0)) ;; emitKeep .x1 .x2 ;; emitW [false])
      (constP false)

private lemma exec_inputP {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (hS : S.Fits B) {n : ℕ}
    {J : List Bool} (hj : S.stk .j = J.reverse) (hnb : S.stk .nb = Computability.encodeNat n)
    (hx1 : S.stk .x1 = []) (hx2 : S.stk .x2 = []) (hfl : S.reg.2.fl = false) :
    ∃ T, Exec x B inputP S T ∧ T.out = S.out ++ bitEncode (acGateToPair
      (if h : natOf J < n then .var ⟨natOf J, h⟩ else .const false : ACGate n)) := by
  have hJB : (strip J).length ≤ B := by
    have h1 : (strip J).length ≤ J.length := by
      rw [strip, List.length_reverse]
      exact (List.dropWhile_sublist _).length_le.trans (by simp)
    have h2 := hS .j
    rw [hj, List.length_reverse] at h2
    omega
  have h1 := exec_popWhile (.j : GenK k₁ m) false hS
  have hj' : (S.stk .j).dropWhile (· == false) = (strip J).reverse := by
    rw [hj, strip, List.reverse_reverse]
  rw [hj'] at h1
  have h2 := exec_moveAll (a := (.j : GenK k₁ m)) (b := .x1) (by simp) h1.fits.2
    (by simpa [hx1] using hJB)
  have h3 := exec_copyP (a := (.x1 : GenK k₁ m)) (t := .j) (b := .x2) (by simp) (by simp) (by simp)
    h2.fits.2 (by simp) (by simpa [hx1, hx2] using hJB)
  set S₃ := (((S.set .j (strip J).reverse).set .x1 (((S.set .j (strip J).reverse).stk .j).reverse ++
    (S.set .j (strip J).reverse).stk .x1)).set .j []).set .x2
      ((((S.set .j (strip J).reverse).set .x1 (((S.set .j (strip J).reverse).stk .j).reverse ++
        (S.set .j (strip J).reverse).stk .x1)).set .j []).stk .x1 ++
          (((S.set .j (strip J).reverse).set .x1 (((S.set .j (strip J).reverse).stk .j).reverse ++
            (S.set .j (strip J).reverse).stk .x1)).set .j []).stk .x2) with hS₃
  have h3x1 : S₃.stk .x1 = strip J := by simp [hS₃, hx1]
  have h3x2 : S₃.stk .x2 = strip J := by simp [hS₃, hx1, hx2]
  have h3nb : S₃.stk .nb = Computability.encodeNat n := by simp [hS₃, hnb]
  have h3r : S₃.reg = S.reg := rfl
  have h3o : S₃.out = S.out := rfl
  obtain ⟨r', h4, h5⟩ := exec_ltP (a := (.x2 : GenK k₁ m)) (b := .nb) (B := B)
    (get := fun r : GenReg k₁ Q₁ h₀ D => r.2.fl)
    (put := fun r b => (r.1, { r.2 with fl := b })) (fun _ _ => rfl) h3.fits.2
  rw [h3x2, h3nb, h3r, hfl, strip_eq, natOf_encodeNat, natOf_encodeNat] at h5
  simp only [Bool.false_eq_true, and_false, or_false] at h5
  set S₄ := ((S₃.set .x2 []).set .nb []).setReg r' with hS₄
  have h4x1 : S₄.stk .x1 = strip J := by simp [hS₄, h3x1]
  have h4x2 : S₄.stk .x2 = [] := by simp [hS₄]
  by_cases hlt : natOf J < n
  · have hw : Writes B
        (emitW (delimit (Computability.encodeNat 0)) ;; emitKeep .x1 .x2 ;; emitW [false]) S₄
        (delimit (Computability.encodeNat 0) ++ (pairs (strip J) ++ [false])) := by
      have hW : ∀ w, Writes B (emitW w) S₄ w := fun w a =>
        exec_emitW _ (S := S₄.write a) h4.fits.2
      refine (hW _).seq (Writes.seq (fun a => ?_) (hW _))
      have := exec_emitKeep (a := (.x1 : GenK k₁ m)) (b := .x2) (by simp) (S := S₄.write a)
        h4.fits.2 h4x2
      rwa [Store.write_stk, h4x1] at this
    refine ⟨_, .seq h1 (.seq h2 (.seq h3 (.seq h4 (.iteT h4.fits.2 (h5.mpr hlt) hw.exec)))), ?_⟩
    rw [dite_eq_left hlt, Store.write_out]
    simp only [acGateToPair, bitEncode_gate, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [← strip_eq, delimit_eq (strip J)]
    rfl
  · refine ⟨_, .seq h1 (.seq h2 (.seq h3 (.seq h4 (.iteF h4.fits.2 ?_
      (exec_constP false h4.fits.2 n))))), ?_⟩
    · exact Bool.eq_false_iff.mpr fun h => hlt (h5.mp h)
    · rw [dite_eq_right hlt]
      rfl

/-! ### The gates of the first level -/

variable {k : ℕ}

/- The column of the letters on top of the tracks. -/
private noncomputable def topCol (t : GenK k₁ (numTracks k) → Option Bool) : Col k :=
  (fun τ => (t (.trk false (trackEquiv k τ))).getD false,
    fun τ => (t (.trk true (trackEquiv k τ))).getD false, (t .nb).getD false)

/- The columns on the stacks of a store. -/
private noncomputable def colsOf (S : Store (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ h₀ D) x) (ℓ : ℕ) :
    List (Col k) :=
  columns ℓ (fun τ => S.stk (.trk false (trackEquiv k τ)))
    (fun τ => S.stk (.trk true (trackEquiv k τ))) (S.stk .nb)

/- The operation on the stacks in a step of the automaton. -/
private def colOp {m : ℕ} : GenK k₁ m → StackOp
  | .trk _ _ => .pop
  | .nb => .pop
  | _ => .keep

/- Running an automaton on the columns. -/
private noncomputable def colP (δ : D → Col k → D) :
    Prog (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ h₀ D) :=
  forEach .r .r' <| .act fun r _ t => ⟨(r.1, { r.2 with d := δ r.2.d (topCol t) }), colOp, 0, none⟩

/- The store after `i` steps of the automaton. -/
private noncomputable def colSt (δ : D → Col k → D)
    (S : Store (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ h₀ D) x) (ℓ i : ℕ) :
    Store (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ h₀ D) x :=
  ⟨(S.reg.1, { S.reg.2 with d := ((colsOf S ℓ).take i).foldl δ S.reg.2.d }),
    fun q => match q with
      | .trk b a => (S.stk (.trk b a)).drop i
      | .nb => (S.stk .nb).drop i
      | q => S.stk q, S.pos, S.out⟩

private lemma exec_colP (δ : D → Col k → D)
    {S : Store (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ h₀ D) x} (hS : S.Fits B)
    (hr : S.stk .r = List.replicate ℓ true) (hr' : S.stk .r' = []) :
    Exec x B (colP δ) S (colSt δ S ℓ ℓ) := by
  have h0 : colSt δ S ℓ 0 = S := by
    refine Store.ext rfl (funext fun q => ?_) rfl rfl
    cases q <;> simp [colSt]
  have key := exec_forEach (x := x) (B := B) (p := (.act fun r _ t =>
      ⟨(r.1, { r.2 with d := δ r.2.d (topCol t) }), colOp, 0, none⟩ :
        Prog (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ h₀ D)))
    (a := (.r : GenK k₁ (numTracks k))) (b := .r') (by simp)
    (colSt δ S ℓ) ℓ (fun _ => hr) (fun _ => hr') (by rw [h0]; exact hS)
    (fun i hi R R' hR hR' hF => by
      have hF' : (((colSt δ S ℓ (i + 1)).set .r R).set .r' R').Fits B := by
        intro q
        have h1 := hF q
        cases q <;> simp_all [colSt] <;> omega
      refine exec_act hF hF' ?_
      have hcol : topCol (fun q => ((((colSt δ S ℓ i).set .r R).set .r' R').stk q).head?) =
          (colsOf S ℓ)[i]'(by simpa [colsOf, columns] using hi) := by
        simp [topCol, colsOf, columns, colSt, List.getD]
      refine Store.ext ?_ (funext fun q => ?_) (moveInputPos_zero _) (List.append_nil _)
      · refine Prod.ext rfl (GenCtl.ext rfl rfl rfl rfl rfl ?_)
        change δ (((colsOf S ℓ).take i).foldl δ S.reg.2.d) (topCol _) =
          ((colsOf S ℓ).take (i + 1)).foldl δ S.reg.2.d
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [colsOf, columns] using hi),
          List.foldl_append, hcol]
        rfl
      · cases q <;> simp [Act.run, Store.eval, colOp, colSt])
  exact key.congr h0.symm rfl

/- Writing the code of a gate of kind `a` with one reference: the number on the stack `pos`. -/
private def litP (a : ℕ) : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  emitW (delimit (Computability.encodeNat a)) ;; moveAll .pos .x1 ;; popWhile .x1 false ;;
    emitRev id .x1 .x2 ;; emitW [false]

private lemma exec_litP (a : ℕ) {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} (hS : S.Fits B)
    (hx1 : S.stk .x1 = []) (hx2 : S.stk .x2 = []) : ∃ T, Exec x B (litP a) S T ∧
      T.out = S.out ++ bitEncode ((a, [natOf (S.stk .pos)]) : ℕ × List ℕ) := by
  have h1 := exec_emitW (delimit (Computability.encodeNat a)) hS
  have h2 := exec_moveAll (a := (.pos : GenK k₁ m)) (b := .x1) (by simp) h1.fits.2
    (by simp only [Store.write_stk, hx1, List.length_nil, Nat.add_zero]; exact hS .pos)
  have h3 := exec_popWhile (.x1 : GenK k₁ m) false h2.fits.2
  have h4 := exec_emitRev id (a := (.x1 : GenK k₁ m)) (b := .x2) (by simp) h3.fits.2 (by simp [hx2])
  have h5 := exec_emitW [false] h4.fits.2
  refine ⟨_, .seq h1 (.seq h2 (.seq h3 (.seq h4 h5))), ?_⟩
  simp only [bitEncode_gate, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_id]
  rw [← strip_eq, delimit_eq (strip _)]
  simp [hx1, strip]

/- Writing the code of a gate of the first level, given its values for the two letters under the
input head as functions of the register. -/
private noncomputable def baseP (δ : D → Col k → D) (v₁ v₀ : GenCtl h₀ D → Bool) :
    Prog (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ h₀ D) :=
  copyP (.trk false (trackEquiv k none)) .x1 .pos ;; colP δ ;;
    .ite (fun r _ _ => v₁ r.2) (.ite (fun r _ _ => v₀ r.2) (constP true) (litP 4))
      (.ite (fun r _ _ => v₀ r.2) (litP 2) (constP false))

private lemma exec_baseP (δ : D → Col k → D) (v₁ v₀ : GenCtl h₀ D → Bool)
    {S : Store (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ h₀ D) x} (hS : S.Fits B) (n : ℕ)
    (hr : S.stk .r = List.replicate ℓ true) (hr' : S.stk .r' = []) (hpos : S.stk .pos = [])
    (hx1 : S.stk .x1 = []) (hx2 : S.stk .x2 = []) (hlen : (colsOf S ℓ).length = ℓ) :
    ∃ T, Exec x B (baseP δ v₁ v₀) S T ∧ T.out = S.out ++ bitEncode (acGateToPair
      (litGate (v₁ { S.reg.2 with d := (colsOf S ℓ).foldl δ S.reg.2.d })
        (v₀ { S.reg.2 with d := (colsOf S ℓ).foldl δ S.reg.2.d })
        (natOf (S.stk (.trk false (trackEquiv k none)))) : ACGate n)) := by
  have h1 := exec_copyP (a := (.trk false (trackEquiv k none) : GenK k₁ (numTracks k))) (t := .x1)
    (b := .pos) (by simp) (by simp) (by simp) hS hx1 (by rw [hpos]; simpa using hS _)
  rw [hpos, List.append_nil] at h1
  set P := S.stk (.trk false (trackEquiv k none)) with hP
  have h2 := exec_colP (ℓ := ℓ) δ h1.fits.2 (by simpa using hr) (by simpa using hr')
  have hcols : colsOf (S.set .pos P) ℓ = colsOf S ℓ := by simp [colsOf]
  set S₂ := colSt δ (S.set .pos P) ℓ ℓ with hS₂
  have hreg : S₂.reg.2 = { S.reg.2 with d := (colsOf S ℓ).foldl δ S.reg.2.d } := by
    refine GenCtl.ext rfl rfl rfl rfl rfl ?_
    change ((colsOf (S.set .pos P) ℓ).take ℓ).foldl δ S.reg.2.d = _
    rw [hcols, List.take_of_length_le hlen.le]
  have h2x1 : S₂.stk .x1 = [] := by simp [hS₂, colSt, hx1]
  have h2x2 : S₂.stk .x2 = [] := by simp [hS₂, colSt, hx2]
  have h2p : S₂.stk .pos = P := by simp [hS₂, colSt]
  have h2o : S₂.out = S.out := rfl
  have hF := h2.fits.2
  rw [← hreg]
  cases hv₁ : v₁ S₂.reg.2 <;> cases hv₀ : v₀ S₂.reg.2
  · exact ⟨_, .seq h1 (.seq h2 (.iteF hF hv₁ (.iteF hF hv₀ (exec_constP false hF n)))), rfl⟩
  · obtain ⟨T, h3, h4⟩ := exec_litP 2 hF h2x1 h2x2
    refine ⟨T, .seq h1 (.seq h2 (.iteF hF hv₁ (.iteT hF hv₀ h3))), ?_⟩
    rw [h4, h2p, h2o]
    rfl
  · obtain ⟨T, h3, h4⟩ := exec_litP 4 hF h2x1 h2x2
    refine ⟨T, .seq h1 (.seq h2 (.iteT hF hv₁ (.iteF hF hv₀ h3))), ?_⟩
    rw [h4, h2p, h2o]
    rfl
  · exact ⟨_, .seq h1 (.seq h2 (.iteT hF hv₁ (.iteT hF hv₀ (exec_constP true hF n)))), rfl⟩

/-! ### Fields of fields -/

private lemma getD_field {J : List Bool} {a l i : ℕ} (hi : i < l) :
    (field J a l).getD i false = J.getD (a + i) false := by
  rw [List.getD, List.getElem?_eq_getElem (by simpa using hi)]
  simp only [field, List.getElem_ofFn, Option.getD_some]

private lemma field_field {J : List Bool} {a l b l' : ℕ} (h : b + l' ≤ l) :
    field (field J a l) b l' = field J (a + b) l' := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l' := by simpa using h2
  have h3 : (field (field J a l) b l')[i] = (field J a l).getD (b + i) false := by
    simp only [field, List.getElem_ofFn]
  have h4 : (field J (a + b) l')[i] = J.getD (a + b + i) false := by
    simp only [field, List.getElem_ofFn]
  rw [h3, h4, getD_field (by omega), Nat.add_assoc]

private lemma field_mul (J : List Bool) (a ℓ m : ℕ) :
    field J a (m * ℓ) = (List.ofFn fun i : Fin m => field J (a + i * ℓ) ℓ).flatten := by
  rw [← map_range_eq_ofFn (fun i => field J (a + i * ℓ) ℓ) _ fun _ => rfl]
  induction m with
  | zero => simp [field_zero]
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, field_add, ih, List.range_succ, List.map_append,
      List.flatten_append]
    simp

private lemma sideOf_eq {S : Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x} {b : Bool} {J : List Bool}
    {a : ℕ} (hhdr : ∀ i : Fin h₀, S.reg.2.hdr b i = J.getD (a + i) false)
    (htrk : ∀ i : Fin m, S.stk (.trk b i) = field J (a + (h₀ + i * ℓ)) ℓ) :
    sideOf S b = field J a (h₀ + m * ℓ) := by
  rw [field_add, field_mul, sideOf]
  congr 1
  · exact congrArg List.ofFn (funext hhdr)
  · exact congrArg (fun f => (List.ofFn f).flatten) (funext fun i => by
      rw [htrk i, Nat.add_assoc])

/-! ### Writing a gate -/

section Select

variable {Q : Type} {ntm : MultiTapeNTM k Bool Q} (Λ : Layout Q ntm.q₀)

open Classical in
/- The value of a gate of the first level when the letter under the input head is `b`, as a
function of the headers and of the state of the automaton for the columns. -/
private noncomputable def valOf (acc : Option (Hdr Q × Hdr Q × Option Bool) → D → Prop) (b : Bool)
    (c : GenCtl Λ.h₀ D) : Bool :=
  decide (acc (some (Λ.dec (c.hdr false), Λ.dec (c.hdr true),
    if (∃ s o, Λ.dec (c.hdr false) = some (s, false, o)) ∧ acc none c.d then some b else none)) c.d)

/- Writing the code of the gate whose number is on the stacks. -/
private noncomputable def selectP (δ : D → Col k → D)
    (acc : Option (Hdr Q × Hdr Q × Option Bool) → D → Prop) :
    Prog (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ Λ.h₀ D) :=
  .ite (fun _ _ t => (t .lv).isNone) inputP
    (copyP .lv .x1 .x2 ;; popWhile .x2 true ;;
      .ite (fun _ _ t => (t .x2).isSome) (constP false)
        (popP .lv ;; .ite (fun _ _ t => (t .lv).isNone)
          (baseP δ (valOf Λ acc true) (valOf Λ acc false)) higherP))

private lemma litGate_self {n : ℕ} (b : Bool) (i : ℕ) : (litGate b b i : ACGate n) = .const b := by
  cases b <;> rfl

private lemma baseGate_eq {δ : D → Col k → D}
    {acc : Option (Hdr Q × Hdr Q × Option Bool) → D → Prop} {d₀ : D}
    (hacc : ∀ (p : Option (Hdr Q × Hdr Q × Option Bool)) (l : List (Col k)),
      acc p (l.foldl δ d₀) ↔ p.elim (numU l < numN l) fun p => StepOk ntm p.1 p.2.1 p.2.2 l)
    {n ℓ : ℕ} {nb u v : List Bool} {c : GenCtl Λ.h₀ D} (hu : Λ.hdr u = Λ.dec (c.hdr false))
    (hv : Λ.hdr v = Λ.dec (c.hdr true)) (hd : c.d = (Λ.cols k ℓ u v nb).foldl δ d₀) :
    baseGate ntm Λ n ℓ nb u v =
      litGate (valOf Λ acc true c) (valOf Λ acc false c) (natOf (Λ.trk (k := k) ℓ u none)) := by
  classical
  have h0 := hacc none (Λ.cols k ℓ u v nb)
  simp only [Option.elim_none] at h0
  have h1 : ∀ i, acc (some (Λ.dec (c.hdr false), Λ.dec (c.hdr true), i))
      ((Λ.cols k ℓ u v nb).foldl δ d₀) ↔ StepOk ntm (Λ.hdr u) (Λ.hdr v) i (Λ.cols k ℓ u v nb) := by
    intro i
    rw [hu, hv]
    exact hacc (some _) _
  unfold baseGate valOf
  rw [numU_cols, hd]
  rw [numU_cols] at h0
  by_cases hc : (∃ s o, Λ.hdr u = some (s, false, o)) ∧
      natOf (Λ.trk (k := k) ℓ u none) < numN (Λ.cols k ℓ u v nb)
  · have hc' : (∃ s o, Λ.dec (c.hdr false) = some (s, false, o)) ∧
        acc none ((Λ.cols k ℓ u v nb).foldl δ d₀) := by rw [← hu, h0]; exact hc
    rw [ite_eq_left hc]
    simp only [hc', and_self, ↓reduceIte, h1]
  · have hc' : ¬ ((∃ s o, Λ.dec (c.hdr false) = some (s, false, o)) ∧
        acc none ((Λ.cols k ℓ u v nb).foldl δ d₀)) := by rw [← hu, h0]; exact hc
    rw [ite_eq_right hc]
    simp only [hc', ↓reduceIte, h1]
    rw [litGate_self]

private lemma exec_selectP {δ : D → Col k → D}
    {acc : Option (Hdr Q × Hdr Q × Option Bool) → D → Prop} {d₀ : D}
    (hacc : ∀ (p : Option (Hdr Q × Hdr Q × Option Bool)) (l : List (Col k)),
      acc p (l.foldl δ d₀) ↔ p.elim (numU l < numN l) fun p => StepOk ntm p.1 p.2.1 p.2.2 l)
    {S : Store (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ Λ.h₀ D) x} (hS : S.Fits B) {n w : ℕ}
    {J : List Bool} (hw : w = Λ.h₀ + numTracks k * ℓ) (hr : S.stk .r = List.replicate ℓ true)
    (hr' : S.stk .r' = []) (hpos : S.stk .pos = []) (hx1 : S.stk .x1 = []) (hx2 : S.stk .x2 = [])
    (hnb : S.stk .nb = Computability.encodeNat n) (hj : S.stk .j = J.reverse)
    (ht : S.stk .t = (field J 0 (w + 1)).reverse) (hlv : S.stk .lv = (J.drop (3 * w + 1)).reverse)
    (hhdr : ∀ b i, S.reg.2.hdr b i = J.getD ((if b then w + 1 else 2 * w + 1) + i) false)
    (htrk : ∀ b (i : Fin (numTracks k)), S.stk (.trk b i) =
      field J ((if b then w + 1 else 2 * w + 1) + (Λ.h₀ + i * ℓ)) ℓ)
    (hfl : S.reg.2.fl = false) (hd : S.reg.2.d = d₀) :
    ∃ T, Exec x B (selectP Λ δ acc) S T ∧ T.out = S.out ++ bitEncode (acGateToPair
      (gateOf n w (baseGate ntm Λ n ℓ (Computability.encodeNat n)) J)) := by
  have hv : sideOf S true = field J (w + 1) w := by
    rw [hw]
    exact sideOf_eq (fun i => by rw [hhdr, hw]; rfl) (fun i => by rw [htrk, hw]; rfl)
  have hu : sideOf S false = field J (2 * w + 1) w := by
    rw [hw]
    exact sideOf_eq (fun i => by rw [hhdr, hw]; rfl) (fun i => by rw [htrk, hw]; rfl)
  unfold gateOf
  by_cases h0 : J.length ≤ 3 * w + 1
  · rw [ite_eq_left h0]
    obtain ⟨T, h1, h2⟩ := exec_inputP hS hj hnb hx1 hx2 hfl
    refine ⟨T, .iteT hS ?_ h1, h2⟩
    simp [Store.eval, hlv, List.drop_eq_nil_iff.mpr h0]
  · rw [ite_eq_right h0]
    set lv := J.drop (3 * w + 1) with hlvdef
    have hlvne : lv ≠ [] := by rw [hlvdef, ne_eq, List.drop_eq_nil_iff]; omega
    have hne : S.eval (fun _ _ t => (t (.lv : GenK k₁ (numTracks k))).isNone) = false := by
      rcases h1 : lv.reverse with _ | ⟨b, l⟩
      · exact absurd (List.reverse_eq_nil_iff.mp h1) hlvne
      · simp [Store.eval, hlv, h1]
    have h1 := exec_copyP (a := (.lv : GenK k₁ (numTracks k))) (t := .x1) (b := .x2) (by simp)
      (by simp) (by simp) hS hx1 (by rw [hx2]; simpa using hS .lv)
    rw [hx2, List.append_nil, hlv] at h1
    have h2 := exec_popWhile (.x2 : GenK k₁ (numTracks k)) true h1.fits.2
    have he : (S.set .x2 lv.reverse).set .x2
        (((S.set .x2 lv.reverse).stk .x2).dropWhile (· == true)) =
          S.set .x2 (lv.reverse.dropWhile (· == true)) := by
      refine Store.ext rfl (funext fun q => ?_) rfl rfl
      by_cases hq : q = .x2
      · subst hq; simp
      · simp [hq]
    rw [he] at h2
    by_cases hall : lv.all id = true
    · have hdw : lv.reverse.dropWhile (· == true) = [] := by
        rw [dropWhile_eq_nil_iff_all, List.all_reverse]
        exact hall
      have hSx : S.set .x2 [] = S := by
        refine Store.ext rfl (funext fun q => ?_) rfl rfl
        by_cases hq : q = .x2
        · subst hq; simp [hx2]
        · simp [hq]
      rw [hdw, hSx] at h2
      obtain ⟨i, hi⟩ : ∃ i, lv = List.replicate (i + 1) true := by
        have h3 := eq_replicate_of_all hall
        have h4 : lv.length ≠ 0 := fun h => hlvne (List.eq_nil_of_length_eq_zero h)
        exact ⟨lv.length - 1, by rw [show lv.length - 1 + 1 = lv.length by omega]; exact h3⟩
      have hlv' : S.stk .lv = List.replicate (i + 1) true := by
        rw [hlv, hi, List.reverse_replicate]
      have h3 := exec_popP (a := (.lv : GenK k₁ (numTracks k))) hS
      rw [hlv', List.replicate_succ, List.tail_cons] at h3
      have hx2s : S.eval (fun _ _ t => (t (.x2 : GenK k₁ (numTracks k))).isSome) = false := by
        simp [Store.eval, hx2]
      cases i with
      | zero =>
        have hlv1 : lv = [true] := hi
        rw [ite_eq_left hlv1]
        rw [List.replicate_zero] at h3
        have hcolsdef : colsOf (S.set .lv []) ℓ = Λ.cols k ℓ (field J (2 * w + 1) w)
            (field J (w + 1) w) (Computability.encodeNat n) := by
          have hfit : ∀ τ : Track k, Λ.h₀ + (trackEquiv k τ).val * ℓ + ℓ ≤ w := by
            intro τ
            have h4 := Nat.mul_le_mul_right ℓ (trackEquiv k τ).isLt
            rw [Nat.succ_mul] at h4
            omega
          unfold colsOf Layout.cols
          congr 1
          · funext τ
            simp only [Store.set_stk, reduceCtorEq, ↓reduceIte]
            rw [htrk]
            exact (field_field (hfit τ)).symm
          · funext τ
            simp only [Store.set_stk, reduceCtorEq, ↓reduceIte]
            rw [htrk]
            exact (field_field (hfit τ)).symm
        obtain ⟨T, h4, h5⟩ := exec_baseP (ℓ := ℓ) δ (valOf Λ acc true) (valOf Λ acc false)
          h3.fits.2 n (by simpa using hr) (by simpa using hr') (by simpa using hpos)
          (by simpa using hx1) (by simpa using hx2) (by simp [colsOf, columns])
        refine ⟨T, .iteF hS hne (.seq h1 (.seq h2 (.iteF hS hx2s
          (.seq h3 (.iteT h3.fits.2 ?_ h4))))), ?_⟩
        · simp [Store.eval]
        · rw [h5, hcolsdef]
          have h6 : ∀ a, ∀ i : Fin Λ.h₀, (field J a w).getD i false = J.getD (a + i) false :=
            fun a i => getD_field (by have := i.isLt; omega)
          have h7 := baseGate_eq Λ hacc (n := n) (ℓ := ℓ) (nb := Computability.encodeNat n)
            (u := field J (2 * w + 1) w) (v := field J (w + 1) w)
            (c := { (S.set .lv []).reg.2 with
              d := (Λ.cols k ℓ (field J (2 * w + 1) w) (field J (w + 1) w)
                (Computability.encodeNat n)).foldl δ (S.set .lv []).reg.2.d })
            (congrArg Λ.dec (funext fun i => by rw [h6]; exact (hhdr false i).symm))
            (congrArg Λ.dec (funext fun i => by rw [h6]; exact (hhdr true i).symm))
            (by rw [Store.set_reg, hd])
          rw [h7]
          have h8 : (S.set .lv []).stk (.trk false (trackEquiv k none)) =
              Λ.trk (k := k) ℓ (field J (2 * w + 1) w) none := by
            simp only [Store.set_stk, reduceCtorEq, ↓reduceIte]
            rw [htrk]
            refine (field_field ?_).symm
            have h4 := Nat.mul_le_mul_right ℓ (trackEquiv k none).isLt
            rw [Nat.succ_mul] at h4
            omega
          rw [h8]
          rfl
      | succ i =>
        have hlv1 : lv ≠ [true] := by rw [hi]; simp [List.replicate_succ]
        rw [ite_eq_right hlv1, ite_eq_left hall]
        have htail : lv.tail = List.replicate (i + 1) true := by rw [hi]; rfl
        have hR : Ready (S.set .lv (List.replicate (i + 1) true)) B ℓ (field J 0 (w + 1))
            (List.replicate (i + 1) true) :=
          ⟨h3.fits.2, by simpa using hr, by simpa using hr', by simpa using hx1, by simpa using ht,
            by simp⟩
        obtain ⟨T, h4, h5⟩ := exec_higherP n (by simp [hw]) hR (by simpa using hx2) (by simp)
          (by rw [Canon, List.replicate_succ']; simp)
        refine ⟨T, .iteF hS hne (.seq h1 (.seq h2 (.iteF hS hx2s
          (.seq h3 (.iteF h3.fits.2 ?_ h4))))), ?_⟩
        · simp [Store.eval, List.replicate_succ]
        · rw [h5, htail]
          have h6 : ∀ b, sideOf (S.set .lv (List.replicate (i + 1) true)) b = sideOf S b := by
            intro b
            simp [sideOf]
          rw [h6, h6, hv, hu, ← hw]
          rfl
    · have hlv1 : lv ≠ [true] := fun h => hall (by rw [h]; rfl)
      rw [ite_eq_right hlv1, ite_eq_right hall]
      have hdw : lv.reverse.dropWhile (· == true) ≠ [] := by
        rw [ne_eq, dropWhile_eq_nil_iff_all, List.all_reverse]
        exact hall
      refine ⟨_, .iteF hS hne (.seq h1 (.seq h2 (.iteT h2.fits.2 ?_
        (exec_constP false h2.fits.2 n)))), rfl⟩
      rcases h3 : lv.reverse.dropWhile (· == true) with _ | ⟨b, l⟩
      · exact absurd h3 hdw
      · simp [Store.eval]

end Select

/-! ### The generator -/

private lemma grid_pword (n : ℕ) (J : List Bool) : Grid (pword n J) n 6 where
  le := by rw [length_pword]; omega
  letter i hi := by
    rw [getElem?_pword_group n J (by omega)]
    simp
  stop := by
    have h := getElem?_pword_index n J 0
    rw [Nat.add_zero] at h
    rw [h]
    simp

private lemma getD_pword (n : ℕ) (J : List Bool) (a : ℕ) :
    (pword n J).getD (6 * n + 1 + a) false = J.getD a false := by
  have h := getElem?_pword_index n J (1 + a)
  rw [← Nat.add_assoc] at h
  rw [List.getD, h, Nat.add_comm 1 a, List.getElem?_cons_succ]
  rfl

private lemma field_pword (n : ℕ) (J : List Bool) (a l : ℕ) :
    field (pword n J) (6 * n + 1 + a) l = field J a l := by
  unfold field
  congr 1
  funext i
  rw [Nat.add_assoc, getD_pword]

private lemma drop_pword (n : ℕ) (J : List Bool) (a : ℕ) :
    (pword n J).drop (6 * n + 1 + a) = J.drop a := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_drop, List.getElem?_drop]
  have h := getElem?_pword_index n J (1 + a + i)
  rw [← Nat.add_assoc, ← Nat.add_assoc] at h
  rw [h, show 1 + a + i = a + i + 1 by ring, List.getElem?_cons_succ]

/-- The control part of the register of the programs that generate the circuits at their start: the
input head is not on the left boundary, the residue is `0`, it is not known whether the input has
the right form, the result of the last comparison and all letters of the headers are `false`, and
the automaton that reads columns is in the state `d₀`. -/
@[expose] public def ctl₀ (h₀ : ℕ) (d₀ : D) : GenCtl h₀ D :=
  ⟨false, 0, none, false, fun _ _ => false, d₀⟩

section Gen

variable {Q : Type} {ntm : MultiTapeNTM k Bool Q} (Λ : Layout Q ntm.q₀)

/-- **The program that writes the gates.** On the input `pword n J`, which encodes `(1^n, j)` if `J`
is the binary form of `j`, it writes the code of the gate whose number is written by `J` in the
circuit for reachability over the words of configurations with `A * v + C` columns in the layout
`Λ`, where `v` is the number that the machine `tm` computes from `1^n` (`exec_genP`); on an input of
another form it writes nothing (`exec_genP_bad`). The transition function `δ` and the accepting
states `acc` are those of a finite automaton that decides the steps of a machine on the columns of
two words. -/
public noncomputable def genP (tm : MultiTapeTM k₁ Bool Q₁) (A C : ℕ) (δ : D → Col k → D)
    (acc : Option (Hdr Q × Hdr Q × Option Bool) → D → Prop) :
    Prog (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ Λ.h₀ D) :=
  checkP ;; .ite (fun r _ _ => decide (r.2.good = some true))
    (rewindP ;; regP (fun r _ _ => (r.1, { r.2 with e := 0, good := none })) ;;
      rulP tm A C 6 ;; forInput 6 (incP .nb .x1) ;; behindP 6 ;; readRest .j ;; behindP 6 ;;
      treeP ;; hdrP true ;; tracksP true ;; hdrP false ;; tracksP false ;; readRest .lv ;;
      selectP Λ δ acc) skip

private lemma init_eq (c : GenCtl h₀ D) : (Store.init (idle k₁ Q₁, c) :
    Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x) = gst c {} (posAt x 0) :=
  Store.ext rfl (funext fun q => by cases q <;> rfl) (Fin.ext (by simp [Store.init, gst, posAt]))
    rfl

private lemma empty_fits : ({} : GenS m).Fits B :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun _ _ => by simp⟩

/-- On an input word that is not of the form `pword n J`, the program `genP` ends, from the initial
store with the control part `ctl₀` and no machine in the register, without having written anything.
This holds with every bound `B` for the length of the stacks. -/
public lemma exec_genP_bad {tm : MultiTapeTM k₁ Bool Q₁} {A C : ℕ} {δ : D → Col k → D}
    {acc : Option (Hdr Q × Hdr Q × Option Bool) → D → Prop} (d₀ : D)
    (hx : ∀ n J, x ≠ pword n J) : ∃ T, Exec x B (genP Λ tm A C δ acc)
      (Store.init (idle k₁ Q₁, ctl₀ Λ.h₀ d₀)) T ∧ T.out = [] := by
  rw [init_eq]
  obtain ⟨e', p', h⟩ := exec_checkP (k₁ := k₁) (Q₁ := Q₁) (x := x) (B := B) (c := ctl₀ Λ.h₀ d₀)
    (s := ({} : GenS (numTracks k))) empty_fits rfl 0
  have hbad : isP (ctl₀ Λ.h₀ d₀).e (x.drop 0) = false := by
    rw [Bool.eq_false_iff]
    intro h1
    obtain ⟨n, J, h2⟩ := exists_of_isP h1
    exact hx n J h2
  rw [hbad] at h
  exact ⟨_, .seq h (.iteF h.fits.2 (by simp [Store.eval]) (exec_skip h.fits.2)), rfl⟩

/-- **The gates are written correctly.** Let the automaton with the transition function `δ`, the
initial state `d₀` and the accepting states `acc` decide the steps of the nondeterministic machine
`ntm` on words of configurations, as in `recog_stepOk`. Let the machine `tm` compute the binary form
of `v` from `1^n` in space `s₁`, and let `w` be the length of the words of configurations with
`ℓ = A * v + C` columns in the layout `Λ`. Let the bound `B` for the length of the stacks be at
least `2 * s₁ + 1`, `v`, `ℓ`, the number of bits of `n` plus `1`, `w + 1` and the length of `J`. On
the input `pword n J` the program `genP` ends, from the initial store with the control part `ctl₀`
and no machine in the register, with the code of the gate `gateOf` whose number is written by `J` as
its output, for the circuit with `n` inputs over words of `w` bits whose first level is given by
`baseGate`. -/
public theorem exec_genP {tm : MultiTapeTM k₁ Bool Q₁} {A C : ℕ} {δ : D → Col k → D}
    {acc : Option (Hdr Q × Hdr Q × Option Bool) → D → Prop} {d₀ : D}
    (hacc : ∀ (p : Option (Hdr Q × Hdr Q × Option Bool)) (l : List (Col k)),
      acc p (l.foldl δ d₀) ↔ p.elim (numU l < numN l) fun p => StepOk ntm p.1 p.2.1 p.2.2 l)
    {n v s₁ w : ℕ} {J : List Bool} (hs : tm.RunsInSpace (List.replicate n true) s₁)
    (hT : tm.Computes (List.replicate n true) (Computability.encodeNat v))
    (hw : w = Λ.width k (A * v + C)) (hB : 2 * s₁ + 1 ≤ B) (hvB : v ≤ B)
    (hℓB : A * v + C ≤ B) (hnB : (Computability.encodeNat n).length + 1 ≤ B) (hwB : w + 1 ≤ B)
    (hJB : J.length ≤ B) :
    ∃ T, Exec (pword n J) B (genP Λ tm A C δ acc) (Store.init (idle k₁ Q₁, ctl₀ Λ.h₀ d₀)) T ∧
      T.out = bitEncode (acGateToPair
        (gateOf n w (baseGate ntm Λ n (A * v + C) (Computability.encodeNat n)) J)) := by
  set x := pword n J with hxdef
  set ℓ := A * v + C with hℓ
  have hw' : w = Λ.h₀ + numTracks k * ℓ := hw
  have hgrid : Grid x n 6 := grid_pword n J
  have hlen : x.length = 6 * n + 1 + J.length := length_pword n J
  have hvB' : (Computability.encodeNat v).length ≤ B :=
    (length_encodeNat_le_iff.mpr (Nat.lt_two_pow_self (n := v))).trans hvB
  have hone : (1 : Fin (x.length + 2)) = posAt x 0 := Fin.ext (by simp [posAt])
  rw [init_eq]
  obtain ⟨e', p', h1⟩ := exec_checkP (k₁ := k₁) (Q₁ := Q₁) (x := x) (B := B) (c := ctl₀ Λ.h₀ d₀)
    (s := ({} : GenS (numTracks k))) empty_fits rfl 0
  have hgood : isP (ctl₀ Λ.h₀ d₀).e (x.drop 0) = true := isP_pword n J
  rw [hgood] at h1
  have h2 := exec_rewindP h1.fits.2
  have h3 := exec_regP (B := B) (f := fun (r : GenReg k₁ Q₁ Λ.h₀ D) _ _ =>
    (r.1, { r.2 with e := 0, good := none })) h2.fits.2
  have h4 := exec_rulP (k₁ := k₁) (Q₁ := Q₁) (m := numTracks k) (h₀ := Λ.h₀) (D := D) (B := B)
    (A := A) (C := C) (by omega) hgrid hs hB hT hvB hℓB hvB' (c := ctl₀ Λ.h₀ d₀) rfl
  have h5 := exec_countGrid hgrid (a := (.nb : GenK k₁ (numTracks k))) (t := .x1) (by simp)
    h4.fits.2 rfl rfl rfl hnB
  rw [set_nb] at h5
  have h6 := exec_behindP hgrid h5.fits.2
  rw [gst_setPos] at h6
  have h7 := exec_readRest (a := (.j : GenK k₁ (numTracks k))) h6.fits.2 (i := 6 * n + 1) rfl
    (by simp only [gst_stk, stk_j, List.length_nil]; omega)
  have hdrop : x.drop (6 * n + 1) = J := by
    have := drop_pword n J 0
    rwa [Nat.add_zero, List.drop_zero] at this
  rw [gst_stk, stk_j, List.append_nil, hdrop, set_j, gst_setPos] at h7
  have h8 := exec_behindP hgrid h7.fits.2
  rw [gst_setPos] at h8
  have hwB' : Λ.h₀ + 1 + numTracks k * ℓ ≤ B := by omega
  have h9 := exec_treeP (k₁ := k₁) (Q₁ := Q₁) (x := x) (gst_fits.mp h8.fits.2)
    (c := ctl₀ Λ.h₀ d₀) (ℓ := ℓ) (i₀ := 6 * n + 1) rfl rfl hwB'
  rw [show Λ.h₀ + 1 + numTracks k * ℓ = w + 1 by omega] at h9
  have h10 := exec_hdrP (k₁ := k₁) (Q₁ := Q₁) (x := x) true (c := ctl₀ Λ.h₀ d₀)
    (gst_fits.mp h9.fits.2) (6 * n + 1 + (w + 1))
  have h11 := exec_tracksP (k₁ := k₁) (Q₁ := Q₁) (x := x) true (c := (ctl₀ Λ.h₀ d₀).load x true
    (6 * n + 1 + (w + 1)) Λ.h₀) (gst_fits.mp h10.fits.2) (ℓ := ℓ)
    (i₀ := 6 * n + 1 + (w + 1) + Λ.h₀) rfl rfl fun _ => rfl
  rw [show 6 * n + 1 + (w + 1) + Λ.h₀ + numTracks k * ℓ = 6 * n + 1 + (2 * w + 1) by omega] at h11
  have h12 := exec_hdrP (k₁ := k₁) (Q₁ := Q₁) (x := x) false (c := (ctl₀ Λ.h₀ d₀).load x true
    (6 * n + 1 + (w + 1)) Λ.h₀) (gst_fits.mp h11.fits.2) (6 * n + 1 + (2 * w + 1))
  have h13 := exec_tracksP (k₁ := k₁) (Q₁ := Q₁) (x := x) false (c := ((ctl₀ Λ.h₀ d₀).load x true
    (6 * n + 1 + (w + 1)) Λ.h₀).load x false (6 * n + 1 + (2 * w + 1)) Λ.h₀)
    (gst_fits.mp h12.fits.2) (ℓ := ℓ) (i₀ := 6 * n + 1 + (2 * w + 1) + Λ.h₀) rfl rfl fun i => by
      simp [GenS.load]
  rw [show 6 * n + 1 + (2 * w + 1) + Λ.h₀ + numTracks k * ℓ = 6 * n + 1 + (3 * w + 1) by omega]
    at h13
  have h14 := exec_readRest (a := (.lv : GenK k₁ (numTracks k))) h13.fits.2
    (i := 6 * n + 1 + (3 * w + 1)) rfl (by
      simp only [gst_stk, stk_lv, GenS.load, List.length_nil]
      omega)
  rw [gst_stk, stk_lv, drop_pword, set_lv, gst_setPos] at h14
  obtain ⟨T, h15, h16⟩ := exec_selectP (k₁ := k₁) (Q₁ := Q₁) Λ hacc h14.fits.2 (n := n) (w := w)
    (J := J) (ℓ := ℓ) hw' rfl rfl rfl rfl rfl rfl rfl
    (by
      simp only [gst_stk, stk_t, GenS.load]
      rw [← field_pword n J 0, Nat.add_zero])
    (by simp [GenS.load])
    (fun b i => by
      have hi := i.isLt
      cases b with
      | true =>
        simp only [gst_reg, GenCtl.load, Bool.true_eq_false, false_and, ↓reduceIte, true_and, hi]
        rw [Nat.add_assoc, getD_pword]
      | false =>
        simp only [gst_reg, GenCtl.load, Bool.false_eq_true, ↓reduceIte, true_and, hi]
        rw [Nat.add_assoc, getD_pword])
    (fun b i => by
      have hi := i.isLt
      cases b with
      | true =>
        simp only [gst_stk, stk_trk, GenS.load, Bool.true_eq_false, false_and, ↓reduceIte, true_and,
          hi]
        rw [show 6 * n + 1 + (w + 1) + Λ.h₀ + i.val * ℓ =
          6 * n + 1 + (w + 1 + (Λ.h₀ + i.val * ℓ)) by ring, field_pword]
      | false =>
        simp only [gst_stk, stk_trk, GenS.load, Bool.false_eq_true, ↓reduceIte, true_and, hi]
        rw [show 6 * n + 1 + (2 * w + 1) + Λ.h₀ + i.val * ℓ =
          6 * n + 1 + (2 * w + 1 + (Λ.h₀ + i.val * ℓ)) by ring, field_pword])
    rfl rfl
  have h16' := Exec.seq h9 (.seq h10 (.seq h11 (.seq h12 (.seq h13 (.seq h14 h15)))))
  refine ⟨T, .seq h1 (.iteT h1.fits.2 (by simp [Store.eval]) (.seq h2 (.seq h3 (.seq (h4.congr ?_
    rfl) (.seq h5 (.seq h6 (.seq h7 (.seq h8 h16')))))))), ?_⟩
  · exact Store.ext rfl rfl rfl rfl
  · rw [h16]
    rfl

end Gen

/-! ### The number of gates -/

/-- The number of gates of the circuit for reachability over words of `w` bits: one more than the
number of the root gate for paths of `2 ^ w` steps from the word of `w` letters `false` to the word
of `w` letters `true`. -/
@[expose] public def numGates (w : ℕ) : ℕ :=
  natOf (word (rootBits w) (List.replicate w true) (List.replicate w false)
    (List.replicate (w + 1) true)) + 1

/- The binary form of the number of gates. -/
private lemma encodeNat_numGates (w : ℕ) : Computability.encodeNat (numGates w) =
    [true] ++ (List.replicate w true ++ (List.replicate w true ++ (List.replicate w false ++
      (List.replicate w true ++ [true])))) := by
  have h : numGates w = natOf ([true] ++ (List.replicate w true ++ (List.replicate w true ++
      (List.replicate w false ++ (List.replicate w true ++ [true]))))) := by
    rw [numGates, word, rootBits, List.replicate_succ' (n := w)]
    simp only [List.cons_append, List.append_assoc, natOf_cons, List.nil_append]
    simp only [Bool.toNat_false, Bool.toNat_true]
    ring
  have h1 : Canon (List.replicate w true ++ [true]) := canon_append (by simp [Canon]) (by simp)
  rw [h]
  exact (canon_append (canon_append (canon_append (canon_append h1 (by simp)) (by simp))
    (by simp)) (by simp)).encodeNat_natOf

/-- The circuit for reachability over words of `w` bits has at most `2 ^ (3 * w + 1 + (w + 1))`
gates. -/
public lemma numGates_le (w : ℕ) : numGates w ≤ 2 ^ (3 * w + 1 + (w + 1)) := by
  have h := (length_encodeNat_le_iff (n := numGates w) (m := 3 * w + 1 + (w + 1))).mp (by
    rw [encodeNat_numGates]
    simp
    omega)
  exact h.le

/-- **The program that writes the number of gates.** On the input `1^n` it writes the binary form of
`numGates w`, where `w = h₀ + m * (A * v + C)` is the length of the words with a header of `h₀`
letters and `m` tracks of `A * v + C` letters, and `v` is the number that the machine `tm` computes
from `1^n` (`exec_cntP`). -/
public noncomputable def cntP (tm : MultiTapeTM k₁ Bool Q₁) (A C : ℕ) :
    Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  rulP tm A C 1 ;; emitW [true] ;; widthP [true] ;; widthP [true] ;; widthP [false] ;;
    widthP [true] ;; emitW [true]

private lemma flatten_replicate_singleton (n : ℕ) (b : Bool) :
    (List.replicate n [b]).flatten = List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl

/-- **The number of gates is written correctly.** Let the machine `tm` compute the binary form of
`v` from `1^n` in space `s₁`, and let the bound `B` for the length of the stacks be at least
`2 * s₁ + 1`, `v` and `A * v + C`. On the input `1^n` the program `cntP` ends, from the initial
store with the control part `ctl₀` and no machine in the register, with the binary form of
`numGates (h₀ + m * (A * v + C))` as its output. -/
public theorem exec_cntP {tm : MultiTapeTM k₁ Bool Q₁} {A C n v s₁ : ℕ} (d₀ : D)
    (hs : tm.RunsInSpace (List.replicate n true) s₁)
    (hT : tm.Computes (List.replicate n true) (Computability.encodeNat v))
    (hB : 2 * s₁ + 1 ≤ B) (hvB : v ≤ B) (hℓB : A * v + C ≤ B) :
    ∃ T, Exec (List.replicate n true) B (cntP tm A C : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D))
      (Store.init (idle k₁ Q₁, ctl₀ h₀ d₀)) T ∧
        T.out = Computability.encodeNat (numGates (h₀ + m * (A * v + C))) := by
  have hvB' : (Computability.encodeNat v).length ≤ B :=
    (length_encodeNat_le_iff.mpr (Nat.lt_two_pow_self (n := v))).trans hvB
  have h1 := exec_rulP (k₁ := k₁) (Q₁ := Q₁) (m := m) (h₀ := h₀) (D := D) (B := B)
    (A := A) (C := C) le_rfl (grid_ones n) hs hB hT hvB hℓB hvB' (c := ctl₀ h₀ d₀) rfl
  set S := (gst (ctl₀ h₀ d₀) { r := List.replicate (A * v + C) true } 1 :
    Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) (List.replicate n true)) with hS
  have hF : S.Fits B := h1.fits.2
  have hw : ∀ b, Writes B (widthP [b]) S (List.replicate (h₀ + m * (A * v + C)) b) := by
    intro b a
    have := exec_widthP [b] (S := S.write a) hF rfl rfl
    rwa [flatten_replicate_singleton] at this
  have h2 : Writes B (emitW [true]) S [true] := fun a => exec_emitW [true] (S := S.write a) hF
  have key := (h2.seq ((hw true).seq ((hw true).seq ((hw false).seq ((hw true).seq h2))))).exec
  refine ⟨_, .seq (h1.congr ?_ rfl) key, ?_⟩
  · exact Store.ext rfl (funext fun q => by cases q <;> rfl) rfl rfl
  · rw [encodeNat_numGates]
    rfl

end Cslib.Complexity.CircuitGenerator
